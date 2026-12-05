//! 显式类型检查 + M5 的 Hindley–Milner 推断与用户泛型。入口分 `infer`（推导）与 `check`
//!（按期望类型检查）两层：期望类型是具体的容器 / 函数 / 和类型时按它检查（lambda 参数、
//! 空 list、`None` 由它定），是推断变量或未知时退回推断再合一。
//!
//! M4：和类型与构造器（内建 `Option` / `Result` / `IntErr` 与用户 `type`）、`case` 的模式
//! 类型检查与穷尽性 / 不可达分析（模式矩阵的 usefulness 算法）、固定效应 `->` `~>` `!->`
//! `!~>` 的检查（`/` `%` `[]` `abort` `assert` 与调用 `~>` 函数都会把中止效应传给调用方）、
//! `<-` 的 early-return 类型规则，以及内建自由函数与 `Int.div` / `Int.rem`。
//!
//! M5：类型变量、合一、let 泛化与实例化（见 `types.rs`）。顶层声明按依赖 SCC 的拓扑顺序
//! 检查：SCC 内互相引用保持单态（显式签名的类型变量除外——它们在定义体内 rigid，引用时
//! 实例化），SCC 完成后泛化；源码顺序不影响泛型函数的调用。`:=`、省略返回类型、签名里的
//! 裸小写类型变量、`Tree: type a` 都走同一套机制。`[]` / `None` / `Ok` / `Err` / 裸构造器引入的
//! 变量到声明结束仍没被任何东西约束，报 E3007 并指到那个字面量，不生成无意义的多态值。
//!
//! 所有用户错误在这里都是 `Diagnostic`；类型已报错的子树返回 `Type::Error`，不再级联。
//! 没有隐式上行（M6）：合一只有等式，检查位唯一的放宽是函数类型的效应子类型。

use std::collections::HashSet;

use crate::ast::*;
use crate::diagnostic::{codes, Diagnostic};
use crate::resolve::{CtorDecl, Resolution, TypeOwner};
use crate::span::Span;
use crate::types::{
    substitute_rigids, Effect, Infer, RigidVar, Scheme, SumId, SumType, TVar, Type, UnifyError,
    VarOrigin,
};

/// 变体的载荷类型（用户类型；内建的由检查器按类型参数现算）。类型参数以 `Type::Rigid`
/// 出现，使用点按和类型的 `args` 替换（`substitute_rigids`）。
#[derive(Clone, Debug, PartialEq)]
enum PayloadType {
    /// 位置载荷：一个类型。
    Positional(Type),
    /// 记录载荷：字段按**声明顺序**（记录模式的 `_` 按位置对应，构造与比较再按名字排序）。
    Record(Vec<(String, Type)>),
}

/// 相等比较与插值要求静态证明值不是函数。泛型变量既可能是数据也可能是函数，
/// 因而与“已经确认含函数”区分：前者提示无法确定，后者保留既有的未支持诊断。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FnContent {
    Data,
    Unknown,
    Function,
}

impl FnContent {
    fn join(self, other: FnContent) -> FnContent {
        match (self, other) {
            (FnContent::Function, _) | (_, FnContent::Function) => FnContent::Function,
            (FnContent::Unknown, _) | (_, FnContent::Unknown) => FnContent::Unknown,
            _ => FnContent::Data,
        }
    }
}

/// 一个变体的全部载荷类型（按位置），穷尽性分析与模式检查共用。
fn payload_types(payload: &Option<PayloadType>) -> Vec<Type> {
    match payload {
        Some(PayloadType::Positional(t)) => vec![t.clone()],
        Some(PayloadType::Record(fields)) => fields.iter().map(|(_, t)| t.clone()).collect(),
        None => Vec::new(),
    }
}

/// 签名里类型变量的作用域。`open` 的作用域（正在解析的函数签名 / 顶层值注解）里裸小写
/// 名字新建 rigid；检查函数体时同一作用域重新压栈但 `closed`——局部注解只能引用已声明
/// 的类型变量。`type` 声明的参数表 likewise 是 closed 作用域。
#[derive(Clone, Debug)]
struct TyScope {
    vars: Vec<(String, RigidVar)>,
    open: bool,
    /// 诊断用：这个作用域属于谁（`函数 `id` 的签名`）。
    what: String,
}

impl TyScope {
    fn new(open: bool, what: String) -> TyScope {
        TyScope {
            vars: Vec::new(),
            open,
            what,
        }
    }

    fn get(&self, name: &str) -> Option<RigidVar> {
        self.vars
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, r)| r.clone())
    }

    fn rigids(&self) -> Vec<RigidVar> {
        self.vars.iter().map(|(_, r)| r.clone()).collect()
    }

    fn closed(&self) -> TyScope {
        TyScope {
            vars: self.vars.clone(),
            open: false,
            what: self.what.clone(),
        }
    }
}

pub fn check(program: &Program, resolution: &Resolution) -> Vec<Diagnostic> {
    let n = program.decls.len();
    let mut checker = Checker {
        decls: &program.decls,
        resolution,
        infer: Infer {
            level: 1,
            ..Infer::new()
        },
        local_types: vec![Type::Error; resolution.locals.len()],
        local_schemes: vec![None; resolution.locals.len()],
        sigs: vec![Type::Error; n],
        schemes: vec![None; n],
        decl_rigids: vec![Vec::new(); n],
        decl_scopes: vec![TyScope::new(false, String::new()); n],
        type_param_rigids: vec![Vec::new(); n],
        payload_types: vec![None; n],
        ty_vars: Vec::new(),
        poisoned: HashSet::new(),
        literals: Vec::new(),
        reported: HashSet::new(),
        out: vec![Vec::new(); n],
        current: DefId(0),
        diagnostics: Vec::new(),
        effect: Effect::PURE,
        abort_sites: Vec::new(),
        current_ret: None,
    };
    checker.type_declarations(program);
    checker.signatures(program);
    checker.bodies(program);
    checker.out.into_iter().flatten().collect()
}

struct Checker<'a> {
    decls: &'a [Decl],
    resolution: &'a Resolution,
    /// 替换表 + 层级。
    infer: Infer,
    /// `LocalId` → 单态类型：参数、`名字: 类型 = …`、模式绑定、`<-` 绑定。
    local_types: Vec<Type>,
    /// `名字 := …` 的局部绑定：引用时实例化。
    local_schemes: Vec<Option<Scheme>>,
    /// 顶层声明的类型：检查中是单态签名，所在 SCC 完成后换成泛化后的类型。
    sigs: Vec<Type>,
    /// 顶层声明的方案（SCC 完成后填；`None` 表示还在检查或不可引用）。
    schemes: Vec<Option<Scheme>>,
    /// 每个顶层声明签名里声明的显式类型变量（声明结束后量化进 scheme）。
    decl_rigids: Vec<Vec<RigidVar>>,
    /// 顶层函数签名 / 值注解的类型变量作用域：检查体时重新压栈，局部注解可引用。
    decl_scopes: Vec<TyScope>,
    /// 类型声明的参数（按 `DefId`；非类型声明为空）。
    type_param_rigids: Vec<Vec<RigidVar>>,
    /// 类型声明（按 `DefId`）→ 每个变体的载荷类型（模板，参数是 rigid）。
    payload_types: Vec<Option<Vec<Option<PayloadType>>>>,
    /// 类型变量作用域栈。
    ty_vars: Vec<TyScope>,
    /// 已经在一次失败合一里出现过的显式类型变量：同一声明里再拿它比较不再报（防级联）。
    poisoned: HashSet<u32>,
    /// 当前声明里由字面量引入的推断变量（E3007 的候选）。
    literals: Vec<TVar>,
    /// 当前声明里已经报过 E3007 的等价类。
    reported: HashSet<TVar>,
    /// 每个声明的诊断缓冲；最后按源码顺序输出，与检查顺序（SCC）无关。
    out: Vec<Vec<Diagnostic>>,
    current: DefId,
    /// 当前声明的诊断（`end` 时并入 `out`）。
    diagnostics: Vec<Diagnostic>,
    /// 当前函数 / lambda 体累计的效应。
    effect: Effect,
    /// 产生中止效应的位置与描述：声明装不下时作相关标签。
    abort_sites: Vec<(Span, String)>,
    /// 当前函数 / lambda 的返回类型；`<-` 据此检查能否原样提前返回。顶层值为 `None`。
    current_ret: Option<Type>,
}

impl Checker<'_> {
    // ---- 诊断与作用域 ----

    fn error(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.diagnostics
            .push(Diagnostic::error(code, span, message));
    }

    fn unsupported(&mut self, span: Span, feature: impl AsRef<str>) {
        self.error(
            codes::UNSUPPORTED,
            span,
            format!("{}：尚未支持（见 spec/mvp.md）", feature.as_ref()),
        );
    }

    /// 开始为某个声明收集诊断。
    fn begin(&mut self, def: DefId) {
        self.current = def;
        self.diagnostics.clear();
        self.literals.clear();
        self.reported.clear();
        self.poisoned.clear();
    }

    /// 类型里是否有已经报过 rigid 不匹配的显式类型变量（它的错误已经指到过声明处）。
    fn mentions_poisoned(&self, t: &Type) -> bool {
        let mut found = false;
        for_each_rigid(t, &mut |r| found |= self.poisoned.contains(&r.id));
        found
    }

    fn poison_rigids(&mut self, t: &Type) {
        let mut ids = Vec::new();
        for_each_rigid(t, &mut |r| ids.push(r.id));
        self.poisoned.extend(ids);
    }

    fn end(&mut self) {
        let buffer = std::mem::take(&mut self.diagnostics);
        self.out[self.current.0].extend(buffer);
    }

    /// 显示类型（解析替换、给变量起名）。
    fn show(&self, t: &Type) -> String {
        self.infer.show(t)
    }

    /// 同一条诊断里显示多个类型：变量命名一致。
    fn show2(&self, a: &Type, b: &Type) -> (String, String) {
        let shown = self.infer.show_all(&[a, b]);
        (shown[0].clone(), shown[1].clone())
    }

    fn push_scope(&mut self, scope: TyScope) {
        self.ty_vars.push(scope);
    }

    fn pop_scope(&mut self) -> TyScope {
        self.ty_vars
            .pop()
            .unwrap_or_else(|| TyScope::new(false, String::new()))
    }

    fn lookup_type_var(&self, name: &str) -> Option<RigidVar> {
        self.ty_vars.iter().rev().find_map(|s| s.get(name))
    }

    /// 当前最内层作用域里新建一个显式类型变量。
    fn declare_type_var(&mut self, name: &str, span: Span) -> RigidVar {
        let what = self
            .ty_vars
            .last()
            .map(|s| s.what.clone())
            .unwrap_or_default();
        let r = self.infer.fresh_rigid(name, span, what);
        if let Some(top) = self.ty_vars.last_mut() {
            top.vars.push((name.to_string(), r.clone()));
        }
        r
    }

    /// 字面量来源的推断变量：登记为 E3007 候选。
    fn literal_var(&mut self, span: Span, origin: VarOrigin) -> TVar {
        let v = self.infer.fresh_here(span, origin);
        self.literals.push(v);
        v
    }

    /// 记一处中止效应。
    fn aborting(&mut self, span: Span, what: impl Into<String>) {
        self.effect = self.effect.union(ArrowKind::ABORT.effect());
        self.abort_sites.push((span, what.into()));
    }

    // ---- 表面类型 → 内部类型 ----

    /// 表面类型 → 内部类型。parser 已经报过的 `Error` 这里不再报。裸小写名字在开放的
    /// 作用域里是类型变量（`(x: a) -> a`、`type a`），否则是 E3002。
    fn resolve_type(&mut self, ann: &crate::ast::Type) -> Type {
        match &ann.kind {
            TypeKind::Name(name) => self.resolve_name_type(ann.span, name),
            TypeKind::Unit => Type::Unit,
            TypeKind::List(elem) => Type::list(self.resolve_type(elem)),
            TypeKind::Tuple(elems) => {
                Type::Tuple(elems.iter().map(|e| self.resolve_type(e)).collect())
            }
            TypeKind::Record(fields) => {
                // 结构记录：字段按名字排序，类型相等与声明顺序无关；重复字段是错误。
                let mut out: Vec<(String, Type)> = Vec::with_capacity(fields.len());
                for f in fields {
                    if out.iter().any(|(n, _)| n == &f.name.name) {
                        self.error(
                            codes::TYPE_MISMATCH,
                            f.name.span,
                            format!("记录类型字段 `{}` 重复", f.name.name),
                        );
                        return Type::Error;
                    }
                    out.push((f.name.name.clone(), self.resolve_type(&f.ty)));
                }
                out.sort_by(|a, b| a.0.cmp(&b.0));
                Type::Record(out)
            }
            TypeKind::Fn { params, ret, arrow } => {
                // 表面箭头先映射成统一效应。固定效应箭头（-> ~> !-> !~>）是函数类型的一部分；
                // 带 `?` 的要等效应变量（M7）。
                let effect = arrow.map(|a| a.effect()).unwrap_or(Effect::PURE);
                if effect.variable.is_some() {
                    let symbol = arrow.map(|a| format!("{a}")).unwrap_or_default();
                    self.unsupported(ann.span, format!("`?` 效应箭头 `{symbol}`（M7）"));
                    return Type::Error;
                }
                let Some(ret) = ret else {
                    self.unsupported(ann.span, "缺少 `->` 与返回类型的函数类型");
                    return Type::Error;
                };
                Type::fn_(
                    params.iter().map(|p| self.resolve_type(&p.ty)).collect(),
                    self.resolve_type(ret),
                    effect,
                )
            }
            TypeKind::App { head, args } => self.resolve_app(ann.span, head, args),
            TypeKind::Error => Type::Error,
        }
    }

    fn resolve_name_type(&mut self, span: Span, name: &Ident) -> Type {
        match name.name.as_str() {
            "Int" => Type::Int,
            "Bool" => Type::Bool,
            "String" => Type::Str,
            "Char" => Type::Char,
            "Option" | "Result" => {
                self.error(
                    codes::UNKNOWN_TYPE,
                    span,
                    format!(
                        "`{}` 需要类型参数：`Option Int` / `Result Int IntErr`",
                        name.name
                    ),
                );
                Type::Error
            }
            other => {
                if let Some(owner) = self.resolution.types.get(other).copied() {
                    let arity = self.type_arity(owner);
                    if arity > 0 {
                        let example = self.type_example(other, owner);
                        self.error(
                            codes::UNKNOWN_TYPE,
                            span,
                            format!("`{other}` 需要 {arity} 个类型参数（如 `{example}`）"),
                        );
                        return Type::Error;
                    }
                    return self.sum_type(owner, other, Vec::new());
                }
                if !name.is_upper() {
                    return match self.lookup_type_var(other) {
                        Some(r) => Type::Rigid(r),
                        None => {
                            if self.ty_vars.last().is_some_and(|s| s.open) {
                                Type::Rigid(self.declare_type_var(other, name.span))
                            } else {
                                self.unbound_type_var(name);
                                Type::Error
                            }
                        }
                    };
                }
                let mut diag = Diagnostic::error(
                    codes::UNKNOWN_TYPE,
                    span,
                    format!(
                        "未知类型 `{other}`（MVP 只有 Int、Bool、String、Char、() 与结构类型）"
                    ),
                );
                diag = diag.with_help(format!(
                    "自定义和类型先声明：`{other}: type =\\n    | …`（带类型参数写 `{other}: type a = …`）"
                ));
                self.diagnostics.push(diag);
                Type::Error
            }
        }
    }

    /// 裸小写名字但当前作用域里没有这个类型变量。
    fn unbound_type_var(&mut self, name: &Ident) {
        let help = match self.ty_vars.last() {
            Some(s) if !s.vars.is_empty() => {
                let declared = s
                    .vars
                    .iter()
                    .map(|(n, _)| format!("`{n}`"))
                    .collect::<Vec<_>>()
                    .join("、");
                if s.what.starts_with("类型") {
                    format!("{what}只声明了类型参数 {declared}；其他小写名字不是类型", what = s.what)
                } else {
                    format!(
                        "{what}里只声明了 {declared}：类型变量要在参数 / 返回类型里先出现，才能在别处引用",
                        what = s.what
                    )
                }
            }
            _ => "类型变量只能在函数签名的参数 / 返回类型里（`(x: a) -> a`）或 `type` 声明的参数里声明；局部注解要写具体类型，或引用所在签名的类型变量".to_string(),
        };
        let diag = Diagnostic::error(
            codes::UNKNOWN_TYPE,
            name.span,
            format!("未绑定的类型变量 `{}`", name.name),
        )
        .with_help(help);
        self.diagnostics.push(diag);
    }

    fn type_arity(&self, owner: TypeOwner) -> usize {
        match owner {
            TypeOwner::Option => 1,
            TypeOwner::Result => 2,
            TypeOwner::IntErr => 0,
            TypeOwner::User(def) => self.type_param_rigids[def.0].len(),
        }
    }

    fn type_example(&self, name: &str, owner: TypeOwner) -> String {
        match owner {
            TypeOwner::Option => "Option Int".to_string(),
            TypeOwner::Result => "Result Int IntErr".to_string(),
            TypeOwner::IntErr => name.to_string(),
            TypeOwner::User(def) => {
                let params = self.type_param_rigids[def.0]
                    .iter()
                    .map(|r| r.name.to_string())
                    .collect::<Vec<_>>()
                    .join(" ");
                if params.is_empty() {
                    name.to_string()
                } else {
                    format!("{name} {params}")
                }
            }
        }
    }

    fn resolve_app(&mut self, span: Span, head: &Ident, args: &[crate::ast::Type]) -> Type {
        let head_name = head.name.as_str();
        let owner = match head_name {
            "Option" => Some(TypeOwner::Option),
            "Result" => Some(TypeOwner::Result),
            other => self.resolution.types.get(other).copied(),
        };
        let Some(owner) = owner else {
            let mut diag =
                Diagnostic::error(codes::UNKNOWN_TYPE, span, format!("未知类型 `{head_name}`"));
            if head.is_upper() {
                diag = diag.with_help(format!(
                    "自定义和类型先声明：`{head_name}: type =\\n    | …`"
                ));
            } else {
                diag = diag.with_help(
                    "类型变量不接受类型参数；泛型类型 `Tree a` 要先声明 `Tree: type a = …`",
                );
            }
            self.diagnostics.push(diag);
            return Type::Error;
        };
        let arity = self.type_arity(owner);
        if arity == 0 {
            self.error(
                codes::UNKNOWN_TYPE,
                span,
                format!("类型 `{head_name}` 不接受类型参数（它没有声明类型参数）"),
            );
            return Type::Error;
        }
        if args.len() != arity {
            let example = self.type_example(head_name, owner);
            self.error(
                codes::UNKNOWN_TYPE,
                span,
                format!(
                    "`{head_name}` 需要 {arity} 个类型参数，得到 {}（如 `{example}`）",
                    args.len()
                ),
            );
            return Type::Error;
        }
        let args: Vec<Type> = args.iter().map(|a| self.resolve_type(a)).collect();
        self.sum_type(owner, head_name, args)
    }

    /// 和类型应用。参数里有 `Error` 时整体仍是该和类型（不级联），参数照常保存。
    fn sum_type(&self, owner: TypeOwner, name: &str, args: Vec<Type>) -> Type {
        Type::sum(
            match owner {
                TypeOwner::Option => SumId::Option,
                TypeOwner::Result => SumId::Result,
                TypeOwner::IntErr => SumId::IntErr,
                TypeOwner::User(def) => SumId::User(def),
            },
            name,
            args,
        )
    }

    // ---- 构造器 ----

    fn ctor(&self, id: CtorId) -> &CtorDecl {
        &self.resolution.ctors[id.0 as usize]
    }

    /// 构造器（不带实参）的结果类型：没有期望类型时每个类型参数一个 fresh 变量。
    /// 表达式位的 fresh 变量是 E3007 候选（`Leaf` 不知道 `Tree a` 的 `a`）；模式位不是
    ///（`case x: None -> …` 把 `x` 定成任意 `Option a` 是正常推断）。
    fn ctor_result(&mut self, ctor: CtorId, span: Span, in_pattern: bool) -> Type {
        let decl = self.ctor(ctor);
        let owner = decl.owner;
        let name = decl.name.clone();
        let make = |checker: &mut Self, origin: VarOrigin| -> TVar {
            if in_pattern {
                checker.infer.fresh_here(span, origin)
            } else {
                checker.literal_var(span, origin)
            }
        };
        match owner {
            TypeOwner::Option => {
                let origin = if in_pattern {
                    VarOrigin::Pattern(format!("{name} …"))
                } else {
                    VarOrigin::None
                };
                let v = make(self, origin);
                self.sum_type(owner, "Option", vec![Type::Var(v)])
            }
            TypeOwner::Result => {
                let args = (0..2)
                    .map(|i| {
                        Type::Var(make(
                            self,
                            VarOrigin::Pattern(format!("{name} …（第 {} 个类型参数）", i + 1)),
                        ))
                    })
                    .collect();
                self.sum_type(owner, "Result", args)
            }
            TypeOwner::IntErr => self.sum_type(owner, "IntErr", Vec::new()),
            TypeOwner::User(def) => {
                let params = self.type_param_rigids[def.0].clone();
                let owner_name = self.decls[def.0].name.name.clone();
                let args = params
                    .into_iter()
                    .map(|p| {
                        let origin = if in_pattern {
                            VarOrigin::Pattern(format!("{name} …"))
                        } else {
                            VarOrigin::CtorParam {
                                ctor: name.clone(),
                                owner: owner_name.clone(),
                                param: p.name.to_string(),
                            }
                        };
                        Type::Var(make(self, origin))
                    })
                    .collect();
                self.sum_type(owner, &owner_name, args)
            }
        }
    }

    /// 构造器在给定和类型下的载荷类型（按位置）。内建的 `Some` / `Ok` / `Err` 由类型参数
    /// 确定；用户类型的载荷模板里的类型参数按和类型的 `args` 替换。
    fn ctor_arg_types(&self, id: CtorId, sum: &SumType) -> Vec<Type> {
        match id {
            builtin_ctor::NONE => Vec::new(),
            builtin_ctor::SOME => vec![sum.args.first().cloned().unwrap_or(Type::Error)],
            builtin_ctor::OK => vec![sum.args.first().cloned().unwrap_or(Type::Error)],
            builtin_ctor::ERR => vec![sum.args.get(1).cloned().unwrap_or(Type::Error)],
            builtin_ctor::NOT_INT => vec![Type::Str],
            builtin_ctor::DIV_BY_ZERO | builtin_ctor::REM_BY_ZERO => Vec::new(),
            _ => {
                let decl = self.ctor(id);
                let TypeOwner::User(def) = decl.owner else {
                    return Vec::new();
                };
                let params = &self.type_param_rigids[def.0];
                self.payload_types[def.0]
                    .as_ref()
                    .and_then(|payloads| payloads.get(decl.index))
                    .map_or_else(Vec::new, |payload| {
                        payload_types(payload)
                            .into_iter()
                            .map(|t| substitute_rigids(&t, params, &sum.args))
                            .collect()
                    })
            }
        }
    }

    /// 记录载荷的字段（声明顺序，类型参数已替换）；不是记录载荷就是 `None`。
    fn ctor_fields(&self, id: CtorId, sum: &SumType) -> Option<Vec<(String, Type)>> {
        let decl = self.ctor(id);
        let TypeOwner::User(def) = decl.owner else {
            return None;
        };
        let params = &self.type_param_rigids[def.0];
        match self.payload_types[def.0]
            .as_ref()
            .and_then(|payloads| payloads.get(decl.index))
        {
            Some(Some(PayloadType::Record(fields))) => Some(
                fields
                    .iter()
                    .map(|(n, t)| (n.clone(), substitute_rigids(t, params, &sum.args)))
                    .collect(),
            ),
            _ => None,
        }
    }

    /// 记录载荷的字段名（声明顺序）；穷尽性分析只用名字与个数。
    fn ctor_field_names(&self, id: CtorId) -> Option<Vec<String>> {
        let decl = self.ctor(id);
        let TypeOwner::User(def) = decl.owner else {
            return None;
        };
        match self.payload_types[def.0]
            .as_ref()
            .and_then(|payloads| payloads.get(decl.index))
        {
            Some(Some(PayloadType::Record(fields))) => {
                Some(fields.iter().map(|(n, _)| n.clone()).collect())
            }
            _ => None,
        }
    }

    /// 类型是否递归含函数，或是否含有无法证明不是函数的类型变量。用户和类型的载荷
    /// 在声明表而不只在 `SumType.args` 中，必须沿声明展开；递归和类型用 visiting 防止
    /// 无限展开，类型参数按 `args` 替换。
    fn type_fn_content(&self, ty: &Type) -> FnContent {
        fn visit(checker: &Checker, ty: &Type, visiting: &mut Vec<DefId>) -> FnContent {
            match ty {
                Type::Fn { .. } => FnContent::Function,
                Type::Var(_) | Type::Rigid(_) => FnContent::Unknown,
                Type::List(elem) => visit(checker, elem, visiting),
                Type::Tuple(elems) => elems.iter().fold(FnContent::Data, |out, t| {
                    out.join(visit(checker, t, visiting))
                }),
                Type::Record(fields) => fields.iter().fold(FnContent::Data, |out, (_, t)| {
                    out.join(visit(checker, t, visiting))
                }),
                Type::Sum(sum) => {
                    let mut out = sum.args.iter().fold(FnContent::Data, |out, t| {
                        out.join(visit(checker, t, visiting))
                    });
                    let SumId::User(def) = sum.id else {
                        return out;
                    };
                    if visiting.contains(&def) {
                        return out;
                    }
                    visiting.push(def);
                    let params = &checker.type_param_rigids[def.0];
                    if let Some(variants) = &checker.payload_types[def.0] {
                        for payload in variants.iter().flatten() {
                            let content = match payload {
                                PayloadType::Positional(t) => visit(
                                    checker,
                                    &substitute_rigids(t, params, &sum.args),
                                    visiting,
                                ),
                                PayloadType::Record(fields) => {
                                    fields.iter().fold(FnContent::Data, |out, (_, t)| {
                                        out.join(visit(
                                            checker,
                                            &substitute_rigids(t, params, &sum.args),
                                            visiting,
                                        ))
                                    })
                                }
                            };
                            out = out.join(content);
                        }
                    }
                    visiting.pop();
                    out
                }
                Type::Int
                | Type::Bool
                | Type::Str
                | Type::Char
                | Type::Unit
                | Type::Abort
                | Type::Error => FnContent::Data,
            }
        }
        visit(self, ty, &mut Vec::new())
    }

    /// 构造器属于哪个和类型：被匹配值 / 期望类型是否就是它。
    fn ctor_matches_sum(&self, id: CtorId, sum: &SumType) -> bool {
        match self.ctor(id).owner {
            TypeOwner::Option => sum.id == SumId::Option,
            TypeOwner::Result => sum.id == SumId::Result,
            TypeOwner::IntErr => sum.id == SumId::IntErr,
            TypeOwner::User(def) => sum.id == SumId::User(def),
        }
    }

    /// 这个和类型的全部构造器（按声明顺序）；用于穷尽性分析。
    fn sum_ctors(&self, sum: &SumType) -> Vec<CtorId> {
        let id = sum.id;
        (0..self.resolution.ctors.len() as u32)
            .map(CtorId)
            .filter(|&c| {
                let owner = self.ctor(c).owner;
                match (id, owner) {
                    (SumId::Option, TypeOwner::Option)
                    | (SumId::Result, TypeOwner::Result)
                    | (SumId::IntErr, TypeOwner::IntErr) => true,
                    (SumId::User(a), TypeOwner::User(b)) => a == b,
                    _ => false,
                }
            })
            .collect()
    }

    // ---- 顶层：类型声明、签名、SCC ----

    /// 第 0 遍：类型参数与和类型声明里的载荷类型。类型名已经全部登记，顺序无关、允许
    /// 互相递归；类型参数是 rigid，载荷模板里以 `Type::Rigid` 出现。
    fn type_declarations(&mut self, program: &Program) {
        for (i, decl) in program.decls.iter().enumerate() {
            let DeclKind::Type(ty) = &decl.kind else {
                continue;
            };
            let def = DefId(i);
            self.begin(def);
            let mut rigids = Vec::with_capacity(ty.params.len());
            for p in &ty.params {
                if rigids.iter().any(|r: &RigidVar| r.name.as_ref() == p.name) {
                    self.error(
                        codes::DUPLICATE_DEF,
                        p.span,
                        format!("类型 `{}` 的参数 `{}` 重复", decl.name.name, p.name),
                    );
                    continue;
                }
                rigids.push(self.infer.fresh_rigid(
                    &p.name,
                    p.span,
                    format!("类型 `{}` 的参数", decl.name.name),
                ));
            }
            self.type_param_rigids[i] = rigids;
            self.end();
        }
        for (i, decl) in program.decls.iter().enumerate() {
            let DeclKind::Type(ty) = &decl.kind else {
                continue;
            };
            let def = DefId(i);
            self.begin(def);
            let scope = TyScope {
                vars: ty
                    .params
                    .iter()
                    .zip(&self.type_param_rigids[i])
                    .map(|(p, r)| (p.name.clone(), r.clone()))
                    .collect(),
                open: false,
                what: format!("类型 `{}`", decl.name.name),
            };
            self.push_scope(scope);
            let mut payloads = Vec::with_capacity(ty.variants.len());
            for variant in &ty.variants {
                let payload = match &variant.payload {
                    Some(VariantPayload::Positional(t)) => {
                        Some(PayloadType::Positional(self.resolve_type(t)))
                    }
                    Some(VariantPayload::Record(fields)) => {
                        let mut resolved = Vec::with_capacity(fields.len());
                        let mut dup = false;
                        for f in fields {
                            if resolved.iter().any(|(n, _)| n == &f.name.name) {
                                self.error(
                                    codes::TYPE_MISMATCH,
                                    f.name.span,
                                    format!(
                                        "构造器 `{}` 的字段 `{}` 重复",
                                        variant.name.name, f.name.name
                                    ),
                                );
                                dup = true;
                                continue;
                            }
                            resolved.push((f.name.name.clone(), self.resolve_type(&f.ty)));
                        }
                        if dup {
                            None
                        } else {
                            Some(PayloadType::Record(resolved))
                        }
                    }
                    None => None,
                };
                payloads.push(payload);
            }
            self.payload_types[i] = Some(payloads);
            self.pop_scope();
            self.end();
        }
    }

    /// 第一遍：签名，按源码顺序。每个签名只解析一次，类型名错误只报一次；省略的返回
    /// 类型 / `:=` 绑定先放一个层级 1 的推断变量（所在 SCC 完成后泛化）。签名里的裸小写
    /// 名字在同一个作用域里是同一个类型变量（参数与返回类型共用）。
    fn signatures(&mut self, program: &Program) {
        self.infer.level = 1;
        for (i, decl) in program.decls.iter().enumerate() {
            let def = DefId(i);
            self.begin(def);
            let what = match &decl.kind {
                DeclKind::Func(_) => format!("函数 `{}` 的签名", decl.name.name),
                DeclKind::Binding(_) => format!("顶层值 `{}` 的注解", decl.name.name),
                _ => String::new(),
            };
            let ty = match &decl.kind {
                DeclKind::Func(f) => {
                    self.push_scope(TyScope::new(true, what));
                    let params: Vec<Type> =
                        f.params.iter().map(|p| self.resolve_type(&p.ty)).collect();
                    let ret = match &f.ret {
                        Some(t) => self.resolve_type(t),
                        None => {
                            // 省略的返回类型：位置放在参数表末尾（没有参数就是名字）。
                            let span = f.params.last().map_or(decl.name.span, |p| p.span);
                            Type::Var(self.infer.fresh(
                                1,
                                span,
                                VarOrigin::Ret(format!("函数 `{}`", decl.name.name)),
                            ))
                        }
                    };
                    let scope = self.pop_scope();
                    self.decl_scopes[i] = scope;
                    Type::fn_(params, ret, f.arrow.effect())
                }
                DeclKind::Binding(b) => match &b.ty {
                    Some(t) => {
                        self.push_scope(TyScope::new(true, what));
                        let ty = self.resolve_type(t);
                        self.decl_scopes[i] = self.pop_scope();
                        ty
                    }
                    None => Type::Var(self.infer.fresh(
                        1,
                        decl.name.span,
                        VarOrigin::Ret(format!("顶层值 `{}`", decl.name.name)),
                    )),
                },
                DeclKind::Type(_) | DeclKind::Error => Type::Error,
            };
            self.decl_rigids[i] = self.decl_scopes[i].rigids();
            self.sigs[i] = ty;
            self.end();
        }
    }

    /// 第二遍：函数体 / 绑定右边按顶层依赖 SCC 的拓扑顺序检查（被依赖的先查），SCC 内
    /// 互相引用保持单态，SCC 完成后泛化。诊断按声明缓冲，最后按源码顺序输出。
    fn bodies(&mut self, program: &Program) {
        let order = scc_order(program);
        for scc in order {
            self.infer.level = 1;
            for &i in &scc {
                let decl = &program.decls[i];
                let def = DefId(i);
                match &decl.kind {
                    DeclKind::Func(f) => self.function_body(def, decl, f),
                    DeclKind::Binding(b) => self.binding_body(def, decl, b),
                    DeclKind::Type(_) | DeclKind::Error => {}
                }
            }
            for &i in &scc {
                self.finalize(DefId(i));
            }
        }
    }

    fn function_body(&mut self, def: DefId, decl: &Decl, f: &FuncDecl) {
        self.begin(def);
        self.push_scope(self.decl_scopes[def.0].closed());
        let sig = self.infer.resolve(&self.sigs[def.0]);
        if let Some((params, ret, effect)) = sig.as_fn() {
            for (p, ty) in f.params.iter().zip(params) {
                if let Some(local) = p.local {
                    self.local_types[local.0] = ty.clone();
                }
            }
            self.check_body(
                &f.body,
                Some(ret),
                Some(ret.clone()),
                Some(effect),
                f.arrow,
                decl.span,
            );
        }
        self.ambiguous_literals();
        self.pop_scope();
        self.end();
    }

    fn binding_body(&mut self, def: DefId, decl: &Decl, b: &Binding) {
        self.begin(def);
        self.push_scope(self.decl_scopes[def.0].closed());
        let ty = self.infer.resolve(&self.sigs[def.0]);
        self.check_body(
            &b.init,
            Some(&ty),
            None,
            Some(Effect::PURE),
            ArrowKind::PURE,
            decl.span,
        );
        self.ambiguous_literals();
        self.pop_scope();
        self.end();
    }

    /// SCC 完成：把签名里的显式类型变量换成推断变量并泛化（`id: (x: a) -> a` 成为
    /// `∀a. a -> a`）。推断出来的自由变量（省略的返回类型）一并量化。
    fn finalize(&mut self, def: DefId) {
        if !matches!(
            self.decls[def.0].kind,
            DeclKind::Func(_) | DeclKind::Binding(_)
        ) {
            return;
        }
        let ty = self.infer.resolve(&self.sigs[def.0]);
        let rigids = self.decl_rigids[def.0].clone();
        let ty = self.infer.derigidify(&ty, &rigids, 1);
        // 体已检查并 end 过（缓冲为空）：这里追加，不清 literals / reported，去重靠它们。
        self.current = def;
        let scheme = self.generalize(&ty, 0);
        self.end();
        self.sigs[def.0] = scheme.ty.clone();
        self.schemes[def.0] = Some(scheme);
    }

    /// 顶层函数与顶层值一样可以作为值使用；泛化的按引用实例化，同一 SCC 里还没泛化的
    /// 保持单态（显式类型变量按引用实例化）。
    fn top_ref(&mut self, def: DefId, span: Span) -> Type {
        let name = self.decls[def.0].name.name.clone();
        let origin = VarOrigin::Ref(format!("顶层定义 `{name}`"));
        if let Some(scheme) = &self.schemes[def.0] {
            let scheme = scheme.clone();
            return self.infer.instantiate(&scheme, span, origin);
        }
        let ty = self.sigs[def.0].clone();
        let rigids = self.decl_rigids[def.0].clone();
        self.infer.instantiate_rigids(&ty, &rigids, span, origin)
    }

    fn local_ref(&mut self, local: LocalId, span: Span) -> Type {
        if let Some(scheme) = &self.local_schemes[local.0] {
            let scheme = scheme.clone();
            let name = self.resolution.locals[local.0].name.clone();
            return self.infer.instantiate(
                &scheme,
                span,
                VarOrigin::Ref(format!("局部绑定 `{name}`")),
            );
        }
        self.local_types[local.0].clone()
    }

    // ---- 函数体、块、绑定 ----

    /// 检查一个函数体 / lambda 体：按返回类型检查（`expected` 为 `None` 时推断），把累计
    /// 效应与声明的箭头对照（`declared` 为 `None` 时只收集、不对照：推断位的 lambda）。
    /// 返回（体的类型，体的效应）。
    #[allow(clippy::too_many_arguments)]
    fn check_body(
        &mut self,
        body: &Block,
        expected: Option<&Type>,
        current_ret: Option<Type>,
        declared: Option<Effect>,
        arrow: ArrowKind,
        decl_span: Span,
    ) -> (Type, Effect) {
        let saved = (
            self.effect,
            std::mem::take(&mut self.abort_sites),
            self.current_ret.take(),
        );
        self.effect = Effect::PURE;
        self.current_ret = current_ret;
        let ty = self.block(body, expected);
        let (effect, sites) = (self.effect, std::mem::take(&mut self.abort_sites));
        self.effect = saved.0;
        self.abort_sites = saved.1;
        self.current_ret = saved.2;
        if let Some(declared) = declared {
            if !declared.allows(effect) {
                let message = if effect.world {
                    "声明为 `{arrow}`，但函数体碰了世界（M4 还没有世界效应的来源）".to_string()
                } else if arrow == ArrowKind::PURE {
                    "声明为纯函数（`->`），但函数体可能中止".to_string()
                } else {
                    format!("声明 `{arrow}`（不中止），但函数体可能中止")
                };
                let mut diag = Diagnostic::error(codes::EFFECT_MISMATCH, decl_span, message);
                for (span, site) in sites.iter().take(3) {
                    diag = diag.with_label(*span, site.clone());
                }
                diag = if effect.abort {
                    diag.with_help(format!(
                        "改用不中止的孪生（`Int.div` / `Int.rem`、`get` / `first`、切片），或把箭头改成 `{}`",
                        if arrow.world { "!~>" } else { "~>" }
                    ))
                } else {
                    diag
                };
                self.diagnostics.push(diag);
            }
        }
        (ty, effect)
    }

    /// 检查一个块。`expected` 为 `None` 时推导最后一个表达式的类型（推断位），
    /// 为 `Some` 时按它检查（检查位）。返回块的类型。
    fn block(&mut self, block: &Block, expected: Option<&Type>) -> Type {
        let last = block.items.len().checked_sub(1);
        for (i, item) in block.items.iter().enumerate() {
            let is_last = Some(i) == last;
            match item {
                BlockItem::Let(l) => self.check_let(l),
                BlockItem::EarlyReturn(e) => self.check_early_return(e),
                // 表达式语句：类型必须是 `()`（assert / abort / `_ <- …` 之外不能丢弃值）。
                BlockItem::Expr(e) if !is_last => {
                    let inferred = self.infer(e);
                    self.statement(e.span, inferred);
                }
                BlockItem::Expr(e) => {
                    return match expected {
                        Some(t) => {
                            self.check(e, t);
                            self.infer.resolve(t)
                        }
                        None => self.infer(e),
                    };
                }
            }
        }
        expected
            .map(|t| self.infer.resolve(t))
            .unwrap_or(Type::Error)
    }

    /// 表达式语句：值被丢弃，类型得是 `()`。还是推断变量的类型直接定成 `()`（`g(1);`
    /// 让 `g: (Int) -> ()`），不是 `()` 的具体类型报错。
    fn statement(&mut self, span: Span, inferred: Type) {
        let t = self.infer.resolve(&inferred);
        match t {
            Type::Unit | Type::Error | Type::Abort => {}
            Type::Var(_) => {
                self.quiet_unify(&t, &Type::Unit);
            }
            t => {
                let mut diag = Diagnostic::error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!(
                        "表达式语句的类型必须是 `()`，得到 `{t}`（块里只有最后一个表达式是值）"
                    ),
                );
                if matches!(t, Type::Sum(_)) {
                    diag = diag.with_help(format!("丢弃 `{t}` 要显式写 `_ <- 这个表达式`"));
                }
                self.diagnostics.push(diag);
            }
        }
    }

    /// `名字: 类型 = 右边`：按注解检查。`名字 := 右边`：右边在更高一层推断，然后按 let
    /// 规则泛化（只有右边新产生的变量被量化，外层环境的变量保持单态）。
    fn check_let(&mut self, l: &Let) {
        let Some(local) = l.local else {
            // 没有槽位（不应发生）：仍然检查右边。
            match &l.ty {
                Some(ann) => {
                    let ty = self.resolve_type(ann);
                    self.check(&l.init, &ty);
                }
                None => {
                    self.infer.level += 1;
                    self.infer(&l.init);
                    self.infer.level -= 1;
                }
            }
            return;
        };
        match &l.ty {
            Some(ann) => {
                let ty = self.resolve_type(ann);
                self.check(&l.init, &ty);
                self.local_types[local.0] = self.infer.resolve(&ty);
                self.local_schemes[local.0] = None;
            }
            None => {
                self.infer.level += 1;
                let t = self.infer(&l.init);
                self.infer.level -= 1;
                let level = self.infer.level;
                let scheme = self.generalize(&t, level);
                self.local_schemes[local.0] = Some(scheme);
            }
        }
    }

    /// `x <- expr` / `_ <- expr`：右边是 `Option T` 或 `Result T E`，绑定 `x: T`；
    /// `None` / `Err` 原样作为当前函数的返回值，所以函数必须返回同形状的类型
    ///（`Result` 还要同一个错误类型；跨错误类型的平铺在 M6）。
    fn check_early_return(&mut self, e: &EarlyReturn) {
        let inferred = self.infer(&e.init);
        let ty = self.infer.resolve(&inferred);
        let span = e.init.span;
        let (bound, shape, err_ty) = match &ty {
            Type::Error => (Type::Error, None, None),
            Type::Sum(s) if s.id == SumId::Option && s.args.len() == 1 => {
                (s.args[0].clone(), Some("Option"), None)
            }
            Type::Sum(s) if s.id == SumId::Result && s.args.len() == 2 => {
                (s.args[0].clone(), Some("Result"), Some(s.args[1].clone()))
            }
            other => {
                self.error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!(
                        "`<-` 的右边需要 `Option T` 或 `Result T E`，得到 `{}`",
                        self.show(other)
                    ),
                );
                (Type::Error, None, None)
            }
        };
        // `名字: 类型 <- …`：载荷类型必须与注解一致，绑定取注解类型。
        let bound = match &e.ty {
            Some(annot) => {
                let annot = self.resolve_type(annot);
                self.expect_type(&bound, &annot, e.span, "`<-` 绑定的注解");
                if annot == Type::Error {
                    bound
                } else {
                    self.infer.resolve(&annot)
                }
            }
            None => bound,
        };
        if let Some(local) = e.local {
            self.local_types[local.0] = bound;
        }
        let Some(shape) = shape else {
            return;
        };
        let Some(ret) = self.current_ret.clone() else {
            self.error(
                codes::TYPE_MISMATCH,
                e.span,
                "`<-` 只能用在函数或 lambda 体里：顶层值绑定没有可以提前返回的函数",
            );
            return;
        };
        let ret = self.infer.resolve(&ret);
        let ret_shape = match &ret {
            Type::Sum(s)
                if (s.id == SumId::Option && shape == "Option")
                    || (s.id == SumId::Result && shape == "Result") =>
            {
                Some(s.clone())
            }
            _ => None,
        };
        match ret_shape {
            None => match &ret {
                Type::Error => {}
                // 函数的返回类型还是推断变量：`<-` 把它定成同形状的和类型。
                Type::Var(_) => {
                    self.quiet_unify(&ret, &ty);
                }
                other => {
                    let ret = self.show(other);
                    self.error(
                        codes::TYPE_MISMATCH,
                        e.span,
                        format!(
                            "`<-` 的右边是 `{shape} …`，遇到 `{}` 要把它原样作为返回值，但函数返回 `{ret}`：函数的返回类型要是同形状的 `{shape} T`",
                            if shape == "Option" { "None" } else { "Err" }
                        ),
                    );
                }
            },
            Some(s) => {
                // 同形状：载荷类型合一；`Result` 还要同一个错误类型（跨错误类型的平铺在 M6）。
                if shape == "Result" {
                    let declared_err = s.args.get(1).cloned().unwrap_or(Type::Error);
                    let err_ty = err_ty.clone().unwrap_or(Type::Error);
                    if declared_err != Type::Error
                        && err_ty != Type::Error
                        && self.infer.unify(&declared_err, &err_ty).is_err()
                    {
                        let err = self.show(&err_ty);
                        let ret = self.show(&ret);
                        self.error(
                            codes::TYPE_MISMATCH,
                            e.span,
                            format!(
                                "`<-` 的右边错误类型是 `{err}`，但函数返回 `{ret}`：M4 只支持同错误类型的提前返回（跨错误类型的平铺在 M6，先用 `case` 自己处理）"
                            ),
                        );
                        return;
                    }
                }
                if let Err(err) = self.infer.unify(&ret, &ty) {
                    let shown = self.show(&ty);
                    self.report_unify(
                        err,
                        &ty,
                        &ret,
                        span,
                        &format!(
                            "`<-` 的右边是 `{shown}`，遇到 `{}` 时要原样作为返回值，但函数返回",
                            if shape == "Option" { "None" } else { "Err" }
                        ),
                    );
                }
            }
        }
    }

    // ---- 检查位 ----

    /// 检查位：按期望类型检查表达式。期望类型是推断变量 / 未知时退回推断再合一。
    fn check(&mut self, expr: &Expr, expected: &Type) {
        let expected = self.infer.resolve(expected);
        match &expected {
            Type::Error | Type::Abort => {
                // 期望类型已报错：里面的字面量（`Leaf`、`None`）不再报“推断不出”级联。
                let mark = self.literals.len();
                self.infer(expr);
                for v in self.literals[mark..].iter().copied() {
                    self.infer.mark_determined(v);
                }
            }
            // 期望是变量：只能推断（lambda 的参数 fresh），然后把变量定成推断结果。
            Type::Var(_) => {
                let t = self.infer(expr);
                if let Err(err) = self.infer.unify(&t, &expected) {
                    self.report_unify(err, &t, &expected, expr.span, "这个表达式");
                }
            }
            _ => match &expr.kind {
                ExprKind::If { cond, then, else_ } => {
                    self.check_if(expr.span, cond, then, else_.as_ref(), &expected);
                }
                ExprKind::Block(b) => {
                    self.block(b, Some(&expected));
                }
                ExprKind::Lambda { params, body } => {
                    self.check_lambda(expr.span, params, body, &expected);
                }
                ExprKind::Case(case) => {
                    self.check_case(expr.span, case, Some(&expected));
                }
                ExprKind::List(elems) => self.check_list(expr.span, elems, &expected),
                ExprKind::Tuple(elems) => self.check_tuple(expr.span, elems, &expected),
                ExprKind::Record(fields) => self.check_record(expr.span, fields, &expected),
                ExprKind::Binary {
                    op: BinaryOp::Concat,
                    lhs,
                    rhs,
                } => {
                    let actual = self.concat(expr.span, lhs, rhs);
                    self.expect_type(&actual, &expected, expr.span, "这个表达式");
                }
                ExprKind::Var(Var::Ctor(ctor)) => {
                    let actual = self.ctor_value(expr.span, *ctor);
                    self.expect_type(&actual, &expected, expr.span, "这个表达式");
                }
                ExprKind::Call {
                    callee,
                    args: ctor_args,
                } if matches!(callee.kind, ExprKind::Var(Var::Ctor(_))) => {
                    let ExprKind::Var(Var::Ctor(ctor)) = callee.kind else {
                        unreachable!()
                    };
                    let actual = self.ctor_call(expr.span, ctor, ctor_args, Some(&expected));
                    self.expect_type(&actual, &expected, expr.span, "这个表达式");
                }
                ExprKind::Call {
                    callee,
                    args: builtin_args,
                } if matches!(callee.kind, ExprKind::Var(Var::Builtin(_))) => {
                    let ExprKind::Var(Var::Builtin(builtin)) = callee.kind else {
                        unreachable!()
                    };
                    let actual = self.builtin_call(builtin, callee.span, builtin_args, expr.span);
                    self.expect_type(&actual, &expected, expr.span, "这个表达式");
                }
                _ => {
                    let actual = self.infer(expr);
                    self.expect_type(&actual, &expected, expr.span, "这个表达式");
                }
            },
        }
    }

    /// lambda 只在检查位有意义：参数类型逐个取自期望的函数类型（M3a 不猜类型）。
    fn check_lambda(&mut self, span: Span, params: &[LambdaParam], body: &Block, expected: &Type) {
        let Some((expected_params, ret, effect)) = expected.as_fn() else {
            if *expected != Type::Error {
                self.error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!("lambda 需要函数类型，期望 `{}`", self.show(expected)),
                );
            }
            return;
        };
        if params.len() != expected_params.len() {
            self.error(
                codes::ARITY,
                span,
                format!(
                    "lambda 有 {} 个参数，期望的函数类型 `{}` 需要 {} 个",
                    params.len(),
                    self.show(expected),
                    expected_params.len()
                ),
            );
        }
        for (param, ty) in params.iter().zip(expected_params) {
            if let Some(local) = param.local {
                self.local_types[local.0] = ty.clone();
            }
        }
        // lambda 体的效应对照期望函数类型的箭头，而不是外层函数的：创建 lambda 本身是纯的。
        let arrow = effect.arrow().unwrap_or(ArrowKind::PURE);
        self.check_body(
            body,
            Some(ret),
            Some(ret.clone()),
            Some(effect),
            arrow,
            span,
        );
    }

    /// 推断位的 lambda：每个参数一个 fresh 变量，体在更深一层推断，返回类型先放一个变量
    ///（`<-` 据它检查提前返回），最后与体的类型合一。效应就是体的效应。
    fn infer_lambda(&mut self, span: Span, params: &[LambdaParam], body: &Block) -> Type {
        self.infer.level += 1;
        let level = self.infer.level;
        let types: Vec<Type> = params
            .iter()
            .map(|p| {
                let v = self.infer.fresh(
                    level,
                    p.name.span,
                    VarOrigin::LambdaParam(p.name.name.clone()),
                );
                if let Some(local) = p.local {
                    self.local_types[local.0] = Type::Var(v);
                }
                Type::Var(v)
            })
            .collect();
        let ret = self
            .infer
            .fresh(level, span, VarOrigin::Ret("lambda".to_string()));
        let (ty, effect) = self.check_body(
            body,
            None,
            Some(Type::Var(ret)),
            None,
            ArrowKind::PURE,
            span,
        );
        if let Err(err) = self.infer.unify(&Type::Var(ret), &ty) {
            let (a, b) = self.show2(&ty, &Type::Var(ret));
            self.error(
                codes::TYPE_MISMATCH,
                body.span,
                format!("lambda 体的类型是 `{a}`，但 `<-` 提前返回要求它返回 `{b}`"),
            );
            let _ = err;
        }
        self.infer.level -= 1;
        Type::fn_(types, Type::Var(ret), effect)
    }

    /// 两个分支：期望是函数 / 容器 / 和类型时两个分支都按期望检查（lambda、空 list、
    /// `None` 由它定）；其余期望先推断再合一（保留“分支类型不同”的单独诊断）。
    fn check_if(
        &mut self,
        span: Span,
        cond: &Expr,
        then: &Block,
        else_: Option<&Block>,
        expected: &Type,
    ) -> Type {
        let cond_ty = self.infer(cond);
        self.expect_type(&cond_ty, &Type::Bool, cond.span, "if 条件");
        let Some(else_block) = else_ else {
            // 没有 else：整个 if 是 `()`，分支的值被丢弃。
            let then_ty = self.block(then, None);
            self.discard(then_ty, then.span);
            match self.infer.resolve(expected) {
                Type::Error | Type::Abort | Type::Var(_) => {}
                _ => self.expect_type(&Type::Unit, expected, span, "没有 else 的 if 表达式"),
            }
            return Type::Unit;
        };
        if matches!(
            expected,
            Type::Fn { .. } | Type::List(_) | Type::Tuple(_) | Type::Record(_) | Type::Sum(_)
        ) {
            self.block(then, Some(expected));
            self.block(else_block, Some(expected));
            return self.infer.resolve(expected);
        }
        let then_block_ty = self.block(then, None);
        let then_ty = self.infer.resolve(&then_block_ty);
        let else_block_ty = self.block(else_block, None);
        let else_ty = self.infer.resolve(&else_block_ty);
        if then_ty == Type::Error || else_ty == Type::Error {
            return Type::Error;
        }
        // `abort(…)` 不返回：另一个分支的类型就是 if 的类型。
        let result = if then_ty == Type::Abort {
            else_ty.clone()
        } else if else_ty == Type::Abort {
            then_ty.clone()
        } else if let Err(err) = self.infer.unify(&then_ty, &else_ty) {
            let (a, b) = self.show2(&then_ty, &else_ty);
            let _ = err;
            let diag = Diagnostic::error(codes::BRANCH_MISMATCH, span, "if 两个分支类型不同")
                .with_label(then.span, format!("这个分支是 `{a}`"))
                .with_label(else_block.span, format!("这个分支是 `{b}`"));
            self.diagnostics.push(diag);
            return Type::Error;
        } else {
            self.infer.resolve(&then_ty)
        };
        match self.infer.resolve(expected) {
            Type::Error | Type::Abort => {}
            Type::Var(_) => {
                self.quiet_unify(&result, expected);
            }
            _ => self.expect_type(&result, expected, span, "if 表达式"),
        }
        result
    }

    /// 被丢弃的值（没有 else 的 if 分支）：`()` / abort / 已报错都可以，推断变量定成 `()`。
    fn discard(&mut self, ty: Type, span: Span) {
        let ty = self.infer.resolve(&ty);
        match ty {
            Type::Unit | Type::Abort | Type::Error => {}
            Type::Var(_) => self.quiet_unify(&ty, &Type::Unit),
            t => self.error(
                codes::TYPE_MISMATCH,
                span,
                format!("没有 else 的 if 类型为 `()`，但分支的类型是 `{t}`（值被丢弃）"),
            ),
        }
    }

    // ---- 推断位 ----

    /// 推断位：推导表达式的类型。
    fn infer(&mut self, expr: &Expr) -> Type {
        match &expr.kind {
            ExprKind::Lit(Lit::Int(_)) => Type::Int,
            ExprKind::Lit(Lit::Bool(_)) => Type::Bool,
            ExprKind::Lit(Lit::Unit) => Type::Unit,
            ExprKind::Lit(Lit::Char(_)) => Type::Char,
            ExprKind::Lit(Lit::Str(parts)) => {
                // 插值表达式按普通规则检查；函数值（含容器里的）不能插值——
                // 函数值的显示语义设计未定，不擅自规定（M3b）。类型还是变量时无法证明
                // 它不是函数值，同样拒绝（VM 的 make_str 会拒绝闭包）。
                for part in parts {
                    if let StrPart::Interp(inner) = part {
                        let t = self.infer(inner);
                        let t = self.infer.resolve(&t);
                        match t {
                            Type::Error | Type::Abort => {}
                            Type::Var(v) => {
                                let shown = self.show(&t);
                                let info = self.infer.info(v).clone();
                                let diag = Diagnostic::error(
                                    codes::NO_INFER,
                                    inner.span,
                                    format!(
                                        "无法确定插值表达式的类型 `{shown}`：函数值不能插值（显示语义设计未定）"
                                    ),
                                )
                                .with_label(info.span, format!("`{shown}` 是{}", info.origin.describe()))
                                .with_help("给参数 / 绑定写类型注解，让插值的类型是具体的数据类型");
                                self.diagnostics.push(diag);
                            }
                            _ => match self.type_fn_content(&t) {
                                FnContent::Data => {}
                                FnContent::Function => {
                                    self.unsupported(
                                        inner.span,
                                        "函数值插值（函数值的显示语义设计未定）",
                                    );
                                }
                                FnContent::Unknown => {
                                    let pending_literal = self.has_pending_ambiguous_literal(&t);
                                    if !pending_literal {
                                        self.error(
                                            codes::NO_INFER,
                                            inner.span,
                                            format!(
                                                "无法确定插值表达式的类型 `{}` 是否含函数值：泛型参数可以实例化成函数，而函数显示语义未定",
                                                self.show(&t)
                                            ),
                                        );
                                    }
                                }
                            },
                        }
                    }
                }
                Type::Str
            }
            ExprKind::Tuple(elems) => Type::Tuple(elems.iter().map(|e| self.infer(e)).collect()),
            ExprKind::List(elems) => self.infer_list(expr.span, elems),
            ExprKind::Record(fields) => self.infer_record(fields),
            ExprKind::Name(_) | ExprKind::Error => Type::Error,
            // 顶层函数与顶层值一样可以作为值使用（M3a）；泛化的按引用实例化。
            ExprKind::Var(Var::Top(def)) => self.top_ref(*def, expr.span),
            ExprKind::Var(Var::Local(id)) => self.local_ref(*id, expr.span),
            ExprKind::Lambda { params, body } => self.infer_lambda(expr.span, params, body),
            ExprKind::Var(Var::Ctor(ctor)) => self.ctor_value(expr.span, *ctor),
            ExprKind::Var(Var::Builtin(builtin)) => {
                let name = builtin_name(*builtin);
                if matches!(builtin, Builtin::Abort | Builtin::Assert) {
                    self.error(
                        codes::TYPE_MISMATCH,
                        expr.span,
                        format!("`{name}` 不是值：只能调用 `{name}(…)`"),
                    );
                } else {
                    self.unsupported(
                        expr.span,
                        format!("内建函数 `{name}` 作为值传递（M4 只支持直接调用）"),
                    );
                }
                Type::Error
            }
            ExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            } => {
                let t = self.infer(operand);
                self.expect_type(&t, &Type::Int, operand.span, "一元 `-` 的操作数");
                Type::Int
            }
            ExprKind::Binary { op, lhs, rhs } => self.binary(expr.span, *op, lhs, rhs),
            ExprKind::Call {
                callee,
                args: ctor_args,
            } if matches!(callee.kind, ExprKind::Var(Var::Ctor(_))) => {
                let ExprKind::Var(Var::Ctor(ctor)) = callee.kind else {
                    unreachable!()
                };
                self.ctor_call(expr.span, ctor, ctor_args, None)
            }
            ExprKind::Call {
                callee,
                args: builtin_args,
            } if matches!(callee.kind, ExprKind::Var(Var::Builtin(_))) => {
                let ExprKind::Var(Var::Builtin(builtin)) = callee.kind else {
                    unreachable!()
                };
                self.builtin_call(builtin, callee.span, builtin_args, expr.span)
            }
            ExprKind::Call { callee, args } => self.call(expr.span, callee, args),
            ExprKind::If { cond, then, else_ } => {
                self.check_if(expr.span, cond, then, else_.as_ref(), &Type::Error)
            }
            ExprKind::Case(case) => self.check_case(expr.span, case, None),
            ExprKind::Block(b) => self.block(b, None),
            ExprKind::Index { obj, index } => {
                let obj_ty = self.infer(obj);
                let idx_ty = self.infer(index);
                self.expect_type(&idx_ty, &Type::Int, index.span, "下标");
                let obj_ty = self.infer.resolve(&obj_ty);
                match &obj_ty {
                    Type::List(elem) => {
                        self.aborting(expr.span, "索引 `[…]` 可能越界");
                        (**elem).clone()
                    }
                    Type::Str => {
                        self.aborting(expr.span, "索引 `[…]` 可能越界");
                        Type::Char
                    }
                    Type::Error => Type::Error,
                    Type::Var(_) => {
                        self.error(
                            codes::TYPE_MISMATCH,
                            obj.span,
                            format!(
                                "无法确定索引对象的类型 `{}`：list 与 String 都可以索引，写类型注解",
                                self.show(&obj_ty)
                            ),
                        );
                        Type::Error
                    }
                    other => {
                        self.error(
                            codes::TYPE_MISMATCH,
                            obj.span,
                            format!("只有 list 与 String 可以索引，得到 `{}`", self.show(other)),
                        );
                        Type::Error
                    }
                }
            }
            ExprKind::Slice {
                obj, start, end, ..
            } => {
                let obj_ty = self.infer(obj);
                for bound in start.iter().chain(end.iter()) {
                    let t = self.infer(bound);
                    self.expect_type(&t, &Type::Int, bound.span, "切片的端点");
                }
                let obj_ty = self.infer.resolve(&obj_ty);
                match &obj_ty {
                    Type::List(_) | Type::Str => obj_ty,
                    Type::Error => Type::Error,
                    Type::Var(_) => {
                        self.error(
                            codes::TYPE_MISMATCH,
                            obj.span,
                            format!(
                                "无法确定切片对象的类型 `{}`：list 与 String 都可以切片，写类型注解",
                                self.show(&obj_ty)
                            ),
                        );
                        Type::Error
                    }
                    other => {
                        self.error(
                            codes::TYPE_MISMATCH,
                            obj.span,
                            format!("只有 list 与 String 可以切片，得到 `{}`", self.show(other)),
                        );
                        Type::Error
                    }
                }
            }
            // 字段访问只对记录开放（UFCS 三级解析的第 1 级）；其余 `.` 是 M6 的方法调用。
            ExprKind::Member { obj, name } => {
                let obj_ty = self.infer(obj);
                let obj_ty = self.infer.resolve(&obj_ty);
                match &obj_ty {
                    Type::Record(fields) => match fields.iter().find(|(n, _)| n == &name.name) {
                        Some((_, t)) => t.clone(),
                        None => {
                            let shown = self.show(&obj_ty);
                            self.error(
                                codes::TYPE_MISMATCH,
                                name.span,
                                format!("记录 `{shown}` 没有字段 `{}`", name.name),
                            );
                            Type::Error
                        }
                    },
                    Type::Error => Type::Error,
                    Type::Var(_) => {
                        let shown = self.show(&obj_ty);
                        self.error(
                            codes::TYPE_MISMATCH,
                            name.span,
                            format!(
                                "无法确定 `{shown}` 的记录类型，不能读字段 `{}`：写类型注解",
                                name.name
                            ),
                        );
                        Type::Error
                    }
                    _ => {
                        self.unsupported(expr.span, "方法调用 / UFCS（`.` 目前只对记录字段开放）");
                        Type::Error
                    }
                }
            }
        }
    }

    /// 构造器引用（不带实参）：空构造器就是它的和类型值；`None` 的 `Option T` 由上下文
    /// 定（fresh 变量）；带载荷的构造器不能裸用。
    fn ctor_value(&mut self, span: Span, ctor: CtorId) -> Type {
        let decl = self.ctor(ctor);
        let name = decl.name.clone();
        if decl.takes_positional_arg() || decl.takes_record() {
            self.error(
                codes::ARITY,
                span,
                format!(
                    "构造器 `{name}` 需要 1 个参数，得到 0 个（`{} …`）",
                    if decl.takes_record() {
                        format!("{name} {{…}}")
                    } else {
                        name.clone()
                    }
                ),
            );
            return Type::Error;
        }
        self.ctor_result(ctor, span, false)
    }

    /// 构造器应用。期望类型是同一和类型时载荷按它的类型参数检查（双向）；否则类型参数
    /// 每个 fresh：`Some v` 推断位可得 `Option T`；`Ok v` / `Err e` 的另一半是 E3007 候选。
    fn ctor_call(
        &mut self,
        span: Span,
        ctor: CtorId,
        args: &[Expr],
        expected: Option<&Type>,
    ) -> Type {
        let decl = self.ctor(ctor);
        let name = decl.name.clone();
        let wants = usize::from(decl.takes_positional_arg() || decl.takes_record());
        if args.len() != wants {
            self.error(
                codes::ARITY,
                span,
                format!("构造器 `{name}` 需要 {wants} 个参数，得到 {}", args.len()),
            );
            for arg in args {
                self.infer(arg);
            }
            return Type::Error;
        }
        let arg = &args[0];
        match ctor {
            builtin_ctor::SOME => {
                let t = self.infer(arg);
                let t = self.infer.resolve(&t);
                Type::sum(SumId::Option, "Option", vec![t])
            }
            builtin_ctor::OK => {
                let t = self.infer(arg);
                let t = self.infer.resolve(&t);
                let e = self.literal_var(span, VarOrigin::Ok(t.clone()));
                Type::sum(SumId::Result, "Result", vec![t, Type::Var(e)])
            }
            builtin_ctor::ERR => {
                let t = self.infer(arg);
                let t = self.infer.resolve(&t);
                let ok = self.literal_var(span, VarOrigin::Err(t.clone()));
                Type::sum(SumId::Result, "Result", vec![Type::Var(ok), t])
            }
            _ if decl.takes_positional_arg() => {
                let sum = self.expected_or_fresh_sum(ctor, expected, span);
                let arg_ty = self
                    .ctor_arg_types(ctor, &sum)
                    .into_iter()
                    .next()
                    .unwrap_or(Type::Error);
                self.check(arg, &arg_ty);
                Type::Sum(sum)
            }
            _ if decl.takes_record() => {
                let sum = self.expected_or_fresh_sum(ctor, expected, span);
                let mut sorted = self.ctor_fields(ctor, &sum).unwrap_or_default();
                sorted.sort_by(|a, b| a.0.cmp(&b.0));
                self.check(arg, &Type::Record(sorted));
                Type::Sum(sum)
            }
            _ => self.ctor_value(span, ctor),
        }
    }

    /// 期望类型是同一和类型（类型参数个数也对）时直接用它，否则每个类型参数 fresh。
    fn expected_or_fresh_sum(
        &mut self,
        ctor: CtorId,
        expected: Option<&Type>,
        span: Span,
    ) -> SumType {
        if let Some(t) = expected {
            let t = self.infer.resolve(t);
            if let Type::Sum(s) = &t {
                if self.ctor_matches_sum(ctor, s)
                    && s.args.len() == self.type_arity(self.ctor(ctor).owner)
                {
                    return s.clone();
                }
            }
        }
        match self.ctor_result(ctor, span, false) {
            Type::Sum(s) => s,
            _ => SumType::new(SumId::Option, "Option", Vec::new()),
        }
    }

    /// `++`：两个 String 或两个元素类型相同的 list；两边都无法确定时拒绝（VM 只会拼接
    /// 这两种）。
    fn concat(&mut self, span: Span, lhs: &Expr, rhs: &Expr) -> Type {
        let lt = self.infer(lhs);
        let rt = self.infer(rhs);
        if lt == Type::Error || rt == Type::Error {
            return Type::Error;
        }
        if let Err(err) = self.infer.unify(&lt, &rt) {
            match err {
                UnifyError::Mismatch { .. } => {
                    let (a, b) = self.show2(&lt, &rt);
                    self.error(
                        codes::TYPE_MISMATCH,
                        span,
                        format!(
                            "`++` 需要两个 String 或两个元素类型相同的 list，得到 `{a}` 与 `{b}`"
                        ),
                    );
                }
                UnifyError::Occurs { .. } => {
                    self.report_unify(err, &lt, &rt, span, "`++` 的操作数")
                }
            }
            return Type::Error;
        }
        let t = self.infer.resolve(&lt);
        match t {
            Type::Str | Type::List(_) | Type::Abort => t,
            Type::Var(_) => {
                let shown = self.show(&t);
                self.error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!(
                        "`++` 需要两个 String 或两个元素类型相同的 list，但两边的类型 `{shown}` 无法确定：写类型注解"
                    ),
                );
                Type::Error
            }
            other => {
                let shown = self.show(&other);
                self.error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!("`++` 需要两个 String 或两个元素类型相同的 list，得到 `{shown}` 与 `{shown}`"),
                );
                Type::Error
            }
        }
    }

    fn binary(&mut self, span: Span, op: BinaryOp, lhs: &Expr, rhs: &Expr) -> Type {
        let symbol = op.symbol();
        match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem => {
                let lt = self.infer(lhs);
                let rt = self.infer(rhs);
                self.expect_type(&lt, &Type::Int, lhs.span, format!("`{symbol}` 的左操作数"));
                self.expect_type(&rt, &Type::Int, rhs.span, format!("`{symbol}` 的右操作数"));
                if matches!(op, BinaryOp::Div | BinaryOp::Rem) {
                    self.aborting(span, format!("`{symbol}` 的除数可能为 0"));
                }
                Type::Int
            }
            BinaryOp::Pow => {
                self.infer(lhs);
                self.infer(rhs);
                self.unsupported(span, "运算符 `^`");
                Type::Error
            }
            BinaryOp::Concat => self.concat(span, lhs, rhs),
            BinaryOp::Eq | BinaryOp::Ne => {
                let lt = self.infer(lhs);
                let rt = self.infer(rhs);
                let same = self.same_operands(span, symbol, &lt, &rt);
                let t = self.infer.resolve(&lt);
                match t {
                    Type::Error | Type::Abort => {}
                    Type::Var(_) if same => {
                        let shown = self.show(&t);
                        self.error(
                            codes::TYPE_MISMATCH,
                            span,
                            format!(
                                "`{symbol}` 两边的类型 `{shown}` 无法确定：函数值不能比较相等，写类型注解让它是具体的数据类型"
                            ),
                        );
                    }
                    t if same => {
                        // 只有两边同型才报函数相等未支持；Fn == Int 只报类型不同，
                        // 避免同一位置同时产生 E3001 与 E4001。容器里的函数值同样不可比较，
                        // 不能按指针或捕获偷偷比较（M3b）。
                        match self.type_fn_content(&t) {
                            FnContent::Data => {}
                            FnContent::Function => {
                                if matches!(t, Type::Fn { .. }) {
                                    self.unsupported(
                                        span,
                                        "函数值的相等比较（设计未定义函数相等）",
                                    );
                                } else {
                                    self.unsupported(
                                        span,
                                        "含函数值的容器不能比较相等（函数值不可比较）",
                                    );
                                }
                            }
                            FnContent::Unknown => {
                                let pending_literal = self.has_pending_ambiguous_literal(&t);
                                if !pending_literal {
                                    self.error(
                                        codes::NO_INFER,
                                        span,
                                        format!(
                                            "无法确定 `{symbol}` 两边的类型 `{}` 是否含函数值：泛型参数可以实例化成函数，而函数相等未定义；请改用具体数据类型",
                                            self.show(&t)
                                        ),
                                    );
                                }
                            }
                        }
                    }
                    _ => {}
                }
                Type::Bool
            }
            BinaryOp::Lt | BinaryOp::Gt | BinaryOp::Le | BinaryOp::Ge => {
                let lt = self.infer(lhs);
                let rt = self.infer(rhs);
                for (t, at, side) in [(&lt, lhs.span, "左"), (&rt, rhs.span, "右")] {
                    let t = self.infer.resolve(t);
                    if !matches!(
                        t,
                        Type::Error | Type::Int | Type::Str | Type::Char | Type::Var(_)
                    ) {
                        let shown = self.show(&t);
                        self.error(
                            codes::TYPE_MISMATCH,
                            at,
                            format!(
                                "`{symbol}` 的{side}操作数应为 Int、Char 或 String，得到 `{shown}`"
                            ),
                        );
                    }
                }
                self.same_operands(span, symbol, &lt, &rt);
                let t = self.infer.resolve(&lt);
                if matches!(t, Type::Var(_)) {
                    let shown = self.show(&t);
                    self.error(
                        codes::TYPE_MISMATCH,
                        span,
                        format!(
                            "`{symbol}` 两边的类型 `{shown}` 无法确定：只有 Int、Char 或 String 可以比较大小，写类型注解"
                        ),
                    );
                }
                Type::Bool
            }
            BinaryOp::And | BinaryOp::Or => {
                let lt = self.infer(lhs);
                let rt = self.infer(rhs);
                self.expect_type(&lt, &Type::Bool, lhs.span, format!("`{symbol}` 的左操作数"));
                self.expect_type(&rt, &Type::Bool, rhs.span, format!("`{symbol}` 的右操作数"));
                Type::Bool
            }
        }
    }

    /// `==` `!=` `<` … 两边类型合一；不同就报。返回两边是否是同一类型（已报错的不算）。
    fn same_operands(&mut self, span: Span, symbol: &str, lt: &Type, rt: &Type) -> bool {
        if *lt == Type::Error || *rt == Type::Error {
            return false;
        }
        match self.infer.unify(lt, rt) {
            Ok(()) => true,
            Err(err) => {
                match err {
                    UnifyError::Mismatch { .. } => {
                        let (a, b) = self.show2(lt, rt);
                        self.error(
                            codes::TYPE_MISMATCH,
                            span,
                            format!("`{symbol}` 两边类型不同：`{a}` 与 `{b}`"),
                        );
                    }
                    UnifyError::Occurs { .. } => self.report_unify(
                        err,
                        lt,
                        rt,
                        span,
                        format!("`{symbol}` 的操作数").as_str(),
                    ),
                }
                false
            }
        }
    }

    /// 调用：顶层函数的直接调用与函数值的间接调用用同一套参数检查；区别只在 lower
    /// 发 `Call` 还是 `CallIndirect`。被调函数的效应并进当前函数体。被调方的类型还是
    /// 推断变量时，按实参个数把它定成函数类型。
    fn call(&mut self, span: Span, callee: &Expr, args: &[Expr]) -> Type {
        // `r.f(...)`：f 是记录的函数字段时按字段类型调用（字段访问是 UFCS 三级解析的
        // 第 1 级）；字段不存在或非记录时是方法调用（UFCS / `with` 等内建方法），M6 才支持。
        if let ExprKind::Member { obj, name } = &callee.kind {
            let obj_ty = self.infer(obj);
            let obj_ty = self.infer.resolve(&obj_ty);
            return match &obj_ty {
                Type::Record(fields) => match fields.iter().find(|(n, _)| n == &name.name) {
                    Some((_, t)) => {
                        let field_ty = t.clone();
                        self.apply_fn(callee.span, None, field_ty, args, span)
                    }
                    None => {
                        let shown = self.show(&obj_ty);
                        self.unsupported(
                            name.span,
                            format!(
                                "方法调用 `{}.{}`（UFCS 与 `with` 等内建方法尚未支持）",
                                shown, name.name
                            ),
                        );
                        for arg in args {
                            self.infer(arg);
                        }
                        Type::Error
                    }
                },
                Type::Error => {
                    for arg in args {
                        self.infer(arg);
                    }
                    Type::Error
                }
                _ => {
                    self.unsupported(callee.span, "方法调用 / UFCS（`.` 目前只对记录字段开放）");
                    for arg in args {
                        self.infer(arg);
                    }
                    Type::Error
                }
            };
        }
        let direct_name = match callee.kind {
            ExprKind::Var(Var::Top(def)) if matches!(self.decls[def.0].kind, DeclKind::Func(_)) => {
                Some(self.decls[def.0].name.name.clone())
            }
            _ => None,
        };
        let callee_ty = self.infer(callee);
        self.apply_fn(callee.span, direct_name, callee_ty, args, span)
    }

    /// 被调值已求出类型后的统一实参检查。
    fn apply_fn(
        &mut self,
        callee_span: Span,
        direct_name: Option<String>,
        callee_ty: Type,
        args: &[Expr],
        span: Span,
    ) -> Type {
        let callee_ty = self.infer.resolve(&callee_ty);
        let what = match &direct_name {
            Some(name) => format!("函数 `{name}`"),
            None => "函数值".to_string(),
        };
        let callee_ty = match &callee_ty {
            Type::Var(v) => {
                let origin = VarOrigin::Call(match &direct_name {
                    Some(name) => format!("`{name}`"),
                    None => "函数值".to_string(),
                });
                let params: Vec<Type> = args
                    .iter()
                    .map(|_| Type::Var(self.infer.fresh_here(callee_span, origin.clone())))
                    .collect();
                let ret = Type::Var(self.infer.fresh_here(callee_span, origin));
                let f = Type::fn_(params, ret, Effect::PURE);
                self.quiet_unify(&Type::Var(*v), &f);
                f
            }
            _ => callee_ty,
        };
        let Some((params, ret, effect)) = callee_ty.as_fn() else {
            if callee_ty != Type::Error {
                self.error(
                    codes::NOT_CALLABLE,
                    callee_span,
                    format!("`{}` 不是函数，不能调用", self.show(&callee_ty)),
                );
            }
            return Type::Error;
        };
        let (params, ret) = (params.to_vec(), ret.clone());
        if args.len() != params.len() {
            let args_span = args
                .first()
                .map_or(span, |a| a.span)
                .to(args.last().map_or(span, |a| a.span));
            self.error(
                codes::ARITY,
                args_span,
                format!(
                    "{what} 需要 {} 个参数，得到 {} 个",
                    params.len(),
                    args.len()
                ),
            );
        }
        for (arg, param_ty) in args.iter().zip(&params) {
            self.check(arg, param_ty);
        }
        // 多出来的实参没有参数类型可对，但里面的错误（未定义、类型不符）仍要报。
        for extra in args.iter().skip(params.len()) {
            self.infer(extra);
        }
        // 调用效应传播：`~>` 的被调函数把中止染给调用方（设计：中止染色）。
        if effect.abort {
            let site = match &direct_name {
                Some(name) => format!("调用了可能中止的 `~>` 函数 `{name}`"),
                None => "调用了可能中止的 `~>` 函数值".to_string(),
            };
            self.aborting(span, site);
        }
        if effect.world {
            self.effect.world = true;
        }
        ret
    }

    /// 内建函数：类型按实参确定（没有字典，逐个写死）。元素类型不被约束的 `length` /
    /// `reverse` 直接看实参的结构，`[]` 的元素变量留给上下文（E3007 候选）。
    fn builtin_call(
        &mut self,
        builtin: Builtin,
        _name_span: Span,
        args: &[Expr],
        span: Span,
    ) -> Type {
        let name = builtin_name(builtin);
        let arity = match builtin {
            Builtin::Length
            | Builtin::Reverse
            | Builtin::First
            | Builtin::Last
            | Builtin::Sum
            | Builtin::Min
            | Builtin::Max
            | Builtin::Abort
            | Builtin::Assert => 1,
            Builtin::Get | Builtin::Contains | Builtin::IntDiv | Builtin::IntRem => 2,
        };
        if args.len() != arity {
            self.error(
                codes::ARITY,
                span,
                format!(
                    "内建函数 `{name}` 需要 {arity} 个参数，得到 {} 个",
                    args.len()
                ),
            );
            for arg in args {
                self.infer(arg);
            }
            return Type::Error;
        }
        match builtin {
            Builtin::Abort => {
                self.check(&args[0], &Type::Str);
                self.aborting(span, "`abort` 不返回");
                Type::Abort
            }
            Builtin::Assert => {
                self.check(&args[0], &Type::Bool);
                self.aborting(span, "`assert` 可能失败");
                Type::Unit
            }
            Builtin::Length => {
                let t = self.container_arg(&args[0], name);
                if matches!(t, Type::Error) {
                    Type::Error
                } else {
                    Type::Int
                }
            }
            Builtin::Reverse => {
                // String 不是 [Char]：reverse 只属于 list（tour.eko 容器函数节）。
                let t = self.infer(&args[0]);
                match self.infer.resolve(&t) {
                    Type::List(_) | Type::Error => t,
                    Type::Var(_) => {
                        let shown = self.show(&t);
                        self.error(
                            codes::TYPE_MISMATCH,
                            args[0].span,
                            format!("`reverse` 需要 list，得到 `{shown}`：写类型注解"),
                        );
                        Type::Error
                    }
                    other => {
                        let shown = self.show(&other);
                        self.error(
                            codes::TYPE_MISMATCH,
                            args[0].span,
                            format!("`reverse` 需要 list，得到 `{shown}`"),
                        );
                        Type::Error
                    }
                }
            }
            Builtin::Get | Builtin::First | Builtin::Last => {
                if builtin == Builtin::Get {
                    let idx = self.infer(&args[1]);
                    self.expect_type(&idx, &Type::Int, args[1].span, "`get` 的下标");
                }
                let t = if builtin == Builtin::Get {
                    self.container_arg(&args[0], name)
                } else {
                    let t = self.infer(&args[0]);
                    match self.infer.resolve(&t) {
                        Type::List(_) | Type::Error => t,
                        Type::Var(_) => {
                            let shown = self.show(&t);
                            self.error(
                                codes::TYPE_MISMATCH,
                                args[0].span,
                                format!(
                                    "`{name}` 需要 list，得到 `{shown}`（String 请用 `get`）：写类型注解"
                                ),
                            );
                            return Type::Error;
                        }
                        other => {
                            let shown = self.show(&other);
                            self.error(
                                codes::TYPE_MISMATCH,
                                args[0].span,
                                format!("`{name}` 需要 list，得到 `{shown}`（String 请用 `get`）"),
                            );
                            return Type::Error;
                        }
                    }
                };
                match self.infer.resolve(&t) {
                    Type::List(elem) => Type::sum(SumId::Option, "Option", vec![*elem]),
                    Type::Str => Type::sum(SumId::Option, "Option", vec![Type::Char]),
                    _ => Type::Error,
                }
            }
            Builtin::Sum | Builtin::Min | Builtin::Max => {
                let t = self.infer(&args[0]);
                self.expect_type(
                    &t,
                    &Type::list(Type::Int),
                    args[0].span,
                    format!("`{name}` 的参数").as_str(),
                );
                match self.infer.resolve(&t) {
                    Type::List(_) if builtin == Builtin::Sum => Type::Int,
                    Type::List(_) => Type::sum(SumId::Option, "Option", vec![Type::Int]),
                    _ => Type::Error,
                }
            }
            Builtin::Contains => {
                let t = self.infer(&args[0]);
                let elem = match self.infer.resolve(&t) {
                    Type::List(elem) => *elem,
                    Type::Error => {
                        self.infer(&args[1]);
                        return Type::Error;
                    }
                    Type::Var(_) => {
                        let shown = self.show(&t);
                        self.error(
                            codes::TYPE_MISMATCH,
                            args[0].span,
                            format!(
                                "`contains` 需要 list，得到 `{shown}`：写类型注解（String 的子串查找是 `has`）"
                            ),
                        );
                        self.infer(&args[1]);
                        return Type::Error;
                    }
                    other => {
                        let shown = self.show(&other);
                        self.error(
                            codes::TYPE_MISMATCH,
                            args[0].span,
                            format!(
                                "`contains` 需要 list，得到 `{shown}`（String 的子串查找是 `has`）"
                            ),
                        );
                        self.infer(&args[1]);
                        return Type::Error;
                    }
                };
                self.check(&args[1], &elem);
                let elem = self.infer.resolve(&elem);
                match self.type_fn_content(&elem) {
                    FnContent::Data => {}
                    FnContent::Function => {
                        self.unsupported(span, "`contains` 比较含函数值的 list（函数值不可比较）");
                    }
                    FnContent::Unknown => {
                        if !self.has_pending_ambiguous_literal(&elem) {
                            self.error(
                                codes::NO_INFER,
                                span,
                                format!(
                                    "无法确定 `contains` 的元素类型 `{}` 是否含函数值：请改用具体数据类型",
                                    self.show(&elem)
                                ),
                            );
                        }
                    }
                }
                Type::Bool
            }
            Builtin::IntDiv | Builtin::IntRem => {
                self.check(&args[0], &Type::Int);
                self.check(&args[1], &Type::Int);
                Type::sum(
                    SumId::Result,
                    "Result",
                    vec![
                        Type::Int,
                        self.sum_type(TypeOwner::IntErr, "IntErr", Vec::new()),
                    ],
                )
            }
        }
    }

    /// 内建函数的第一个参数必须是 list 或 String；返回它的类型（list 带元素类型）。
    fn container_arg(&mut self, arg: &Expr, name: &str) -> Type {
        let t = self.infer(arg);
        let t = self.infer.resolve(&t);
        match t {
            Type::List(_) | Type::Str | Type::Error => t,
            Type::Var(_) => {
                let shown = self.show(&t);
                self.error(
                    codes::TYPE_MISMATCH,
                    arg.span,
                    format!("`{name}` 需要 list 或 String，得到 `{shown}`：写类型注解"),
                );
                Type::Error
            }
            other => {
                let shown = self.show(&other);
                self.error(
                    codes::TYPE_MISMATCH,
                    arg.span,
                    format!("`{name}` 需要 list 或 String，得到 `{shown}`"),
                );
                Type::Error
            }
        }
    }

    /// list 字面量的推断位：空 list 的元素类型是一个字面量来源的变量（由合一确定，到
    /// 声明结束仍没定就 E3007）；非空要求元素类型合一。
    fn infer_list(&mut self, span: Span, elems: &[Expr]) -> Type {
        let Some((first, rest)) = elems.split_first() else {
            let v = self.literal_var(span, VarOrigin::EmptyList);
            return Type::list(Type::Var(v));
        };
        let first_ty = self.infer(first);
        for e in rest {
            let t = self.infer(e);
            if let Err(err) = self.infer.unify(&first_ty, &t) {
                match err {
                    UnifyError::Mismatch { .. } => {
                        let first_ty = self.infer.resolve(&first_ty);
                        let t = self.infer.resolve(&t);
                        if first_ty != Type::Error && t != Type::Error {
                            let (a, b) = self.show2(&first_ty, &t);
                            self.error(
                                codes::TYPE_MISMATCH,
                                e.span,
                                format!("list 元素类型不同：第一个是 `{a}`，这个是 `{b}`"),
                            );
                        }
                    }
                    UnifyError::Occurs { .. } => {
                        self.report_unify(err, &first_ty, &t, e.span, "list 元素")
                    }
                }
            }
        }
        let first_ty = self.infer.resolve(&first_ty);
        if first_ty == Type::Error {
            Type::Error
        } else {
            Type::list(first_ty)
        }
    }

    /// list 字面量的检查位：期望是 list 时元素逐个按元素类型检查（嵌套空 list 由此确定）；
    /// 期望是变量时推断再合一；其余退回推断再比对。
    fn check_list(&mut self, span: Span, elems: &[Expr], expected: &Type) {
        match expected {
            Type::List(elem) => {
                for e in elems {
                    self.check(e, elem);
                }
            }
            Type::Error | Type::Abort => {
                for e in elems {
                    self.infer(e);
                }
            }
            Type::Var(_) => {
                let actual = self.infer_list(span, elems);
                if let Err(err) = self.infer.unify(&actual, expected) {
                    self.report_unify(err, &actual, expected, span, "list 字面量");
                }
            }
            _ => {
                let actual = self.infer_list(span, elems);
                self.expect_type(&actual, expected, span, "list 字面量");
            }
        }
    }

    /// 元组字面量的检查位：期望是元组时按位置逐个检查，否则退回推断再比对。
    fn check_tuple(&mut self, span: Span, elems: &[Expr], expected: &Type) {
        match expected {
            Type::Tuple(types) => {
                if elems.len() != types.len() {
                    let shown = self.show(expected);
                    self.error(
                        codes::TYPE_MISMATCH,
                        span,
                        format!(
                            "元组字面量有 {} 个元素，期望 `{shown}`（{} 个）",
                            elems.len(),
                            types.len()
                        ),
                    );
                }
                for (e, t) in elems.iter().zip(types) {
                    self.check(e, t);
                }
                for extra in elems.iter().skip(types.len()) {
                    self.infer(extra);
                }
            }
            Type::Error | Type::Abort => {
                for e in elems {
                    self.infer(e);
                }
            }
            Type::Var(_) => {
                let actual = Type::Tuple(elems.iter().map(|e| self.infer(e)).collect());
                if let Err(err) = self.infer.unify(&actual, expected) {
                    self.report_unify(err, &actual, expected, span, "元组字面量");
                }
            }
            _ => {
                let actual = Type::Tuple(elems.iter().map(|e| self.infer(e)).collect());
                self.expect_type(&actual, expected, span, "元组字面量");
            }
        }
    }

    /// 记录字面量的推断位：字段重复报 E3001；类型按字段名排序，与书写顺序无关。
    fn infer_record(&mut self, fields: &[RecordField]) -> Type {
        self.check_record_fields(fields);
        let mut out: Vec<(String, Type)> = fields
            .iter()
            .map(|f| (f.name.name.clone(), self.infer(&f.value)))
            .collect();
        out.sort_by(|a, b| a.0.cmp(&b.0));
        Type::Record(out)
    }

    /// 记录字面量的检查位：期望是记录时字段集合必须恰好一致——缺失、未知、重复都报
    /// E3001；字段值按期望的字段类型检查（嵌套记录、空 list 字段由此确定）。
    fn check_record(&mut self, span: Span, fields: &[RecordField], expected: &Type) {
        match expected {
            Type::Record(expected_fields) => {
                self.check_record_fields(fields);
                let shown = self.show(expected);
                for (name, _) in expected_fields {
                    if !fields.iter().any(|f| f.name.name == *name) {
                        self.error(
                            codes::TYPE_MISMATCH,
                            span,
                            format!("记录缺少字段 `{name}`（期望 `{shown}`）"),
                        );
                    }
                }
                for f in fields {
                    match expected_fields.iter().find(|(n, _)| n == &f.name.name) {
                        Some((_, t)) => self.check(&f.value, t),
                        None => self.error(
                            codes::TYPE_MISMATCH,
                            f.name.span,
                            format!("记录没有字段 `{}`（期望 `{shown}`）", f.name.name),
                        ),
                    }
                }
            }
            Type::Error | Type::Abort => {
                for f in fields {
                    self.infer(&f.value);
                }
            }
            Type::Var(_) => {
                let actual = self.infer_record(fields);
                if let Err(err) = self.infer.unify(&actual, expected) {
                    self.report_unify(err, &actual, expected, span, "记录字面量");
                }
            }
            _ => {
                let actual = self.infer_record(fields);
                self.expect_type(&actual, expected, span, "记录字面量");
            }
        }
    }

    /// 记录字面量 / 类型共用的重复字段检查。
    fn check_record_fields(&mut self, fields: &[RecordField]) {
        for (i, f) in fields.iter().enumerate() {
            if fields[..i].iter().any(|g| g.name.name == f.name.name) {
                self.error(
                    codes::TYPE_MISMATCH,
                    f.name.span,
                    format!("记录字段 `{}` 重复", f.name.name),
                );
            }
        }
    }

    /// `case`：被匹配值的类型、每个分支的模式 / 守卫 / 体，然后穷尽性与不可达分析。
    /// 检查位每个分支体按期望类型检查；推断位要求各分支类型合一。模式可以把还是变量的
    /// 被匹配值定成某个形状（`case x: Some v -> …` 让 `x: Option …`）。
    fn check_case(&mut self, span: Span, case: &CaseExpr, expected: Option<&Type>) -> Type {
        let scrutinee = case.scrutinee.as_ref().map(|s| self.infer(s));
        let scrutinee = scrutinee.map(|t| self.infer.resolve(&t));
        if scrutinee.is_none() {
            for b in &case.branches {
                if !matches!(b.pattern.kind, PatternKind::Wild | PatternKind::Error) {
                    self.error(
                        codes::TYPE_MISMATCH,
                        b.pattern.span,
                        "`case:` 没有被匹配值，模式只能是 `_`（分支靠 `if` 守卫分派）",
                    );
                }
            }
        }
        let expected = expected.map(|t| self.infer.resolve(t));
        let check_mode = matches!(
            &expected,
            Some(t) if !matches!(t, Type::Error | Type::Abort | Type::Var(_))
        );
        let mut branch_types: Vec<Type> = Vec::with_capacity(case.branches.len());
        let mut rows: Vec<(bool, &Pattern)> = Vec::with_capacity(case.branches.len());
        let mut patterns_ok = true;
        for branch in &case.branches {
            patterns_ok &= self.check_pattern(&branch.pattern, scrutinee.as_ref());
            if let Some(guard) = &branch.guard {
                let t = self.infer(guard);
                self.expect_type(&t, &Type::Bool, guard.span, "case 守卫");
            }
            let body_ty = match &expected {
                Some(t) if check_mode => {
                    self.block(&branch.body, Some(t));
                    t.clone()
                }
                _ => {
                    let body_ty = self.block(&branch.body, None);
                    self.infer.resolve(&body_ty)
                }
            };
            branch_types.push(body_ty);
            rows.push((branch.guard.is_some(), &branch.pattern));
        }
        // 穷尽性：没有守卫的分支必须覆盖被匹配值的全部构造器 / 字面量空间。
        // 模式本身有错时不再分析（已报的原因足够，避免级联出“不穷尽”）。模式可能刚把
        // 被匹配值的推断变量定成某个形状，这里重新解析一次。
        let scrutinee = scrutinee.map(|t| self.infer.resolve(&t));
        match &scrutinee {
            Some(ty) if *ty != Type::Error && patterns_ok => {
                self.check_exhaustive(span, ty, &rows);
                self.check_reachable(Some(ty), &rows);
            }
            Some(_) => {}
            None => {
                if patterns_ok && !rows.iter().any(|(guarded, _)| !guarded) {
                    self.error(
                        codes::NON_EXHAUSTIVE,
                        span,
                        "`case:` 的分支都带守卫：守卫可能全为 False，需要一个不带 `if` 的 `_ ->` 分支",
                    );
                } else if patterns_ok {
                    self.check_reachable(None, &rows);
                }
            }
        }
        // 类型：检查位各分支已按期望检查；推断位要求一致（abort 分支不算）。
        let mut agreed: Option<(usize, Type)> = None;
        for (i, t) in branch_types.iter().enumerate() {
            match t {
                Type::Error => return Type::Error,
                Type::Abort => continue,
                _ => {}
            }
            if let Some((j, prev)) = &agreed {
                let j = *j;
                let prev = prev.clone();
                if let Err(_err) = self.infer.unify(&prev, t) {
                    let (a, b) = self.show2(&prev, t);
                    let diag = Diagnostic::error(codes::BRANCH_MISMATCH, span, "case 分支类型不同")
                        .with_label(case.branches[j].body.span, format!("这个分支是 `{a}`"))
                        .with_label(case.branches[i].body.span, format!("这个分支是 `{b}`"));
                    self.diagnostics.push(diag);
                    return Type::Error;
                }
            } else {
                agreed = Some((i, t.clone()));
            }
        }
        let result = match agreed {
            Some((_, t)) => t,
            // 全部分支都是 abort（或没有分支）：不返回。
            None if !branch_types.is_empty() => Type::Abort,
            None => return Type::Error,
        };
        if let Some(Type::Var(_)) = expected {
            // 推断位但外层给了变量（如省略的返回类型）：把结果并进去。
            if let Err(err) = self.infer.unify(&result, expected.as_ref().unwrap()) {
                self.report_unify(
                    err,
                    &result,
                    expected.as_ref().unwrap(),
                    span,
                    "case 表达式",
                );
            }
        }
        self.infer.resolve(&result)
    }

    // ---- 合一与诊断 ----

    /// 不会失败的合一（变量 ↔ 具体形状）；失败时也只静默处理，避免级联。
    fn quiet_unify(&mut self, a: &Type, b: &Type) {
        let _ = self.infer.unify(a, b);
    }

    /// 检查位的最终比对：合一；函数类型允许效应子类型（纯函数值给 `~>` 参数位）。
    fn expect_type(&mut self, actual: &Type, expected: &Type, span: Span, what: impl AsRef<str>) {
        let expected = self.infer.resolve(expected);
        let actual = self.infer.resolve(actual);
        if matches!(expected, Type::Error | Type::Abort)
            || matches!(actual, Type::Error | Type::Abort)
            || self.mentions_poisoned(&actual)
            || self.mentions_poisoned(&expected)
        {
            return;
        }
        // `abort(…)` 不返回：可以出现在任何类型的位置。
        // 函数类型的效应是子类型（types.eko）：纯函数值可以给 `~>` 的参数位，反过来不行。
        if let (Some((ap, ar, ae)), Some((ep, er, ee))) = (actual.as_fn(), expected.as_fn()) {
            if ap.len() == ep.len() && ae != ee && ee.allows(ae) {
                let mut ok = true;
                for (p, q) in ap.iter().zip(ep) {
                    if self.infer.unify(p, q).is_err() {
                        ok = false;
                        break;
                    }
                }
                if ok && self.infer.unify(ar, er).is_ok() {
                    return;
                }
            }
        }
        if let Err(err) = self.infer.unify(&actual, &expected) {
            self.report_unify(err, &actual, &expected, span, what.as_ref());
        }
    }

    /// 把合一失败变成指向约束源码的诊断：主位置是需要它的表达式；rigid 变量不匹配时标签
    /// 指到签名里声明它的位置，无限类型标签指到变量引入处。
    fn report_unify(
        &mut self,
        err: UnifyError,
        actual: &Type,
        expected: &Type,
        span: Span,
        what: &str,
    ) {
        let actual = self.infer.resolve(actual);
        let expected = self.infer.resolve(expected);
        if let UnifyError::Mismatch { left, right } = &err {
            if self.mentions_poisoned(left) || self.mentions_poisoned(right) {
                return;
            }
        }
        self.poison_rigids(&actual);
        self.poison_rigids(&expected);
        let (a, e) = self.show2(&actual, &expected);
        let mut diag = Diagnostic::error(
            codes::TYPE_MISMATCH,
            span,
            format!("{what}需要 `{e}`，得到 `{a}`"),
        );
        match err {
            UnifyError::Mismatch { left, right } => {
                let left = self.infer.resolve(&left);
                let right = self.infer.resolve(&right);
                let (l, r) = self.show2(&left, &right);
                match (&left, &right) {
                    (Type::Rigid(x), Type::Rigid(y)) => {
                        let xi = self.infer.rigid_info(x).clone();
                        let yi = self.infer.rigid_info(y).clone();
                        diag = diag
                            .with_label(xi.span, format!("`{}` 在这里声明（{}）", xi.name, xi.what))
                            .with_label(yi.span, format!("`{}` 在这里声明（{}）", yi.name, yi.what))
                            .with_help(format!(
                                "类型变量 `{}` 与 `{}` 是各自签名里声明的不同变量，不能互换；相互递归的泛型函数请把返回类型写全，或统一用同一个变量名在各自的签名里声明",
                                xi.name, yi.name
                            ));
                    }
                    (Type::Rigid(x), other) | (other, Type::Rigid(x)) => {
                        let xi = self.infer.rigid_info(x).clone();
                        let o = self.show(other);
                        diag = diag
                            .with_label(
                                xi.span,
                                format!("`{}` 在这里声明：它在定义里是固定的，可以是任何类型（{}）", xi.name, xi.what),
                            )
                            .with_help(format!(
                                "`{}` 表示任意类型，定义里不能把它当成 `{o}`；要它必须是 `{o}` 就把签名里的 `{}` 改成 `{o}`",
                                xi.name, xi.name
                            ));
                    }
                    _ => {
                        if left != actual || right != expected {
                            diag = diag.with_help(format!("其中 `{l}` 与 `{r}` 不同"));
                        }
                    }
                }
            }
            UnifyError::Occurs { var, ty } => {
                let info = self.infer.info(var).clone();
                let t = self.show(&ty);
                let v = self.show(&Type::Var(var));
                diag = Diagnostic::error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!("{what}的类型不能无限嵌套：`{v}` 不能同时是 `{t}`"),
                )
                .with_label(info.span, format!("`{v}` 是{}", info.origin.describe()))
                .with_help(
                    "递归的数据要经过和类型 / list / 记录声明（`Tree: type a = …`、`[a]`），不能让一个值的类型直接包含它自己",
                );
            }
        }
        self.diagnostics.push(diag);
    }

    /// 泛化并检查：跟着值一起被量化的字面量来源变量（`[]` / `None` / `Ok` / `Err` / 裸构造器），
    /// 如果没有任何 lambda 参数 / 返回类型 / 模式撑着，就是在盲目生成无意义的多态值
    ///（`xs := []` 会成为 `∀a. [a]`）。报 E3007 并把方案换成 `Error`，后面的使用不级联。
    fn generalize(&mut self, t: &Type, level: u32) -> Scheme {
        let scheme = self.infer.generalize(t, level);
        if self.report_ambiguous_in(&scheme.ty) {
            return Scheme {
                vars: Vec::new(),
                ty: Type::Error,
            };
        }
        scheme
    }

    /// 类型里仍然自由、字面量来源、且没有“有意义”来源撑着的变量：逐个报（同一等价类只报
    /// 一次）。返回是否有一个这样的变量。
    fn report_ambiguous_in(&mut self, t: &Type) -> bool {
        let mut any = false;
        for v in self.infer.free_vars(t) {
            if self.class_is_ambiguous(v) {
                any = true;
                self.report_ambiguous(v);
            }
        }
        any
    }

    /// 该类型里的未知变量是否会由后面的空字面量诊断报告；若是，相等 / 插值 / contains
    /// 不再追加一条“可能含函数”的级联诊断。
    fn has_pending_ambiguous_literal(&self, t: &Type) -> bool {
        self.infer
            .free_vars(t)
            .into_iter()
            .any(|v| self.class_is_ambiguous(v))
    }

    /// 等价类里有字面量来源的成员、没有 lambda 参数 / 返回类型 / 模式的成员，且到现在还没
    /// 绑定：它的类型没有任何东西能确定。
    fn class_is_ambiguous(&self, root: TVar) -> bool {
        if self.infer.info(root).determined {
            return false;
        }
        self.literals
            .iter()
            .any(|v| matches!(self.infer.resolve_var(*v), Type::Var(r) if r == root))
    }

    /// 报 E3007，指到这个等价类里第一个字面量；同一等价类只报一次。
    fn report_ambiguous(&mut self, root: TVar) -> bool {
        if !self.reported.insert(root) {
            return false;
        }
        let Some(v) = self
            .literals
            .iter()
            .copied()
            .find(|v| matches!(self.infer.resolve_var(*v), Type::Var(r) if r == root))
        else {
            return false;
        };
        let info = self.infer.info(v).clone();
        let (msg, help) = match &info.origin {
            VarOrigin::EmptyList => (
                "推断不出空 list `[]` 的元素类型".to_string(),
                "写类型注解（`xs: [Int] = []`），或让类型来自参数 / 返回类型 / 另一边的操作数".to_string(),
            ),
            VarOrigin::None => (
                "推断不出 `None` 的类型：`Option T` 的 `T` 要由上下文确定".to_string(),
                "写类型注解（`x: Option Int = None`），或让类型来自参数 / 返回类型 / 另一边的操作数".to_string(),
            ),
            VarOrigin::Ok(t) => (
                format!(
                    "推断不出 `Ok …` 的类型：`Result T E` 的错误类型 `E` 要由上下文确定（成功类型是 `{}`）",
                    self.show(t)
                ),
                "写类型注解（`x: Result Int IntErr = Ok 3`），或让类型来自参数 / 返回类型 / 另一边的操作数".to_string(),
            ),
            VarOrigin::Err(t) => (
                format!(
                    "推断不出 `Err …` 的类型：`Result T E` 的成功类型 `T` 要由上下文确定（错误类型是 `{}`）",
                    self.show(t)
                ),
                "写类型注解（`x: Result Int IntErr = Err DivByZero`），或让类型来自参数 / 返回类型 / 另一边的操作数".to_string(),
            ),
            VarOrigin::CtorParam {
                ctor,
                owner,
                param,
            } => (
                format!(
                    "推断不出构造器 `{ctor}` 的类型参数：`{owner} {param}` 的 `{param}` 要由上下文确定"
                ),
                format!(
                    "写类型注解（`t: {owner} Int = {ctor}`），或让类型来自参数 / 返回类型 / 另一边的操作数"
                ),
            ),
            _ => return false,
        };
        self.diagnostics
            .push(Diagnostic::error(codes::NO_INFER, info.span, msg).with_help(help));
        true
    }

    /// 声明结束：字面量来源的变量到现在还没被任何东西约束（`length([])`、`[] == []`、
    /// 把 `[]` / `Leaf` 传给泛型参数），报 E3007；每个等价类只报一次。
    fn ambiguous_literals(&mut self) {
        let roots: Vec<TVar> = self
            .literals
            .iter()
            .filter_map(|v| match self.infer.resolve_var(*v) {
                Type::Var(root) => Some(root),
                _ => None,
            })
            .collect();
        for root in roots {
            if self.class_is_ambiguous(root) {
                self.report_ambiguous(root);
            }
        }
    }

    // ---- 模式 ----

    /// 模式的类型规则：字面量对被匹配值的类型、构造器属于被匹配值的和类型、字段名与
    /// 字段数、元组元数；绑定拿到对应的类型。被匹配值还是推断变量时由模式把它定成
    /// 相应的形状。返回 `false` 表示模式本身有错（穷尽性分析把它当通配，避免级联）。
    fn check_pattern(&mut self, pattern: &Pattern, ty: Option<&Type>) -> bool {
        let resolved = ty.map(|t| self.infer.resolve(t));
        let ty = resolved.as_ref();
        match &pattern.kind {
            PatternKind::Wild | PatternKind::Error => true,
            PatternKind::Binding { local, .. } => {
                if let (Some(local), Some(t)) = (local, ty) {
                    self.local_types[local.0] = t.clone();
                }
                true
            }
            PatternKind::Lit(lit) => {
                let want = match lit {
                    Lit::Int(_) => Type::Int,
                    Lit::Bool(_) => Type::Bool,
                    Lit::Str(_) => Type::Str,
                    Lit::Char(_) => Type::Char,
                    Lit::Unit => Type::Unit,
                };
                if let Some(t) = ty {
                    match t {
                        Type::Error => {}
                        Type::Var(_) => {
                            self.quiet_unify(t, &want);
                        }
                        t if *t != want => {
                            let (w, t) = self.show2(&want, t);
                            self.error(
                                codes::TYPE_MISMATCH,
                                pattern.span,
                                format!(
                                    "字面量模式 `{}` 需要 `{w}`，被匹配值是 `{t}`",
                                    lit_text(lit)
                                ),
                            );
                        }
                        _ => {}
                    }
                }
                true
            }
            PatternKind::Tuple(elems) => {
                let ty = match ty {
                    Some(Type::Var(v)) => {
                        let fresh: Vec<Type> = (0..elems.len())
                            .map(|_| {
                                Type::Var(self.infer.fresh_here(
                                    pattern.span,
                                    VarOrigin::Pattern("元组模式".to_string()),
                                ))
                            })
                            .collect();
                        let t = Type::Tuple(fresh);
                        self.quiet_unify(&Type::Var(*v), &t);
                        Some(t)
                    }
                    other => other.cloned(),
                };
                match &ty {
                    Some(Type::Tuple(types)) => {
                        if elems.len() != types.len() {
                            let shown = self.show(ty.as_ref().unwrap());
                            self.error(
                                codes::TYPE_MISMATCH,
                                pattern.span,
                                format!(
                                    "元组模式有 {} 个元素，被匹配值是 `{shown}`（{} 个）",
                                    elems.len(),
                                    types.len()
                                ),
                            );
                        }
                        for (e, t) in elems.iter().zip(types) {
                            self.check_pattern(e, Some(t));
                        }
                        true
                    }
                    Some(Type::Error) => {
                        for e in elems {
                            self.check_pattern(e, Some(&Type::Error));
                        }
                        true
                    }
                    Some(other) => {
                        let shown = self.show(other);
                        self.error(
                            codes::TYPE_MISMATCH,
                            pattern.span,
                            format!("元组模式要匹配元组，被匹配值是 `{shown}`"),
                        );
                        false
                    }
                    None => {
                        self.error(
                            codes::TYPE_MISMATCH,
                            pattern.span,
                            "`case:` 没有被匹配值，模式只能是 `_`",
                        );
                        false
                    }
                }
            }
            PatternKind::Ctor(c) => self.check_ctor_pattern(pattern.span, c, ty),
        }
    }

    fn check_ctor_pattern(&mut self, span: Span, c: &CtorPattern, ty: Option<&Type>) -> bool {
        let Some(ctor) = c.ctor else {
            return false;
        };
        let decl = self.ctor(ctor);
        let name = decl.name.clone();
        let Some(ty) = ty else {
            self.error(
                codes::TYPE_MISMATCH,
                span,
                "`case:` 没有被匹配值，模式只能是 `_`",
            );
            return false;
        };
        let owner = self.ctor_owner_name(ctor);
        // 被匹配值还是推断变量：这个模式把它定成构造器的和类型。
        let ty = match ty {
            Type::Var(_) => {
                let result = self.ctor_result(ctor, span, true);
                self.quiet_unify(ty, &result);
                self.infer.resolve(&result)
            }
            _ => ty.clone(),
        };
        let Type::Sum(sum) = &ty else {
            if ty != Type::Error {
                let shown = self.show(&ty);
                self.error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!(
                        "构造器 `{name}` 属于类型 `{owner}`，但被匹配值是 `{shown}`，不是和类型"
                    ),
                );
            } else {
                self.bindings_error(&c.args);
                for f in &c.fields {
                    self.bindings_error(std::slice::from_ref(&f.pattern));
                }
            }
            return false;
        };
        if !self.ctor_matches_sum(ctor, sum) {
            let shown = self.show(&ty);
            self.error(
                codes::TYPE_MISMATCH,
                span,
                format!("构造器 `{name}` 属于类型 `{owner}`，但被匹配值是 `{shown}`"),
            );
            return false;
        }
        let arg_types = self.ctor_arg_types(ctor, sum);
        let fields = self.ctor_fields(ctor, sum);
        let positional = !arg_types.is_empty() && fields.is_none();
        // 位置载荷模式：`Some p`、`Err (Msg m)`；记录载荷构造器的 `Rect _` / `Rect r` 把整个
        // 记录当一个值丢弃 / 绑定。多出来的参数（`Cat a b`）按元数报错。
        if !c.args.is_empty() {
            if c.args.len() != 1 {
                self.error(
                    codes::ARITY,
                    span,
                    format!(
                        "构造器 `{name}` 只有 1 个载荷，模式写了 {} 个（{}）",
                        c.args.len(),
                        if fields.is_some() {
                            format!("{name} _ 或 {name} {{…}}")
                        } else if positional {
                            format!("{name} _")
                        } else {
                            format!("{name} 不带载荷，模式不能写 {name} _")
                        }
                    ),
                );
                return false;
            }
            let arg = &c.args[0];
            if positional {
                return self.check_pattern(arg, arg_types.first());
            }
            if let Some(declared) = fields {
                let mut sorted = declared;
                sorted.sort_by(|a, b| a.0.cmp(&b.0));
                return self.check_pattern(arg, Some(&Type::Record(sorted)));
            }
            self.error(
                codes::ARITY,
                span,
                format!("构造器 `{name}` 不带载荷，模式不能写 `{name} _`（直接写 `{name}`）"),
            );
            return false;
        }
        if c.fields.is_empty() && !c.rest {
            if positional {
                let shown = self.show(arg_types.first().unwrap_or(&Type::Error));
                self.error(
                    codes::ARITY,
                    span,
                    format!(
                        "构造器 `{name}` 带一个载荷（类型 `{shown}`），模式要写 `{name} _`（`_` 丢弃载荷）"
                    ),
                );
                return false;
            }
            if let Some(declared) = &fields {
                let shown = self.show(&Type::Record(declared.clone()));
                self.error(
                    codes::ARITY,
                    span,
                    format!(
                        "构造器 `{name}` 带记录载荷 `{shown}`，模式要写字段 `{name} {{…}}，或用 `{name} _` 整体丢弃"
                    ),
                );
                return false;
            }
            return true;
        }
        let Some(declared) = fields else {
            let shown = self.show(arg_types.first().unwrap_or(&Type::Error));
            self.error(
                codes::TYPE_MISMATCH,
                span,
                format!(
                    "构造器 `{name}` 的载荷是一个位置参数（类型 `{shown}`），不是记录：模式写 `{name} r`，不能用 `{{…}}` 记录模式"
                ),
            );
            return false;
        };
        // 记录模式：名字按名字匹配（顺序无关），`_` 按位置丢弃第 n 个声明的字段；
        // 没有 `..` 时字段要列全。
        let mut matched = vec![false; declared.len()];
        let mut ok = true;
        for (i, field) in c.fields.iter().enumerate() {
            let position = match &field.name {
                Some(name) => match declared.iter().position(|(n, _)| n == &name.name) {
                    Some(p) => p,
                    None => {
                        let names = declared
                            .iter()
                            .map(|(n, _)| format!("`{n}`"))
                            .collect::<Vec<_>>()
                            .join("、");
                        self.error(
                            codes::TYPE_MISMATCH,
                            name.span,
                            format!(
                                "构造器 `{}` 没有字段 `{}`（未知字段；它的字段是 {names}）",
                                name.name, name.name
                            ),
                        );
                        ok = false;
                        continue;
                    }
                },
                None => {
                    if i >= declared.len() {
                        self.error(
                            codes::TYPE_MISMATCH,
                            field.pattern.span,
                            format!(
                                "记录模式里第 {} 个 `_` 没有对应的字段：`{name}` 只有 {} 个字段",
                                i + 1,
                                declared.len()
                            ),
                        );
                        ok = false;
                        continue;
                    }
                    i
                }
            };
            if matched[position] {
                self.error(
                    codes::TYPE_MISMATCH,
                    field.pattern.span,
                    format!("记录模式里字段 `{}` 出现了两次", declared[position].0),
                );
                ok = false;
                continue;
            }
            matched[position] = true;
            let field_ty = declared[position].1.clone();
            ok &= self.check_pattern(&field.pattern, Some(&field_ty));
        }
        if !c.rest {
            if let Some(missing) = declared
                .iter()
                .zip(&matched)
                .find(|(_, m)| !**m)
                .map(|((name, _), _)| name.clone())
            {
                self.error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!("记录模式缺少字段 `{missing}`（记录模式字段要列全，或用 `..` 收尾）"),
                );
                ok = false;
            }
        }
        ok
    }

    /// 已知会报错的模式：把子模式里的绑定类型设为 Error，避免级联。
    fn bindings_error(&mut self, patterns: &[Pattern]) {
        fn mark(checker: &mut Checker, p: &Pattern) {
            match &p.kind {
                PatternKind::Binding {
                    local: Some(id), ..
                } => checker.local_types[id.0] = Type::Error,
                PatternKind::Ctor(c) => {
                    for arg in &c.args {
                        mark(checker, arg);
                    }
                    for f in &c.fields {
                        mark(checker, &f.pattern);
                    }
                }
                PatternKind::Tuple(elems) => {
                    for e in elems {
                        mark(checker, e)
                    }
                }
                _ => {}
            }
        }
        for p in patterns {
            mark(self, p);
        }
    }

    /// 构造器所属类型的显示名：泛型带上参数（`Tree a`、`Result a e`）。
    fn ctor_owner_name(&self, ctor: CtorId) -> String {
        match self.ctor(ctor).owner {
            TypeOwner::Option => "Option a".to_string(),
            TypeOwner::Result => "Result a e".to_string(),
            TypeOwner::IntErr => "IntErr".to_string(),
            TypeOwner::User(def) => {
                let params = self.type_param_rigids[def.0]
                    .iter()
                    .map(|r| r.name.to_string())
                    .collect::<Vec<_>>()
                    .join(" ");
                let name = &self.decls[def.0].name.name;
                if params.is_empty() {
                    name.clone()
                } else {
                    format!("{name} {params}")
                }
            }
        }
    }

    /// 穷尽性：不带守卫的分支必须覆盖被匹配值的全部取值空间。有限类型（和类型、Bool、
    /// `()`、元组）按构造器逐个检查，把全部没覆盖到的形状列出来；无限类型（Int、String、
    /// Char……）要求有 `_` / 绑定分支收尾。
    fn check_exhaustive(&mut self, span: Span, ty: &Type, rows: &[(bool, &Pattern)]) {
        let matrix: Vec<Vec<Pat>> = rows
            .iter()
            .filter(|(guarded, _)| !guarded)
            .map(|(_, p)| vec![Pat::Ast(p)])
            .collect();
        let missing = self.missing_shapes(ty, &matrix);
        if missing.is_empty() {
            return;
        }
        let shown: String = missing
            .iter()
            .map(|p| self.pattern_text(p))
            .collect::<Vec<_>>()
            .join("、");
        let infinite = self.type_heads(ty).is_none();
        let shown_ty = self.show(ty);
        let mut diag = Diagnostic::error(
            codes::NON_EXHAUSTIVE,
            span,
            format!("`case` 分支不穷尽：没有覆盖 `{shown}`"),
        );
        if infinite {
            diag = diag.with_help(format!(
                "`{shown_ty}` 的值无限多，字面量分支之后要有 `_` 或绑定模式收尾"
            ));
        } else {
            diag = diag.with_help("补上缺少的分支，或用 `_` 通配收尾");
        }
        self.diagnostics.push(diag);
    }

    /// 被匹配值类型里没被矩阵覆盖的形状（每个构造器至多一个见证）。
    fn missing_shapes(&self, ty: &Type, matrix: &[Vec<Pat>]) -> Vec<Pattern> {
        match self.type_heads(ty) {
            None => self
                .witness(std::slice::from_ref(ty), matrix, vec![Pat::Wild])
                .unwrap_or_default(),
            Some(heads) => heads
                .into_iter()
                .filter_map(|(head, arg_types)| {
                    let arity = arg_types.len();
                    let specialized = self.specialize(matrix, &head, arity);
                    let witness = self.witness(&arg_types, &specialized, vec![Pat::Wild; arity])?;
                    Some(self.rebuild(&head, &witness))
                })
                .collect(),
        }
    }

    /// 不可达分支：它匹配的值都被前面不带守卫的分支覆盖了（守卫分支不算覆盖）。
    fn check_reachable(&mut self, ty: Option<&Type>, rows: &[(bool, &Pattern)]) {
        let types: Vec<Type> = ty.map(|t| vec![t.clone()]).unwrap_or_default();
        for (i, (_, pattern)) in rows.iter().enumerate() {
            let before: Vec<Vec<Pat>> = rows[..i]
                .iter()
                .filter(|(guarded, _)| !guarded)
                .map(|(_, p)| {
                    if ty.is_some() {
                        vec![Pat::Ast(p)]
                    } else {
                        Vec::new()
                    }
                })
                .collect();
            if before.is_empty() {
                continue;
            }
            let row: Vec<Pat> = if ty.is_some() {
                vec![Pat::Ast(pattern)]
            } else {
                Vec::new()
            };
            if self.witness(&types, &before, row).is_some() {
                continue;
            }
            // 找出单独就能覆盖它的那个分支，给相关位置。
            let cover = rows[..i].iter().rev().find(|(guarded, p)| {
                !guarded
                    && self
                        .witness(
                            &types,
                            &[if ty.is_some() {
                                vec![Pat::Ast(p)]
                            } else {
                                Vec::new()
                            }],
                            if ty.is_some() {
                                vec![Pat::Ast(pattern)]
                            } else {
                                Vec::new()
                            },
                        )
                        .is_none()
            });
            let mut diag = Diagnostic::error(
                codes::UNREACHABLE,
                pattern.span,
                "这个分支不可达：它匹配的值都被前面的分支覆盖了",
            );
            if let Some((_, p)) = cover {
                diag = diag.with_label(p.span, "已经被这里的分支覆盖");
            }
            self.diagnostics.push(diag);
        }
    }

    /// 模式矩阵的 usefulness（带见证）：是否存在匹配 `v` 而不被 `matrix` 任何行覆盖的值？
    /// `types` 是各列的类型（构造器的载荷类型在特化时展开）。返回没被覆盖的形状（见证）。
    fn witness(&self, types: &[Type], matrix: &[Vec<Pat>], v: Vec<Pat>) -> Option<Vec<Pattern>> {
        if matrix.is_empty() {
            return Some(v.iter().map(|p| p.to_pattern()).collect());
        }
        if v.is_empty() {
            return None;
        }
        let ty0 = &types[0];
        match self.head_of(v[0]) {
            Some((head, subs)) => {
                let (arity, arg_types) = self.head_types(&head, ty0);
                let specialized = self.specialize(matrix, &head, arity);
                let mut new_types = arg_types;
                new_types.extend_from_slice(&types[1..]);
                let mut new_v = fit_subs(subs, arity);
                new_v.extend_from_slice(&v[1..]);
                let witness = self.witness(&new_types, &specialized, new_v)?;
                let mut out = vec![self.rebuild(&head, &witness[..arity])];
                out.extend_from_slice(&witness[arity..]);
                Some(out)
            }
            None => {
                // 首列全是通配 / 绑定：去掉这一列继续比（不按构造器拆分）。拆分会让递归类型
                //（`Node {left: Tree a, …}`）无限展开：`Leaf` 已覆盖后还要问“`Node` 的 `left`
                // 位有没有没覆盖的 `Tree`”，又是同一个问题。
                if matrix.iter().all(|row| self.head_of(row[0]).is_none()) {
                    return self.drop_column(types, matrix, v);
                }
                match self.type_heads(ty0) {
                    Some(heads) if heads.is_empty() => {
                        Some(v.iter().map(|p| p.to_pattern()).collect())
                    }
                    Some(heads) => {
                        for (head, arg_types) in heads {
                            let arity = arg_types.len();
                            let specialized = self.specialize(matrix, &head, arity);
                            let mut new_types = arg_types;
                            new_types.extend_from_slice(&types[1..]);
                            let mut new_v = vec![Pat::Wild; arity];
                            new_v.extend_from_slice(&v[1..]);
                            if let Some(witness) = self.witness(&new_types, &specialized, new_v) {
                                let mut out = vec![self.rebuild(&head, &witness[..arity])];
                                out.extend_from_slice(&witness[arity..]);
                                return Some(out);
                            }
                        }
                        None
                    }
                    // 无限类型：字面量分支覆盖不了全部，只有首列是通配 / 绑定的行才继续往下比。
                    None => {
                        let default: Vec<Vec<Pat>> = matrix
                            .iter()
                            .filter(|row| self.head_of(row[0]).is_none())
                            .map(|row| row[1..].to_vec())
                            .collect();
                        let witness = self.witness(&types[1..], &default, v[1..].to_vec())?;
                        let mut out = vec![Pattern {
                            kind: PatternKind::Wild,
                            span: Span::default(),
                        }];
                        out.extend(witness);
                        Some(out)
                    }
                }
            }
        }
    }

    /// 首列全是通配时去掉首列：见证的首列补一个通配。
    fn drop_column<'a>(
        &self,
        types: &[Type],
        matrix: &[Vec<Pat<'a>>],
        v: Vec<Pat<'a>>,
    ) -> Option<Vec<Pattern>> {
        let default: Vec<Vec<Pat>> = matrix.iter().map(|row| row[1..].to_vec()).collect();
        let witness = self.witness(&types[1..], &default, v[1..].to_vec())?;
        let mut out = vec![Pattern {
            kind: PatternKind::Wild,
            span: Span::default(),
        }];
        out.extend(witness);
        Some(out)
    }

    /// 一个类型的全部“构造器”与它们的载荷类型：和类型的变体、Bool 的 True / False、
    /// `()`、元组。无限类型（Int / String / Char / list / record / 函数 / 变量）返回 `None`。
    fn type_heads(&self, ty: &Type) -> Option<Vec<(Head, Vec<Type>)>> {
        match ty {
            Type::Bool => Some(vec![
                (Head::Lit(Lit::Bool(true)), Vec::new()),
                (Head::Lit(Lit::Bool(false)), Vec::new()),
            ]),
            Type::Unit => Some(vec![(Head::Lit(Lit::Unit), Vec::new())]),
            Type::Sum(sum) => Some(
                self.sum_ctors(sum)
                    .into_iter()
                    .map(|ctor| (Head::Ctor(ctor), self.ctor_arg_types(ctor, sum)))
                    .collect(),
            ),
            Type::Tuple(types) => Some(vec![(Head::Tuple(types.len()), types.clone())]),
            _ => None,
        }
    }

    fn head_types(&self, head: &Head, ty: &Type) -> (usize, Vec<Type>) {
        match head {
            Head::Ctor(ctor) => match ty.as_sum() {
                Some(sum) => {
                    let types = self.ctor_arg_types(*ctor, sum);
                    (types.len(), types)
                }
                None => (0, Vec::new()),
            },
            Head::Tuple(_) => match ty {
                Type::Tuple(types) => (types.len(), types.clone()),
                _ => (0, Vec::new()),
            },
            Head::Lit(_) => (0, Vec::new()),
        }
    }

    /// 模式头与它的子模式（按声明位置）。通配 / 绑定 / 已报错的模式返回 `None`。
    /// 记录载荷按**声明顺序**展开成字段数个位置：具名字段按名字落位，`_` 按书写位置，
    /// `..` 与没列出的字段是通配；`Rect _` / `Rect r` 这种整体位置模式展开成
    /// `字段数` 个位置，第一个是该模式，其余通配。
    fn head_of<'a>(&self, pat: Pat<'a>) -> Option<(Head, Vec<Pat<'a>>)> {
        let Pat::Ast(pattern) = pat else {
            return None;
        };
        match &pattern.kind {
            PatternKind::Wild | PatternKind::Binding { .. } | PatternKind::Error => None,
            PatternKind::Lit(lit) => Some((Head::Lit(lit.clone()), Vec::new())),
            PatternKind::Tuple(elems) => Some((
                Head::Tuple(elems.len()),
                elems.iter().map(Pat::Ast).collect(),
            )),
            PatternKind::Ctor(c) => {
                let ctor = c.ctor?;
                let head = Head::Ctor(ctor);
                let Some(declared) = self.ctor_field_names(ctor) else {
                    let subs = c.args.iter().map(Pat::Ast).collect();
                    return Some((head, subs));
                };
                let mut subs: Vec<Pat> = vec![Pat::Wild; declared.len()];
                if let Some(arg) = c.args.first() {
                    subs[0] = Pat::Ast(arg);
                }
                for (i, field) in c.fields.iter().enumerate() {
                    let position = match &field.name {
                        Some(name) => declared.iter().position(|n| n == &name.name)?,
                        None => i,
                    };
                    *subs.get_mut(position)? = Pat::Ast(&field.pattern);
                }
                Some((head, subs))
            }
        }
    }

    /// `S(head, matrix)`：首列是通配的行展开成 `arity` 个通配；首列是同一个头的行换成子模式；
    /// 其余行丢弃。
    fn specialize<'a>(
        &self,
        matrix: &[Vec<Pat<'a>>],
        head: &Head,
        arity: usize,
    ) -> Vec<Vec<Pat<'a>>> {
        let mut out = Vec::new();
        for row in matrix {
            match self.head_of(row[0]) {
                None => {
                    let mut new_row = vec![Pat::Wild; arity];
                    new_row.extend_from_slice(&row[1..]);
                    out.push(new_row);
                }
                Some((h, subs)) if &h == head => {
                    let mut new_row = fit_subs(subs, arity);
                    new_row.extend_from_slice(&row[1..]);
                    out.push(new_row);
                }
                Some(_) => {}
            }
        }
        out
    }

    /// 用子模式重建一个见证模式（只用于诊断）：`Cat _`、`Some None`、`Rect {w: 5, ..}`。
    fn rebuild(&self, head: &Head, subs: &[Pattern]) -> Pattern {
        let span = Span::default();
        let kind = match head {
            Head::Lit(lit) => PatternKind::Lit(lit.clone()),
            Head::Tuple(_) => PatternKind::Tuple(subs.to_vec()),
            Head::Ctor(ctor) => {
                let decl = self.ctor(*ctor);
                let mut pattern = CtorPattern {
                    name: Ident {
                        name: decl.name.clone(),
                        span,
                    },
                    ctor: Some(*ctor),
                    args: Vec::new(),
                    fields: Vec::new(),
                    rest: false,
                };
                match self.ctor_field_names(*ctor) {
                    Some(declared) => {
                        pattern.fields = declared
                            .iter()
                            .zip(subs)
                            .filter(|(_, p)| !matches!(p.kind, PatternKind::Wild))
                            .map(|(name, p)| PatternField {
                                name: Some(Ident {
                                    name: name.clone(),
                                    span,
                                }),
                                pattern: p.clone(),
                            })
                            .collect();
                        pattern.rest = true;
                    }
                    None => {
                        if let Some(p) = subs.first() {
                            pattern.args = vec![p.clone()];
                        }
                    }
                }
                PatternKind::Ctor(Box::new(pattern))
            }
        };
        Pattern { kind, span }
    }

    /// 见证的源码形式：`Some _`、`Err (Msg _)`、`(1, _)`、`Rect {w: _, ..}`。
    fn pattern_text(&self, pattern: &Pattern) -> String {
        match &pattern.kind {
            PatternKind::Wild | PatternKind::Error => "_".to_string(),
            PatternKind::Binding { name, .. } => name.name.clone(),
            PatternKind::Lit(Lit::Int(n)) => n.clone(),
            PatternKind::Lit(Lit::Bool(b)) => b.to_string(),
            PatternKind::Lit(Lit::Char(c)) => format!("'{c}'"),
            PatternKind::Lit(Lit::Str(_)) => "\"…\"".to_string(),
            PatternKind::Lit(Lit::Unit) => "()".to_string(),
            PatternKind::Tuple(elems) => format!(
                "({})",
                elems
                    .iter()
                    .map(|p| self.pattern_text(p))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            PatternKind::Ctor(c) => {
                let mut out = c.name.name.clone();
                if let Some(arg) = c.args.first() {
                    let inner = self.pattern_text(arg);
                    if matches!(arg.kind, PatternKind::Ctor(_) | PatternKind::Tuple(_)) {
                        out.push_str(&format!(" ({inner})"));
                    } else {
                        out.push_str(&format!(" {inner}"));
                    }
                } else if !c.fields.is_empty() || c.rest {
                    let parts: Vec<String> = c
                        .fields
                        .iter()
                        .map(|f| match &f.name {
                            Some(name) => {
                                format!("{}: {}", name.name, self.pattern_text(&f.pattern))
                            }
                            None => self.pattern_text(&f.pattern),
                        })
                        .chain(c.rest.then(|| "..".to_string()))
                        .collect();
                    out.push_str(&format!(" {{{}}}", parts.join(", ")));
                }
                out
            }
        }
    }
}

/// 访问类型里出现的全部显式类型变量。
fn for_each_rigid(t: &Type, f: &mut dyn FnMut(&RigidVar)) {
    match t {
        Type::Rigid(r) => f(r),
        Type::List(elem) => for_each_rigid(elem, f),
        Type::Tuple(elems) => elems.iter().for_each(|t| for_each_rigid(t, f)),
        Type::Record(fields) => fields.iter().for_each(|(_, t)| for_each_rigid(t, f)),
        Type::Sum(sum) => sum.args.iter().for_each(|t| for_each_rigid(t, f)),
        Type::Fn { params, ret, .. } => {
            params.iter().for_each(|t| for_each_rigid(t, f));
            for_each_rigid(ret, f);
        }
        _ => {}
    }
}

/// 字面量在诊断里的源码形式。
fn lit_text(lit: &Lit) -> String {
    match lit {
        Lit::Int(n) => n.clone(),
        Lit::Bool(b) => b.to_string(),
        Lit::Char(c) => format!("'{c}'"),
        Lit::Str(parts) => {
            let text: String = parts
                .iter()
                .map(|p| match p {
                    StrPart::Text(s) => s.clone(),
                    StrPart::Interp(_) => "{…}".to_string(),
                })
                .collect();
            format!("\"{text}\"")
        }
        Lit::Unit => "()".to_string(),
    }
}

fn builtin_name(builtin: Builtin) -> &'static str {
    match builtin {
        Builtin::Length => "length",
        Builtin::Reverse => "reverse",
        Builtin::Get => "get",
        Builtin::First => "first",
        Builtin::Last => "last",
        Builtin::Sum => "sum",
        Builtin::Contains => "contains",
        Builtin::Min => "min",
        Builtin::Max => "max",
        Builtin::IntDiv => "Int.div",
        Builtin::IntRem => "Int.rem",
        Builtin::Abort => "abort",
        Builtin::Assert => "assert",
    }
}

/// 模式写的子模式数与构造器的声明元数不一致（模式本身已报错）：补通配 / 截断，
/// 让矩阵算法的各行等宽。
fn fit_subs(subs: Vec<Pat>, arity: usize) -> Vec<Pat> {
    let mut subs = subs;
    subs.resize(arity, Pat::Wild);
    subs
}

/// 模式矩阵里的引用：AST 模式，或算法合成的通配。
#[derive(Clone, Copy, Debug)]
enum Pat<'a> {
    Wild,
    Ast(&'a Pattern),
}

impl Pat<'_> {
    fn to_pattern(self) -> Pattern {
        match self {
            Pat::Wild => Pattern {
                kind: PatternKind::Wild,
                span: Span::default(),
            },
            Pat::Ast(p) => p.clone(),
        }
    }
}

/// 模式的“头”：构造器、元组或字面量。通配 / 绑定没有头。
#[derive(Clone, Debug, PartialEq)]
enum Head {
    Ctor(CtorId),
    Tuple(usize),
    Lit(Lit),
}

// ---- 顶层依赖与 SCC ----

/// 顶层声明之间的“引用”边（函数体 / 绑定右边里出现的 `Var::Top`），与名称解析的
/// 前向引用规则无关：函数可以引用任何函数，值只能引用前面的（解析器已保证）。
fn scc_order(program: &Program) -> Vec<Vec<usize>> {
    let edges: Vec<Vec<usize>> = program
        .decls
        .iter()
        .map(|decl| {
            let mut deps = Vec::new();
            match &decl.kind {
                DeclKind::Func(f) => block_refs(&f.body, &mut deps),
                DeclKind::Binding(b) => block_refs(&b.init, &mut deps),
                DeclKind::Type(_) | DeclKind::Error => {}
            }
            deps.sort_unstable();
            deps.dedup();
            deps
        })
        .collect();
    tarjan_sccs(program.decls.len(), &edges)
}

fn block_refs(block: &Block, out: &mut Vec<usize>) {
    for item in &block.items {
        match item {
            BlockItem::Let(l) => expr_refs(&l.init, out),
            BlockItem::EarlyReturn(e) => expr_refs(&e.init, out),
            BlockItem::Expr(e) => expr_refs(e, out),
        }
    }
}

fn expr_refs(expr: &Expr, out: &mut Vec<usize>) {
    match &expr.kind {
        ExprKind::Var(Var::Top(def)) => out.push(def.0),
        ExprKind::Lit(Lit::Str(parts)) => {
            for part in parts {
                if let StrPart::Interp(inner) = part {
                    expr_refs(inner, out);
                }
            }
        }
        ExprKind::Unary { operand, .. } => expr_refs(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            expr_refs(lhs, out);
            expr_refs(rhs, out);
        }
        ExprKind::Call { callee, args } => {
            expr_refs(callee, out);
            for arg in args {
                expr_refs(arg, out);
            }
        }
        ExprKind::Lambda { body, .. } => block_refs(body, out),
        ExprKind::If { cond, then, else_ } => {
            expr_refs(cond, out);
            block_refs(then, out);
            if let Some(block) = else_ {
                block_refs(block, out);
            }
        }
        ExprKind::Block(block) => block_refs(block, out),
        ExprKind::Member { obj, .. } => expr_refs(obj, out),
        ExprKind::Index { obj, index } => {
            expr_refs(obj, out);
            expr_refs(index, out);
        }
        ExprKind::Slice {
            obj, start, end, ..
        } => {
            expr_refs(obj, out);
            for bound in start.iter().chain(end.iter()) {
                expr_refs(bound, out);
            }
        }
        ExprKind::Case(case) => {
            if let Some(scrutinee) = &case.scrutinee {
                expr_refs(scrutinee, out);
            }
            for branch in &case.branches {
                if let Some(guard) = &branch.guard {
                    expr_refs(guard, out);
                }
                block_refs(&branch.body, out);
            }
        }
        ExprKind::Tuple(elems) | ExprKind::List(elems) => {
            for e in elems {
                expr_refs(e, out);
            }
        }
        ExprKind::Record(fields) => {
            for f in fields {
                expr_refs(&f.value, out);
            }
        }
        ExprKind::Lit(_)
        | ExprKind::Name(_)
        | ExprKind::Var(Var::Local(_))
        | ExprKind::Var(Var::Ctor(_))
        | ExprKind::Var(Var::Builtin(_))
        | ExprKind::Error => {}
    }
}

/// Tarjan（迭代版）：返回各 SCC，**被依赖的 SCC 排在前面**（`main` 依赖 `f` 时 `f` 先查）。
/// 每个 SCC 内按源码顺序。
fn tarjan_sccs(n: usize, edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNSET: usize = usize::MAX;
    let mut index = vec![UNSET; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut next = 0usize;
    let mut out: Vec<Vec<usize>> = Vec::new();
    for start in 0..n {
        if index[start] != UNSET {
            continue;
        }
        let mut call: Vec<(usize, usize)> = vec![(start, 0)];
        while let Some(&(v, i)) = call.last() {
            if i == 0 {
                index[v] = next;
                low[v] = next;
                next += 1;
                stack.push(v);
                on_stack[v] = true;
            }
            if i < edges[v].len() {
                call.last_mut().unwrap().1 = i + 1;
                let w = edges[v][i];
                if index[w] == UNSET {
                    call.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                call.pop();
                if let Some(&(p, _)) = call.last() {
                    low[p] = low[p].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut scc = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        scc.push(w);
                        if w == v {
                            break;
                        }
                    }
                    scc.sort_unstable();
                    out.push(scc);
                }
            }
        }
    }
    out
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::diagnostic::has_errors;
    use crate::lexer::lex;
    use crate::parser::parse;
    use crate::resolve::resolve;

    /// 走完整前端（词法 → 语法 → 名称解析 →类型检查），返回全部诊断。
    fn full_check(src: &str) -> Vec<Diagnostic> {
        let (tokens, mut diags) = lex(src);
        let (mut program, parse_diags) = parse(tokens);
        diags.extend(parse_diags);
        if has_errors(&diags) {
            return diags;
        }
        let resolution = resolve(&mut program);
        diags.extend(resolution.diagnostics.iter().cloned());
        diags.extend(check(&program, &resolution));
        diags
    }

    fn codes(src: &str) -> Vec<&'static str> {
        full_check(src).iter().map(|d| d.code).collect()
    }

    #[test]
    fn accepts_the_mvp_subset() {
        let src = "\
double: (x: Int) -> Int = x * 2
big: Int = 9223372036854775807
factorial: (n: Int) -> Int =
    if n <= 1: 1 else: n * factorial(n - 1)
max: (a: Int, b: Int) -> Int = if a > b: a else: b
classify: (n: Int) -> String =
    if n < 0: \"negative\" else: if n == 0: \"zero\" else: \"positive\"
sign: (n: Int) -> Int =
    r: Int = if n > 0: 1 else: 0 - 1
    r * 100
show: (b: Bool) -> String = if b: \"yes\" else: \"no\"
log: (a: Bool, b: Bool) -> Bool = a && b || a == b
noop: () -> () =
    if True: ()
main: () -> Int = double(21) + factorial(3) * max(big, -1) - -3
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
    }

    #[test]
    fn rejects_type_errors_before_codegen() {
        let cases: Vec<(&str, &str)> = vec![
            (
                "double: (x: Int) -> Int = x * 2\nmain: () -> Int = double(True)\n",
                "E3001",
            ),
            (
                "double: (x: Int) -> Int = x * 2\nmain: () -> Int = double(1, 2)\n",
                "E3003",
            ),
            (
                "double: (x: Int) -> Int = x * 2\nmain: () -> Int = double()\n",
                "E3003",
            ),
            ("f: () -> Int = True\n", "E3001"),
            ("f: () -> Int = if 1: 2 else: 3\n", "E3001"),
            ("f: () -> Int = if True: 2 else: \"a\"\n", "E3005"),
            ("f: () -> Int = 1 + True\n", "E3001"),
            ("f: () -> Int = -\"a\"\n", "E3001"),
            ("f: () -> Int = \"a\" == 1\n", "E3001"),
            ("f: () -> Bool = True < False\n", "E3001"),
            ("f: () -> Bool = 1 < \"a\"\n", "E3001"),
            ("f: () -> Bool = True && 1\n", "E3001"),
            ("f: () -> Int =\n    x: Int = \"s\"\n    x\n", "E3001"),
            ("f: () -> Int =\n    x: Int = 1\n    \"s\"\n", "E3001"),
            ("f: () -> () =\n    if True: 1\n", "E3001"),
            ("f: () -> Int = if True: 1\n", "E3001"),
            ("f: (x: Int) -> Int = x\nmain: () -> Int = 1(2)\n", "E3004"),
            ("f: (x: Int) -> Int = x\nmain: () -> Int = x\n", "E2002"),
        ];
        for (src, code) in cases {
            let diags = full_check(src);
            assert!(!diags.is_empty(), "{src}");
            assert!(diags.iter().all(|d| d.code == code), "{src}: {diags:#?}");
            assert!(
                diags.iter().all(|d| d.span.is_some()),
                "{src}: 每条诊断都要有位置"
            );
        }
    }

    #[test]
    fn error_spans_point_at_the_offending_expression() {
        let d = full_check("double: (x: Int) -> Int = x * 2\nmain: () -> Int = double(True)\n");
        assert_eq!(d[0].span, Some(Span::new(57, 61)));

        let d = full_check("f: () -> Int = 1 + True\n");
        assert_eq!(d[0].span, Some(Span::new(19, 23)));
        assert_eq!(d[0].message, "`+` 的右操作数需要 `Int`，得到 `Bool`");

        let d = full_check("f: () -> Int = if True: 2 else: \"a\"\n");
        assert_eq!(d[0].code, codes::BRANCH_MISMATCH);
        assert_eq!(d[0].labels.len(), 2);
        let d = full_check("f: () -> Int = if True: \"a\" else: \"b\"\n");
        assert_eq!(
            (d[0].code, d[0].span),
            (codes::TYPE_MISMATCH, Some(Span::new(15, 37)))
        );

        let d = full_check("double: (x: Int) -> Int = x * 2\nmain: () -> Int = double(1, 2)\n");
        assert_eq!(d[0].span, Some(Span::new(57, 61)));
    }

    #[test]
    fn extra_arguments_are_still_checked_for_independent_errors() {
        let diags = full_check("f: (x: Int) -> Int = x\nmain: () -> Int = f(1, True + 1)\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::ARITY, codes::TYPE_MISMATCH],
            "{diags:#?}"
        );
    }

    #[test]
    fn unsupported_features_are_explicit_not_misparsed() {
        let cases: Vec<(&str, &str)> = vec![
            ("f: (a: Int) -> Int = a ^ 2\n", "^"),
            ("f: (s: String) -> Int = s.length()\n", "UFCS"),
            ("f: (p: Point) -> Int = 1\n", "未知类型 `Point`"),
            ("f: (g: (Int) ?-> Int) -> Int = 1\n", "E4001"),
            ("f: (g: (Int) !?-> Int) -> Int = 1\n", "E4001"),
            (
                "f: (g: (Int) -> Int) -> Int = if g == g: 1 else: 2\n",
                "函数值的相等比较",
            ),
            ("f: () -> Int = map([1], (x): x)\n", "E2002"),
            ("f: (o: Option) -> Int = 1\n", "类型参数"),
            ("f: (o: Option Int Int) -> Int = 1\n", "类型参数"),
            ("f: (o: Result Int) -> Int = 1\n", "类型参数"),
            ("f: (o: Tree Int) -> Int = 1\n", "未知类型 `Tree`"),
            ("f: (o: Tree) -> Int = 1\n", "未知类型 `Tree`"),
            ("Point: type = Int\nf: () -> Int = 1\n", "E4001"),
        ];
        for (src, needle) in cases {
            let diags = full_check(src);
            assert!(!diags.is_empty(), "{src}");
            if needle.starts_with('E') {
                assert!(diags.iter().any(|d| d.code == needle), "{src}: {diags:#?}");
            } else {
                assert!(
                    diags.iter().any(|d| d.message.contains(needle)),
                    "{src}: {diags:#?}"
                );
            }
        }

        // M4 允许 `()` 表达式语句；丢弃非 Unit 值是类型错误，不是“语法未支持”。
        let diags = full_check("f: () -> Int =\n    x: Int = 1\n    x\n    2\n");
        assert!(diags
            .iter()
            .any(|d| { d.code == codes::TYPE_MISMATCH && d.message.contains("表达式语句") }));
    }

    #[test]
    fn data_types_literals_and_operators() {
        // 接受：tuple / list / record 的类型与字面量、字段访问、空 list 的检查位、
        // ++、Char、插值、数据作为参数 / 返回 / 闭包捕获。
        let src = "\norigin: {x: Int, y: Int} = {x: 0, y: 0}\npair: (Int, String) = (42, \"answer\")\nempty: [Int] = []\nshift: (p: {x: Int, y: Int}) -> {x: Int, y: Int} =\n    {x: p.x + 1, y: p.y}\nnorm2: (p: {x: Int, y: Int}) -> Int = p.x * p.x + p.y * p.y\nbuild: (n: Int, acc: [Int]) -> [Int] =\n    if n == 0: acc else: build(n - 1, acc ++ [n])\noffsets: (base: {x: Int, y: Int}) -> ({x: Int, y: Int}) -> {x: Int, y: Int} =\n    (p): {x: p.x + base.x, y: p.y + base.y}\nmain: () -> String =\n    xs: [Int] = build(3, empty)\n    ys: [Int] = if True: [] else: [1]\n    nested: [[Int]] = [[]]\n    moved: {x: Int, y: Int} = offsets(origin)(shift(origin))\n    p: (Int, String) = pair\n    c: Char = '中'\n    s: String = \"a\" ++ \"b\"\n    ok: Bool = xs == [3, 2, 1] && ys == [] && {y: 2, x: 1} == {x: 1, y: 2} && 'a' < '中' && c != 'a'\n    \"{xs} {moved} {p} {c} {s} {ok} {norm2(origin)} {nested}\"\n";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
    }

    #[test]
    fn data_type_errors_have_precise_diagnostics() {
        // 空 list 推断位：明确 E3007，不猜类型
        let diags =
            full_check("f: () -> Int = g([])\ng: (xs: [Int]) -> Int = 1\nmain: () -> Int = f()\n");
        assert!(diags.is_empty(), "{diags:#?}"); // 实参是检查位
                                                 // 一边的类型已知时，空 list 由另一边确定（== / ++ 同理）
        let diags = full_check("f: () -> Int =\n    xs: [Int] = []\n    if xs == []: 1 else: 2\n");
        assert!(diags.is_empty(), "{diags:#?}");
        let diags = full_check("f: () -> Int = [] == []\n");
        assert!(diags.iter().any(|d| d.code == "E3007"), "{diags:#?}");
        let diags = full_check("f: () -> [Int] = [] ++ []\n");
        assert!(diags.is_empty(), "{diags:#?}");
        let diags = full_check("f: () -> String = \"\" ++ \"\"\n");
        assert!(diags.is_empty(), "{diags:#?}");

        let cases: Vec<(&str, &str)> = vec![
            // list 元素类型必须一致
            ("f: () -> [Int] = [1, \"a\"]\n", "E3001"),
            ("f: () -> [Int] = [1, 2] + [3]\n", "E3001"),
            // ++ 的类型规则
            ("f: () -> Int = 1 ++ 2\n", "E3001"),
            ("f: () -> String = \"a\" ++ [1]\n", "E3001"),
            ("f: () -> [Int] = [1] ++ [\"a\"]\n", "E3001"),
            ("f: () -> [Int] = [] ++ \"a\"\n", "E3001"),
            // tuple  arity 与元素类型
            ("f: () -> (Int, String) = (1, 2)\n", "E3001"),
            ("f: () -> (Int, String) = (1, \"a\", 2)\n", "E3001"),
            ("f: () -> (Int, Int) = (1, 2, 3)\n", "E3001"),
            // record：重复 / 缺失 / 未知字段
            ("f: () -> {x: Int} = {x: 1, x: 2}\n", "E3001"),
            ("f: () -> {x: Int, y: Int} = {x: 1}\n", "E3001"),
            ("f: () -> {x: Int} = {x: 1, y: 2}\n", "E3001"),
            ("f: () -> {x: Int} = {x: \"a\"}\n", "E3001"),
            ("f: (p: {x: Int, y: Int}) -> Int = p.z\n", "E3001"),
            ("f: () -> {x: Int, x: Int} = {x: 1}\n", "E3001"),
            // 记录字段顺序无关，但类型要结构一致
            ("f: () -> {x: Int, y: String} = {y: \"a\", x: 1}\n", ""),
            // Char 不与 String / Int 隐式转换
            ("f: () -> Int = 'a'\n", "E3001"),
            ("f: () -> Bool = 'a' == \"a\"\n", "E3001"),
            ("f: () -> Int = 'a' + 1\n", "E3001"),
            ("f: () -> Bool = 'a' < 1\n", "E3001"),
            ("f: () -> Bool = \"a\" < 'a'\n", "E3001"),
            // 数据不是函数
            ("f: () -> Int = [1](2)\n", "E3004"),
            ("f: (p: {x: Int}) -> Int = p.x(1)\n", "E3004"),
        ];
        for (src, code) in cases {
            let diags = full_check(src);
            if code.is_empty() {
                assert!(diags.is_empty(), "{src}: {diags:#?}");
            } else {
                assert!(
                    diags.iter().any(|d| d.code == code),
                    "{src}: 期望 {code}，得到 {diags:#?}"
                );
            }
        }
    }

    #[test]
    fn binary_containers_check_bidirectionally() {
        let accepted = [
            "f: (x: {xs: [Int]}) -> Bool = x == {xs: []}\n",
            "f: (x: {xs: [Int]}) -> Bool = {xs: []} == x\n",
            "f: (x: {t: ([Int], {ys: [[Int]]}), xs: [Int]}) -> Bool = x == {t: ([], {ys: [[]]}), xs: []}\n",
            "f: (x: {t: ([Int], {ys: [[Int]]}), xs: [Int]}) -> Bool = {t: ([], {ys: [[]]}), xs: []} != x\n",
            "f: (xs: [[Int]]) -> [[Int]] = xs ++ [[]]\n",
            "f: (xs: [[Int]]) -> [[Int]] = [[]] ++ xs\n",
            "f: () -> [[Int]] = [[]] ++ [[]]\n",
            // `++` 链与括号右嵌套都要把结果期望类型传进内层。
            "f: () -> [Int] = [] ++ [] ++ []\n",
            "f: () -> [Int] = [] ++ ([] ++ [])\n",
            "f: () -> [(Int) -> Int] = [(x): x] ++ []\n",
            "f: () -> [(Int) -> Int] = [] ++ [(x): x]\n",
            // if / 块分支里的空 list 同样由另一个操作数提供上下文。
            "f: () -> [Int] = (if True: [] else: []) ++ []\n",
            "f: () -> [Int] = [] ++ (if True: [] else: [])\n",
            "f: (xs: [Int]) -> Bool = xs == if True: [] else: [1]\n",
            "f: (xs: [Int]) -> Bool = (if True: [] else: [1]) == xs\n",
            "f: (xs: [Int]) -> Bool =\n    xs == if True:\n        []\n    else:\n        [1]\n",
            // None 与 Ok / Err 在检查位由另一边确定
            "f: (xs: [Int]) -> Bool = get(xs, 0) == None\n",
            "f: (xs: [Int]) -> Bool = None == get(xs, 0)\n",
            "f: () -> Bool = Int.div(1, 0) == Err DivByZero\n",
            "f: () -> Bool = Err DivByZero == Int.div(1, 0)\n",
            "f: () -> Bool = Int.div(1, 0) != Ok 0\n",
        ];
        for src in accepted {
            let diags = full_check(src);
            assert!(diags.is_empty(), "{src}: {diags:#?}");
        }

        // 两个无上下文的操作数仍不猜元素类型，而且只报一次。
        for src in [
            "f: () -> Bool = [] == []\n",
            "f: () -> Bool = {xs: []} == {xs: []}\n",
            "f: () -> Bool = None == None\n",
        ] {
            let diags = full_check(src);
            assert_eq!(
                diags.iter().map(|d| d.code).collect::<Vec<_>>(),
                vec![codes::NO_INFER],
                "{src}: {diags:#?}"
            );
        }

        // 推断位的嵌套 `++` 仍不猜元素类型；另一侧已经报错后不再重复检查。
        let diags = full_check("f: () -> Bool = ([] ++ []) == ([] ++ [])\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::NO_INFER],
            "{diags:#?}"
        );

        // 操作数内部的错误不会级联成第二个二元操作数诊断。
        for (src, code) in [
            (
                "f: (x: {xs: [Int]}) -> Bool = x == {xs: [True]}\n",
                codes::TYPE_MISMATCH,
            ),
            ("f: () -> [Int] = [1] ++ [\"a\"]\n", codes::TYPE_MISMATCH),
            ("f: () -> Int = 1 ++ 2\n", codes::TYPE_MISMATCH),
            (
                "f: (x: {xs: [(Int) -> Int]}) -> Bool = x == {xs: []}\n",
                codes::UNSUPPORTED,
            ),
            (
                "f: (x: {xs: [(Int) -> Int]}) -> Bool = {xs: []} != x\n",
                codes::UNSUPPORTED,
            ),
            // lambda / if 先按已知函数类型检查，再报函数相等未支持，而不是 E3006。
            (
                "f: (g: (Int) -> Int) -> Bool = ((x): x) == g\n",
                codes::UNSUPPORTED,
            ),
            (
                "f: (g: (Int) -> Int) -> Bool = g == if True: (x): x else: g\n",
                codes::UNSUPPORTED,
            ),
        ] {
            let diags = full_check(src);
            assert_eq!(
                diags.iter().map(|d| d.code).collect::<Vec<_>>(),
                vec![code],
                "{src}: {diags:#?}"
            );
        }
    }

    #[test]
    fn equality_and_interpolation_reject_function_values_recursively() {
        // 容器不能绕过“函数值不可比较”：list / tuple / record 里含函数类型同样 E4001
        let cases: Vec<&str> = vec![
            "f: (g: (Int) -> Int) -> Bool = [g] == [g]\n",
            "f: (g: (Int) -> Int) -> Bool = (g, 1) == (g, 1)\n",
            "f: (g: (Int) -> Int) -> Bool = {h: g} == {h: g}\n",
            "f: (g: (Int) -> Int) -> Bool = [[g]] != [[g]]\n",
            "f: (g: (Int) -> Int) -> Bool = Some g == Some g\n",
            "f: (g: (Int) -> Int) -> Bool = contains([g], g)\n",
            // 插值同样拒绝函数值（显示语义设计未定）
            "f: (g: (Int) -> Int) -> String = \"{g}\"\n",
            "f: (g: (Int) -> Int) -> String =\n    xs: [(Int) -> Int] = [g]\n    \"{xs}\"\n",
        ];
        for src in cases {
            let diags = full_check(src);
            assert!(
                diags.iter().all(|d| d.code == "E4001")
                    && diags.iter().any(|d| d.message.contains("函数")),
                "{src}: {diags:#?}"
            );
        }
        // 方法调用（UFCS / with）与非记录字段访问仍是明确的 E4001
        let diags = full_check("f: (p: {x: Int}) -> Int = p.with(1)\n");
        assert!(
            diags
                .iter()
                .any(|d| d.code == "E4001" && d.message.contains("with")),
            "{diags:#?}"
        );
        let diags = full_check("f: (x: Int) -> Int = x.foo\n");
        assert!(diags.iter().any(|d| d.code == "E4001"), "{diags:#?}");
    }

    #[test]
    fn record_fields_hold_functions_and_are_called_like_values() {
        // 记录的函数字段：字段访问是 UFCS 第 1 级，调用按字段的函数类型检查
        let src = "\nadder: (n: Int) -> {add: (Int) -> Int, base: Int} =\n    {add: (x): x + n, base: n}\nmain: () -> Int =\n    r: {add: (Int) -> Int, base: Int} = adder(40)\n    r.add(r.base) - r.add(1) + 3\n";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 字段个数 / 类型不符
        let diags = full_check("f: (r: {g: (Int) -> Int}) -> Int = r.g(1, 2)\n");
        assert!(diags.iter().any(|d| d.code == "E3003"), "{diags:#?}");
        let diags = full_check("f: (r: {g: (Int) -> Int}) -> Int = r.g(\"a\")\n");
        assert!(diags.iter().any(|d| d.code == "E3001"), "{diags:#?}");
    }

    #[test]
    fn function_types_and_lambdas() {
        // 接受：函数类型出现在参数与绑定注解；lambda 以期望函数类型确定参数类型；
        // 顶层函数作为值；函数值被调用；闭包捕获；返回闭包；嵌套闭包；if 分支里的 lambda。
        let src = "\
apply: (f: (Int) -> Int, x: Int) -> Int = f(x)
double: (x: Int) -> Int = x * 2
square: (Int) -> Int = (x): x * x
make_adder: (n: Int) -> (Int) -> Int =
    (x): x + n
compose: (f: (Int) -> Int, g: (Int) -> Int) -> (Int) -> Int =
    (x): f(g(x))
twice: (f: (Int) -> Int) -> (Int) -> Int =
    (x): f(f(x))
choose: (b: Bool) -> (Int) -> Int =
    if b: (x): x + 1 else: (x): x * 2
main: () -> Int =
    add2: (Int) -> Int = make_adder(2)
    apply((n): n * 2, 21) + apply(double, 1) + square(3) + add2(compose(double, add2)(1)) + twice(square)(2) + choose(True)(1)
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));

        // 拒绝：每种错误都有指定诊断，不猜类型、不静默
        let cases: Vec<(&str, &str)> = vec![
            // 推断位的 lambda 参数是 fresh 变量（M5）：分支类型不同是 E3005，不再是 E3006
            ("f: () -> Int = if True: (x): x else: 1\n", "E3005"),
            // 期望类型不是函数类型
            ("f: () -> Int = (x): x + 1\n", "E3001"),
            ("f: () -> Int =\n    g: Int = (x): x\n    1\n", "E3001"),
            ("f: (x: Int) -> Int = (y): y\n", "E3001"),
            // lambda 参数个数与期望函数类型不符
            ("apply: (f: (Int) -> Int, x: Int) -> Int = f(x)\nmain: () -> Int = apply((a, b): a + b, 1)\n", "E3003"),
            ("f: (Int) -> Int = (): 1\n", "E3003"),
            // lambda 体按期望返回类型检查
            ("f: (Int) -> Int = (x): \"s\"\n", "E3001"),
            ("apply: (f: (Int) -> Int, x: Int) -> Int = f(x)\nmain: () -> Int = apply((n): n + True, 1)\n", "E3001"),
            // 通过函数值调用：参数个数与类型
            ("apply: (f: (Int) -> Int, x: Int) -> Int = f(x, 1)\n", "E3003"),
            ("apply: (f: (Int) -> Int, x: Int) -> Int = f(\"s\")\n", "E3001"),
            // 函数类型的值绑定右边不是函数
            ("f: (Int) -> Int = 1\n", "E3001"),
            // `(x)` 是类型位：x 是签名里的类型变量，函数体里的 x 未绑定（types.eko）
            ("f: (x) -> Int = x\n", "E2002"),
            // 函数值不能比较相等（设计未定义）
            ("f: (g: (Int) -> Int) -> Bool = g == g\n", "E4001"),
            // `?` 箭头继续拒绝
            ("f: (g: (Int) !-> Int) -> Int = 1\n", ""),
            ("f: ((Int) ?-> Int) -> Int = 1\n", "E4001"),
            ("f: (g: () ?~> Int) -> Int = 1\n", "E4001"),
        ];
        for (src, code) in cases {
            let diags = full_check(src);
            if code.is_empty() {
                assert!(diags.is_empty(), "{src}: {diags:#?}");
            } else {
                assert!(
                    diags.iter().any(|d| d.code == code),
                    "{src}: 期望 {code}，得到 {diags:#?}"
                );
            }
        }

        // `f: (x) -> Int = x`：签名里的 x 是类型变量（M5），函数体里的 x 是未定义名字
        let diags = full_check("f: (x) -> Int = x\n");
        assert!(
            diags.iter().any(|d| d.code == "E2002") && diags.iter().all(|d| d.code != "E3002"),
            "{diags:#?}"
        );
    }

    #[test]
    fn function_type_value_binding_vs_function_declaration() {
        // 无名参数 + 箭头 = 函数类型的值绑定；命名参数（或无参）= 函数声明。两者可以互相调用。
        let src = "\
f: (Int) -> Int = (x): x + 1
g: (x: Int) -> Int = f(x)
main: () -> Int = g(1) + f(1)
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 绑定类型的函数值也可以作为 main 的返回（入口仍要求是函数声明，见 driver）
        let src = "main: () -> (Int) -> Int = (x): x\n";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
    }

    #[test]
    fn cascades_are_suppressed_after_an_error() {
        // 参数类型报错后，函数体里对它的运算不再重复报
        let diags = full_check("f: (x: Foo) -> Int = x + 1\n");
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, codes::UNKNOWN_TYPE);
        // 分支类型错误只报一次
        let diags = full_check("f: () -> Int = if True: 1 else: \"a\"\n");
        assert_eq!(diags.len(), 1);
        // 函数与 Int 比较只报类型不同，不再级联“函数相等未支持”。
        let diags = full_check("f: (g: (Int) -> Int) -> Bool = g == 1\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::TYPE_MISMATCH],
            "{diags:#?}"
        );
    }

    // ---- M5：HM 推断与用户泛型 ----

    fn first_diag(src: &str) -> Diagnostic {
        let diags = full_check(src);
        assert!(!diags.is_empty(), "{src}");
        diags.into_iter().next().unwrap()
    }

    #[test]
    fn id_is_polymorphic_and_reused_at_many_types() {
        let src = "\
id: (x: a) -> a = x
compose: (f: (b) -> c, g: (a) -> b) -> (a) -> c = (x): f(g(x))
main: () -> String =
    a := id(1)
    b := id(\"s\")
    c := id(id)(True)
    d := id(id(id))([1])
    \"{a} {b} {c} {d} {id(1) + 1}{id(\"x\") ++ \"y\"}\"
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 同一个 id 在同一表达式里取不同类型；函数类型的值也行
        let src = "id: (x: a) -> a = x\nmain: () -> Int = id((n): n * 2)(20) + id(2)\n";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 签名里的类型变量在定义体内 rigid：不能被单态化成 Int
        let d = first_diag("id: (x: a) -> a = x + 1\nmain: () -> Int = 0\n");
        assert_eq!(d.code, codes::TYPE_MISMATCH);
        assert_eq!(d.span, Some(Span::new(18, 19)));
        assert!(d.message.contains("`a`"), "{d:#?}");
        assert!(d.labels.iter().any(|l| l.span == Span::new(8, 9)), "{d:#?}");
        // 两个不同的类型变量不能互换
        let d = first_diag("f: (x: a, y: b) -> a = y\nmain: () -> Int = 0\n");
        assert!(
            d.message.contains("`a`") && d.message.contains("`b`"),
            "{d:#?}"
        );
        assert_eq!(d.labels.len(), 2, "{d:#?}");
    }

    #[test]
    fn local_let_generalization_and_lambda_inference() {
        let src = "\
main: () -> String =
    id := (x): x
    k := (x): (y): x
    a := id(1)
    b := id(\"s\")
    c := id(id)(True)
    \"{a} {b} {c} {k(1)(\"two\")} {((x): x)([1])}\"
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 外层参数不被内层 let 偷走：g 泛化的是它自己的参数 y，x 保持单态
        let src = "f: (x: Int) -> Bool =\n    g := (y): (y, x)\n    g(1) == (1, x) && g(\"s\") == (\"s\", x)\nmain: () -> Int = 0\n";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 如果 x 被偷进 g 的方案，q 的第二个分量会被当成任意类型：这里必须是 Int
        let diags = full_check(
            "f: (x: Int) -> String =\n    g := (y): (y, x)\n    q := g(\"s\")\n    case q:\n        (_, n) -> n ++ \"\"\nmain: () -> Int = 0\n",
        );
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::TYPE_MISMATCH && d.message.contains("`Int`")),
            "{diags:#?}"
        );
        // 推断位的 lambda 现在有类型（M4 是 E3006）：参数是 fresh 变量，由调用合一
        for src in [
            "f: () -> Int = ((x): x)(1)\n",
            "f: () -> Int = if ((x): x)(1) > 0: 1 else: 2\n",
            "f: () -> Int = ((x): x + 1)(1)\n",
        ] {
            let diags = full_check(src);
            assert!(diags.is_empty(), "{src}: {diags:#?}");
        }
        // 体里的运算在调用之前就要能定型：`x == y` 在 lambda 体里无法确定类型，
        // 即使调用点传的是 Int（没有延迟约束）
        let diags = full_check("f: () -> Bool = ((x, y): x == y)(1, 1)\n");
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::TYPE_MISMATCH && d.message.contains("无法确定")),
            "{diags:#?}"
        );
        // 推断出的参数类型由体里的运算定下：`x + 1` 让 x 是 Int，再传 String 就错
        let diags = full_check("f := (g): g(1) + g(\"s\")\nmain: () -> Int = 0\n");
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::TYPE_MISMATCH && d.message.contains("String")),
            "{diags:#?}"
        );
        let diags = full_check("f: () -> Int = ((x): x + 1)(\"s\")\n");
        assert!(
            diags.iter().any(|d| d.code == codes::TYPE_MISMATCH),
            "{diags:#?}"
        );
    }

    #[test]
    fn omitted_return_types_and_top_level_inference_bindings() {
        let src = "\
n := 21
main: () -> String = \"{double(21)}, {n}, {fact(5)}, {even(10)}, {odd(7)}, {swap(swap((1, 2)))}\"
double: (x: Int) = x * 2
fact: (n: Int) = if n <= 1: 1 else: n * fact(n - 1)
even: (n: Int) = if n == 0: True else: odd(n - 1)
odd: (n: Int) = if n == 0: False else: even(n - 1)
swap: (p: (a, b)) -> (b, a) =
    case p:
        (x, y) -> (y, x)
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 省略返回类型的递归函数：递归调用保持单态，不能推出无限类型
        let diags =
            full_check("f: (n: Int) = if n == 0: [] else: [f(n - 1)]\nmain: () -> Int = 0\n");
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::TYPE_MISMATCH && d.message.contains("无限")),
            "{diags:#?}"
        );
        // 返回类型由体里的约束定下：注释写错会在体里报，不是盲目接受
        let diags = full_check("f: (n: Int) = if n == 0: 0 else: \"s\"\nmain: () -> Int = 0\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::BRANCH_MISMATCH],
            "{diags:#?}"
        );
        // 泛型的相互递归：显式签名各自实例化；检查顺序与源码顺序无关
        let src = "\
main: () -> String = \"{f(1)}, {g(\"s\")}\"
f: (x: a) -> a = if True: x else: g(x)
g: (y: b) -> b = if True: y else: f(y)
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 省略返回类型的相互递归：返回类型是同一个推断变量
        let src = "\
main: () -> Int = ping(3)
ping: (n: Int) = if n == 0: 0 else: pong(n - 1)
pong: (n: Int) = if n == 0: 1 else: ping(n - 1)
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
    }

    #[test]
    fn generic_user_types_share_the_sum_mechanism() {
        let src = "\
Pair: type a b =
    | Pair {first: a, second: b}
Tree: type a =
    | Leaf
    | Node {left: Tree a, value: a, right: Tree a}
swap: (p: Pair a b) -> Pair b a =
    case p:
        Pair {first, second} -> Pair {first: second, second: first}
size: (t: Tree a) -> Int =
    case t:
        Leaf                  -> 0
        Node {left, _, right} -> 1 + size(left) + size(right)
find: (t: Tree Int, want: Int) -> Bool =
    case t:
        Leaf                   -> False
        Node {left, value, right} -> value == want || find(left, want) || find(right, want)
main: () -> String =
    p: Pair Int String = Pair {first: 1, second: \"one\"}
    q := swap(p)
    swapped_back := swap(q)
    t: Tree Int = Node {left: Leaf, value: 1, right: Node {left: Leaf, value: 2, right: Leaf}}
    s: Tree String = Node {left: Leaf, value: \"a\", right: Leaf}
    nested: Tree (Option Int) = Node {left: Leaf, value: None, right: Leaf}
    \"{q}, {swapped_back}, {swapped_back == p}, {size(t)}, {find(t, 2)}, {nested}\"
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 载荷里的类型参数按应用点替换：Tree String 的 value 是 String
        let diags = full_check(
            "Tree: type a =\n    | Leaf\n    | Node {left: Tree a, value: a, right: Tree a}\nf: (t: Tree String) -> Int =\n    case t:\n        Leaf -> 0\n        Node {value, ..} -> value\nmain: () -> Int = 0\n",
        );
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::TYPE_MISMATCH && d.message.contains("String")),
            "{diags:#?}"
        );
        // 同一个构造器在不同应用点：Leaf 既是 Tree Int 又是 Tree String
        let diags = full_check(
            "Tree: type a =\n    | Leaf\n    | Node {left: Tree a, value: a, right: Tree a}\nf: () -> Bool =\n    a: Tree Int = Leaf\n    b: Tree String = Leaf\n    a == b\nmain: () -> Int = 0\n",
        );
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::TYPE_MISMATCH && d.message.contains("Tree")),
            "{diags:#?}"
        );
        // 用户泛型里的函数值同样不可比较（载荷展开时替换类型参数）
        let diags = full_check(
            "Box: type a =\n    | Box ((a) -> Int)\nf: (b: Box Int) -> Bool = b == b\nmain: () -> Int = 0\n",
        );
        assert!(
            diags.iter().all(|d| d.code == codes::UNSUPPORTED)
                && diags.iter().any(|d| d.message.contains("函数")),
            "{diags:#?}"
        );
        // Option / Result 与用户泛型嵌套
        let src = "\
main: () -> String =
    x: Option (Result Int IntErr) = Some (Ok 1)
    y: [Option Int] = [Some 1, None, Some 2]
    z: Option (Option Int) = Some None
    w: Result (Option Int) IntErr = Ok (Some 3)
    \"{x}, {y}, {z}, {w}, {[Some (Some 1), None]}\"
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
    }

    #[test]
    fn type_argument_arity_and_unbound_type_variables() {
        // 类型参数个数
        for (src, needle) in [
            ("Tree: type a =\n    | Leaf\na: Tree = Leaf\nmain: () -> Int = 0\n", "需要 1 个类型参数"),
            ("Tree: type a =\n    | Leaf\na: Tree Int Int = Leaf\nmain: () -> Int = 0\n", "得到 2"),
            ("Shape: type =\n    | Circle Int\na: Shape Int = Circle 1\nmain: () -> Int = 0\n", "不接受类型参数"),
            ("Pair: type a b =\n    | Pair {first: a, second: b}\na: Pair Int = Pair {first: 1, second: 2}\nmain: () -> Int = 0\n", "需要 2 个类型参数"),
        ] {
            let diags = full_check(src);
            assert!(
                diags.iter().any(|d| d.code == codes::UNKNOWN_TYPE && d.message.contains(needle)),
                "{src}: {diags:#?}"
            );
            // 注解已报错后，右边的裸构造器不再级联 E3007
            assert!(
                diags.iter().all(|d| d.code != codes::NO_INFER),
                "{src}: {diags:#?}"
            );
        }
        // 签名里的任何裸小写名字都是类型变量（`f: (x: b) -> Int` 合法）；未绑定只发生在
        // 局部注解与类型声明的载荷里
        let diags = full_check("f: (x: b) -> Int = 1\nmain: () -> Int = f(1)\n");
        assert!(diags.is_empty(), "{diags:#?}");
        let diags = full_check("f: (x: Int) -> Int =\n    y: a = 1\n    y\nmain: () -> Int = 0\n");
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::UNKNOWN_TYPE && d.message.contains("`a`")),
            "{diags:#?}"
        );
        let diags = full_check(
            "Tree: type a =\n    | Leaf\n    | Node {left: Tree a, value: b, right: Tree a}\nmain: () -> Int = 0\n",
        );
        assert!(
            diags.iter().any(|d| d.code == codes::UNKNOWN_TYPE
                && d.message.contains("`b`")
                && d.help.as_deref().is_some_and(|h| h.contains("`a`"))),
            "{diags:#?}"
        );
        // 整个签名是一个作用域：参数与返回类型、嵌套函数类型里的 a 是同一个变量
        let src = "\
apply: (f: (a) -> a, x: a) -> a = f(x)
main: () -> String = \"{apply((n): n * 2, 21)}, {apply((s): s ++ \"!\", \"a\")}\"
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 两个 a：参数类型与 f 的参数类型要一致
        let diags = full_check(
            "apply: (f: (a) -> a, x: a) -> a = f(x)\nmain: () -> Int = apply((n): n * 2, \"s\")\n",
        );
        assert!(
            diags.iter().any(|d| d.code == codes::TYPE_MISMATCH),
            "{diags:#?}"
        );
        // 局部注解可以引用所在签名的类型变量
        let src = "f: (x: a) -> a =\n    copy: a = x\n    copy\nmain: () -> Int = f(1)\n";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 顶层值注解里的类型变量同样量化：`nothing: Option a = None` 是合法的多态值，
        // 每次引用可实例化成不同具体类型；插值仍需具体的数据类型。
        let src = "nothing: Option a = None\nmain: () -> Option Int = nothing\n";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
    }

    #[test]
    fn ambiguous_literals_are_reported_at_the_literal() {
        // 没有任何东西能确定类型：E3007，位置在字面量上，同一等价类只报一次
        let cases = [
            ("empty := []\nmain: () -> Int = 0\n", "空 list"),
            ("x := None\nmain: () -> Int = 0\n", "`None`"),
            ("f: () -> Int = length([])\nmain: () -> Int = 0\n", "空 list"),
            ("f: (b: Bool) = if b: [] else: []\nmain: () -> Int = 0\n", "空 list"),
            ("f: () -> Bool = [] == []\n", "空 list"),
            ("f: () -> Bool = None == None\n", "`None`"),
            ("f: () -> Bool = {xs: []} == {xs: []}\n", "空 list"),
            ("f: (b: Bool) = if b: Ok 1 else: Ok 2\nmain: () -> Int = 0\n", "`Ok …`"),
            ("f: (e: IntErr) = Err e\nmain: () -> Int = 0\n", "`Err …`"),
            (
                "Tree: type a =\n    | Leaf\n    | Node {left: Tree a, value: a, right: Tree a}\nsize: (t: Tree a) -> Int = 0\nf: () -> Int = size(Leaf)\nmain: () -> Int = 0\n",
                "`Leaf`",
            ),
            (
                "id := (x): x\nxs := id([])\nmain: () -> Int = length(xs)\n",
                "空 list",
            ),
            ("f: () -> [Int] =\n    xs := []\n    xs ++ [1]\nmain: () -> Int = 0\n", "空 list"),
        ];
        for (src, needle) in cases {
            let diags = full_check(src);
            let no_infer: Vec<_> = diags.iter().filter(|d| d.code == codes::NO_INFER).collect();
            assert_eq!(no_infer.len(), 1, "{src}: {diags:#?}");
            assert!(no_infer[0].message.contains(needle), "{src}: {diags:#?}");
            assert!(
                no_infer[0].span.is_some() && no_infer[0].help.is_some(),
                "{src}: {diags:#?}"
            );
            assert!(
                diags.iter().all(|d| d.code == codes::NO_INFER),
                "字面量推断不出之后不级联：{src}: {diags:#?}"
            );
        }
        // 位置在字面量上
        let d = first_diag("empty := []\nmain: () -> Int = 0\n");
        assert_eq!(d.span, Some(Span::new(9, 11)), "{d:#?}");
        let d = first_diag("f: () -> Int = length([])\nmain: () -> Int = 0\n");
        assert_eq!(d.span, Some(Span::new(22, 24)), "{d:#?}");
        // 有东西确定类型就不报：签名约束、参数、另一边的操作数、lambda 参数、模式
        for src in [
            "f: (xs: [a]) -> [a] = xs ++ []\nmain: () -> [Int] = f([1])\n",
            "f: (o: Option a) -> Option a = if True: None else: o\nmain: () -> Option Int = f(Some 1)\n",
            "f: () -> Option Int = if True: None else: Some 1\n",
            "f: () -> [Int] = [] ++ []\n",
            "f: () -> Result Int IntErr = if True: Ok 1 else: Err DivByZero\n",
            "f: (xs: [Int]) -> Bool = xs == []\n",
            "f: () -> Option Int =\n    x: Option Int = None\n    x\n",
            "f: () -> Option Int =\n    x <- first([])\n    Some x\n",
            "f := (x): if True: [] else: [x]\nmain: () -> String = \"{f([1])}, {f(\"ab\")}\"\n",
            "main: () -> String =\n    f := (x): case x:\n        None -> []\n        Some v -> [v]\n    \"{f(Some 1)}\"\n",
            "f: () -> [Int] =\n    xs: [Int] = []\n    xs ++ [1]\nmain: () -> Int = 0\n",
            "f: (xs: [Int]) -> [Int] =\n    ys := xs ++ []\n    ys\nmain: () -> Int = 0\n",
            "f: () -> [Int] =\n    x: Int = length([1])\n    xs := [x]\n    xs\nmain: () -> Int = 0\n",
            "nothing: Option a = None\nmain: () -> Option Int = nothing\n",
        ] {
            let diags = full_check(src);
            assert!(diags.is_empty(), "{src}: {diags:#?}");
        }
    }

    #[test]
    fn occurs_check_reports_the_constraint_not_variable_numbers() {
        let d = first_diag("f := (x): x(x)\nmain: () -> Int = 0\n");
        assert_eq!(d.code, codes::TYPE_MISMATCH);
        assert!(d.message.contains("无限"), "{d:#?}");
        assert_eq!(d.span, Some(Span::new(12, 13)), "指到作为实参的 x：{d:#?}");
        assert_eq!(d.labels.len(), 1, "标签指到引入这个变量的调用：{d:#?}");
        assert!(!d.message.contains("TVar"), "{d:#?}");
        let diags = full_check("f := (x): [x, [x]]\nmain: () -> Int = 0\n");
        assert!(
            diags.iter().any(|d| d.message.contains("无限")),
            "{diags:#?}"
        );
        // rigid 变量不能被当成函数调用（不是无限类型，是“不是函数”）
        let diags = full_check("f: (x: a) -> a = x(x)\nmain: () -> Int = 0\n");
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::NOT_CALLABLE && d.message.contains("`a`")),
            "{diags:#?}"
        );
    }

    #[test]
    fn inference_keeps_effects_early_return_and_builtin_rules() {
        // 省略返回类型 + `<-`：返回类型由提前返回的形状定下
        let src = "\
f: (xs: [Int]) =
    x <- first(xs)
    Some (x + 1)
g: (xs: [Int]) -> Option Int =
    x <- first(xs)
    Some x
main: () -> String =
    h := (): 7
    \"{f([2])}, {f([])}, {g([2])}, {h()}\"
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 推断出的 lambda 体里 `/` 会让 lambda 是 ~>，传给 -> 的参数位仍是 E3001，调用它染中止
        let diags = full_check("f: () -> Int =\n    g := (x): x / 2\n    g(4)\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::EFFECT_MISMATCH],
            "{diags:#?}"
        );
        let diags = full_check("apply: (f: (Int) -> Int, x: Int) -> Int = f(x)\nmain: () -> Int = apply((x): x / 2, 4)\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::EFFECT_MISMATCH],
            "{diags:#?}"
        );
        let diags = full_check("apply: (f: (Int) -> Int, x: Int) -> Int = f(x)\nmain: () -> Int = apply((x): x, \"s\")\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::TYPE_MISMATCH],
            "{diags:#?}"
        );
        // 内建：元素类型不被约束的 length([]) 报 E3007；reverse([]) 由上下文定
        let diags = full_check("f: () -> [Int] = reverse([])\n");
        assert!(diags.is_empty(), "{diags:#?}");
        let diags = full_check("f: () -> Option Int = first([])\n");
        assert!(diags.is_empty(), "{diags:#?}");
        let diags = full_check("f: () -> Bool = contains([], 1)\n");
        assert!(diags.is_empty(), "{diags:#?}");
        // 推断变量不能确定时拒绝需要具体类型的运算：索引、字段、比较、++、==
        for (src, needle) in [
            ("f := (x): x[0]\nmain: () -> Int = 0\n", "无法确定索引对象"),
            ("f := (x): x.f\nmain: () -> Int = 0\n", "无法确定"),
            ("f := (x, y): x < y\nmain: () -> Int = 0\n", "无法确定"),
            ("f := (x, y): x ++ y\nmain: () -> Int = 0\n", "无法确定"),
            ("f := (x): x == x\nmain: () -> Int = 0\n", "无法确定"),
            ("f := (x): \"{x}\"\nmain: () -> Int = 0\n", "无法确定插值"),
        ] {
            let diags = full_check(src);
            assert!(
                diags.iter().any(|d| d.message.contains(needle)),
                "{src}: {diags:#?}"
            );
        }
        // 两边都是未知类型的 `==` 在 lambda 体里就拒绝（没有延迟约束），另一侧已知就没事
        let diags = full_check("f := (x, y): x == y\nmain: () -> Bool = f(1, 2)\n");
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::TYPE_MISMATCH && d.message.contains("无法确定")),
            "{diags:#?}"
        );
        let src =
            "f: (xs: [Int]) -> Bool =\n    ys := xs ++ []\n    ys == xs\nmain: () -> Int = 0\n";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
    }

    #[test]
    fn diagnostics_are_reported_in_source_order_despite_scc_order() {
        let diags = full_check("main: () -> Int = f(\"s\")\nf: (x: Int) -> Int = \"t\"\n");
        assert_eq!(diags.len(), 2, "{diags:#?}");
        assert!(
            diags[0].span.unwrap().start < diags[1].span.unwrap().start,
            "{diags:#?}"
        );
    }

    #[test]
    fn recursive_sum_types_terminate_in_exhaustiveness_analysis() {
        // 递归和类型 + 记录模式：usefulness 不能沿 `left` / `right` 无限展开
        let src = "\
Tree: type a =
    | Leaf
    | Node {left: Tree a, value: a, right: Tree a}
size: (t: Tree a) -> Int =
    case t:
        Leaf                  -> 0
        Node {left, _, right} -> 1 + size(left) + size(right)
main: () -> Int =
    t: Tree Int = Leaf
    size(t)
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        let diags = full_check(
            "Tree: type a =\n    | Leaf\n    | Node {left: Tree a, value: a, right: Tree a}\nf: (t: Tree a) -> Int =\n    case t:\n        Leaf -> 0\n        Node {left, _, right} -> 1\n        Node {left, _, right} -> 2\nmain: () -> Int = 0\n",
        );
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::UNREACHABLE],
            "{diags:#?}"
        );
        let diags = full_check(
            "Tree: type a =\n    | Leaf\n    | Node {left: Tree a, value: a, right: Tree a}\nf: (t: Tree a) -> Int =\n    case t:\n        Leaf -> 0\n        Node {left, _, right} -> size(left)\nmain: () -> Int = 0\n",
        );
        assert_eq!(diags[0].code, codes::UNDEFINED_NAME, "{diags:#?}");
        // 模式把推断变量定成形状：`case x: Some v` 让 x 是 Option
        let src = "\
main: () -> String =
    f := (x): case x:
        Some v -> v
        None   -> 0
    g := (x): case x:
        Some v -> v + 1
        None   -> 0
    \"{f(Some 2)}, {f(None)}, {g(Some 2)}\"
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        let diags =
            full_check("main: () -> Int =\n    f := (x): case x:\n        Some v -> v\n    1\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::NON_EXHAUSTIVE],
            "{diags:#?}"
        );
    }
}
