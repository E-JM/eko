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
//! 裸小写类型变量、`Tree<a>: type` 都走同一套机制。`[]` / `None` / `Ok` / `Err` / 裸构造器引入的
//! 变量到声明结束仍没被任何东西约束，报 E3007 并指到那个字面量，不生成无意义的多态值。
//!
//! 所有用户错误在这里都是 `Diagnostic`；类型已报错的子树返回 `Type::Error`，不再级联。
//! M6 加入 newtype、表示边与裸变体边、方差、类型变量边界、错误平铺和 UFCS。
//! 合一始终只有等式；检查位、相等比较、`<-` 与 UFCS 才查询上行。
//!
//! 检查器协调层与双向检查入口：持有跨阶段共享的 `Checker` 上下文、表面类型解析、
//! 顶层声明（类型 / 签名 / SCC 体）协调，以及检查位（`check`）与推断位（`infer`）的分派。
//!
//! 具体职责拆分到子模块：
//! - `infer`：HM 合一诊断、let 泛化、字面量歧义（E3007）与推断位表达式；
//! - `subtype`：用户类型方差推断、newtype 表示擦除与上行子类型检查；
//! - `constraints`：显式类型变量的上 / 下界约束记录、传播与实例化校验；
//! - `effects`：固定箭头与 `?` 效应变量的绑定、累积与函数体效应核对；
//! - `ufcs`：记录字段、方法 / 自由函数 / 内建的三级 UFCS 解析与调用实参检查；
//! - `pattern`：`case` 模式类型检查与穷尽性 / 不可达矩阵分析。

mod constraints;
mod effects;
mod infer;
mod pattern;
mod subtype;
mod ufcs;

use std::collections::{HashMap, HashSet};

use crate::ast::*;
use crate::diagnostic::{codes, Diagnostic};
use crate::resolve::{CtorDecl, LocalKind, NameLookup, Resolution, TypeOwner};
use crate::span::Span;
use crate::types::{
    rewrite, substitute_rigids, BoundKind, Effect, EffectVar, Infer, NewtypeType, RigidVar, Scheme,
    SumId, SumType, TVar, Type, TypeBound, UnifyError, VarOrigin,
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
    Capability,
    Unknown,
    Function,
}

/// 类型参数的方差。`Bivariant` 是尚未出现 / 未使用的 bottom；逆变递归等不稳定的
/// 声明会安全地落成 `Invariant` 并得到诊断。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Variance {
    Bivariant,
    Covariant,
    Contravariant,
    Invariant,
}

impl Variance {
    /// 嵌套位置组合：函数参数翻一次，不变位置吸收一切。
    fn compose(self, nested: Variance) -> Variance {
        use Variance::*;
        match (self, nested) {
            (Bivariant, _) | (_, Bivariant) => Bivariant,
            (Invariant, _) | (_, Invariant) => Invariant,
            (Covariant, v) | (v, Covariant) => v,
            (Contravariant, Contravariant) => Covariant,
        }
    }

    /// 同一参数的多个出现取并；协变与逆变同时出现就是不变。
    fn join(self, other: Variance) -> Variance {
        use Variance::*;
        match (self, other) {
            (Bivariant, v) | (v, Bivariant) => v,
            (Invariant, _) | (_, Invariant) => Invariant,
            (Covariant, Covariant) => Covariant,
            (Contravariant, Contravariant) => Contravariant,
            (Covariant, Contravariant) | (Contravariant, Covariant) => Invariant,
        }
    }
}

impl FnContent {
    fn join(self, other: FnContent) -> FnContent {
        match (self, other) {
            (FnContent::Function, _) | (_, FnContent::Function) => FnContent::Function,
            (FnContent::Unknown, _) | (_, FnContent::Unknown) => FnContent::Unknown,
            (FnContent::Capability, _) | (_, FnContent::Capability) => FnContent::Capability,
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
    /// 当前签名唯一的 `?`；只有参数位出现过 `?` 箭头时才绑定。
    effect: Option<EffectVar>,
    open: bool,
    /// 诊断用：这个作用域属于谁（`函数 `id` 的签名`）。
    what: String,
}

impl TyScope {
    fn new(open: bool, what: String) -> TyScope {
        TyScope {
            vars: Vec::new(),
            effect: None,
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
            effect: self.effect,
            open: false,
            what: self.what.clone(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallTarget {
    Method(DefId),
    Free(DefId),
    Local(LocalId),
    Builtin(Builtin),
}

/// 类型检查选择的 UFCS 调用目标；key 是 callee `x.f` 的 Span。
#[derive(Default, Debug)]
pub struct CallHints {
    pub targets: HashMap<Span, CallTarget>,
}

pub fn check_with_hints(
    program: &Program,
    resolution: &Resolution,
) -> (Vec<Diagnostic>, CallHints) {
    let n = program.decls.len();
    let mut checker = Checker {
        decls: &program.decls,
        resolution,
        infer: Infer::new(),
        local_types: vec![Type::Error; resolution.locals.len()],
        local_schemes: vec![None; resolution.locals.len()],
        sigs: vec![Type::Error; n],
        schemes: vec![None; n],
        decl_rigids: vec![Vec::new(); n],
        decl_scopes: vec![TyScope::new(false, String::new()); n],
        type_param_rigids: vec![Vec::new(); n],
        newtype_reprs: vec![None; n],
        payload_types: vec![None; n],
        variances: program
            .decls
            .iter()
            .map(|decl| match &decl.kind {
                DeclKind::Type(ty) => vec![Variance::Covariant; ty.params.len()],
                _ => Vec::new(),
            })
            .collect(),
        ty_vars: Vec::new(),
        poisoned: HashSet::new(),
        rigid_bounds: HashMap::new(),
        rigid_instances: Vec::new(),
        bound_errors: HashSet::new(),
        literals: Vec::new(),
        reported: HashSet::new(),
        out: vec![Vec::new(); n],
        current: DefId(0),
        diagnostics: Vec::new(),
        effect: Effect::PURE,
        abort_sites: Vec::new(),
        world_sites: Vec::new(),
        current_ret: None,
        data_type_depth: 0,
        hints: CallHints::default(),
    };
    checker.infer.level = 1;
    checker.type_declarations(program);
    checker.signatures(program);
    checker.bodies(program);
    let hints = std::mem::take(&mut checker.hints);
    (checker.out.into_iter().flatten().collect(), hints)
}

#[cfg(test)]
pub fn check(program: &Program, resolution: &Resolution) -> Vec<Diagnostic> {
    check_with_hints(program, resolution).0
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
    /// newtype 声明（按 `DefId`）→ 已解析的表示类型；和类型与其他声明为 `None`。
    newtype_reprs: Vec<Option<Type>>,
    /// 类型声明（按 `DefId`）→ 每个变体的载荷类型（模板，参数是 rigid）。
    payload_types: Vec<Option<Vec<Option<PayloadType>>>>,
    /// 用户类型每个声明参数的方差，按声明顺序。
    variances: Vec<Vec<Variance>>,
    /// 类型变量作用域栈。
    ty_vars: Vec<TyScope>,
    /// 已经在一次失败合一里出现过的显式类型变量：同一声明里再拿它比较不再报（防级联）。
    poisoned: HashSet<u32>,
    /// 函数签名里的 rigid → 定义体收集到的上行约束。
    rigid_bounds: HashMap<u32, Vec<TypeBound>>,
    /// SCC 内 `(被引用的 rigid, fresh 实例)`；声明体全部检查后再传播后到的约束。
    rigid_instances: Vec<(RigidVar, TVar)>,
    /// 已报告的实例化约束错误，避免等价类里多个变量重复报同一原因。
    bound_errors: HashSet<String>,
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
    /// 产生世界效应的位置与描述：声明装不下时作相关标签。
    world_sites: Vec<(Span, String)>,
    /// 当前函数 / lambda 的返回类型；`<-` 据此检查能否原样提前返回。顶层值为 `None`。
    current_ret: Option<Type>,
    /// 正在解析 list / tuple / record / 类型应用内部；这些数据位置不能保存 `?` 函数。
    data_type_depth: usize,
    hints: CallHints,
}

impl Checker<'_> {
    fn error(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.diagnostics
            .push(Diagnostic::error(code, span, message));
    }

    fn internal(&mut self, span: Span, message: impl Into<String>) {
        self.diagnostics
            .push(Diagnostic::internal(codes::INTERNAL, Some(span), message));
    }

    fn warning(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.diagnostics
            .push(Diagnostic::warning(code, span, message));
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

    /// 表面类型 → 内部类型。parser 已经报过的 `Error` 这里不再报。裸小写名字在开放的
    /// 作用域里是类型变量（`(x: a) -> a`、`Tree<a>: type`），否则是 E3002。
    fn resolve_type(&mut self, ann: &crate::ast::Type) -> Type {
        match &ann.kind {
            TypeKind::Name(name) => self.resolve_name_type(ann.span, name),
            TypeKind::Unit => Type::Unit,
            TypeKind::List(elem) => {
                self.in_data_type(|checker| Type::list(checker.resolve_type(elem)))
            }
            TypeKind::Tuple(elems) => self.in_data_type(|checker| {
                Type::Tuple(elems.iter().map(|e| checker.resolve_type(e)).collect())
            }),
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
                    out.push((
                        f.name.name.clone(),
                        self.in_data_type(|checker| checker.resolve_type(&f.ty)),
                    ));
                }
                out.sort_by(|a, b| a.0.cmp(&b.0));
                Type::Record(out)
            }
            TypeKind::Fn { params, ret, arrow } => {
                let effect = match arrow {
                    Some(arrow) => match self.resolve_arrow(*arrow, ann.span) {
                        Ok(effect) => effect,
                        Err(()) => return Type::Error,
                    },
                    None => Effect::PURE,
                };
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
            TypeKind::App { head, args } => {
                self.in_data_type(|checker| checker.resolve_app(ann.span, head, args))
            }
            TypeKind::Qualified { module, name, args } => self.in_data_type(|checker| {
                let owner =
                    checker
                        .resolution
                        .qualified_type(checker.current, &module.name, &name.name);
                match owner {
                    Some(owner) => checker.resolve_owner_type(ann.span, &name.name, owner, args),
                    None => {
                        checker.error(
                            codes::UNKNOWN_TYPE,
                            ann.span,
                            format!("模块 `{}` 没有类型 `{}`", module.name, name.name),
                        );
                        Type::Error
                    }
                }
            }),
            TypeKind::Error => Type::Error,
        }
    }

    fn resolve_name_type(&mut self, span: Span, name: &Ident) -> Type {
        match name.name.as_str() {
            "Int" => Type::Int,
            "Bool" => Type::Bool,
            "String" | "Str" => Type::Str,
            "Char" => Type::Char,
            // 不透明能力（M7b）：Out / In / Fs 来自 main，File 来自 Fs.open。
            "Out" | "In" | "Fs" | "File" => {
                Type::Capability(CapabilityKind::from_name(&name.name).unwrap())
            }
            "Option" | "Result" => {
                self.error(
                    codes::UNKNOWN_TYPE,
                    span,
                    format!(
                        "`{}` 需要类型参数：`Option<Int>` / `Result<Int, IntErr>`",
                        name.name
                    ),
                );
                Type::Error
            }
            other => {
                match self.resolution.type_for(self.current, other) {
                    NameLookup::Found(owner) => {
                        return self.resolve_owner_type(span, other, owner, &[]);
                    }
                    NameLookup::Ambiguous(candidates) => {
                        let candidates = candidates
                            .into_iter()
                            .map(|(module, _)| {
                                (module, self.resolution.module_name(module).to_string())
                            })
                            .collect::<Vec<_>>();
                        let diagnostic =
                            self.resolution
                                .ambiguous_diagnostic(span, other, &candidates);
                        self.diagnostics.push(diagnostic);
                        return Type::Error;
                    }
                    NameLookup::Missing => {}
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
                    format!("未知类型 `{other}`（当前只有 Int、Bool、Str、Char、() 与结构类型）"),
                );
                diag = diag.with_help(format!(
                    "自定义和类型先声明：`{other}: type =\\n    | …`（带类型参数写 `{other}<a>: type = …`）"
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

    fn is_newtype(&self, def: DefId) -> bool {
        matches!(
            &self.decls[def.0].kind,
            DeclKind::Type(TypeDecl {
                representation: Some(_),
                ..
            })
        )
    }

    fn instantiate_newtype_repr(&self, newtype: &NewtypeType) -> Option<Type> {
        self.newtype_reprs[newtype.id.0].as_ref().map(|repr| {
            substitute_rigids(repr, &self.type_param_rigids[newtype.id.0], &newtype.args)
        })
    }

    fn flatten_owner(&self, parent: DefId, variant: &Variant) -> Option<TypeOwner> {
        if variant.payload.is_some() {
            return None;
        }
        self.resolution
            .flattened_type_for(parent, &variant.name.name)
    }

    fn closed_owner_type(&self, owner: TypeOwner) -> Option<Type> {
        if self.type_arity(owner) != 0 {
            return None;
        }
        match owner {
            TypeOwner::Option => Some(self.sum_type(TypeOwner::Option, "Option", Vec::new())),
            TypeOwner::Result => Some(self.sum_type(TypeOwner::Result, "Result", Vec::new())),
            TypeOwner::IntErr => Some(self.sum_type(TypeOwner::IntErr, "IntErr", Vec::new())),
            TypeOwner::FsErr => Some(self.sum_type(TypeOwner::FsErr, "FsErr", Vec::new())),
            TypeOwner::User(def) if self.is_newtype(def) => {
                Some(Type::newtype(def, &self.decls[def.0].name.name, Vec::new()))
            }
            TypeOwner::User(def) => Some(self.sum_type(
                TypeOwner::User(def),
                &self.decls[def.0].name.name,
                Vec::new(),
            )),
        }
    }

    fn type_arity(&self, owner: TypeOwner) -> usize {
        match owner {
            TypeOwner::Option => 1,
            TypeOwner::Result => 2,
            TypeOwner::IntErr | TypeOwner::FsErr => 0,
            TypeOwner::User(def) => self.type_param_rigids[def.0].len(),
        }
    }

    fn type_example(&self, name: &str, owner: TypeOwner) -> String {
        match owner {
            TypeOwner::Option => "Option<Int>".to_string(),
            TypeOwner::Result => "Result<Int, IntErr>".to_string(),
            TypeOwner::IntErr | TypeOwner::FsErr => name.to_string(),
            TypeOwner::User(def) => {
                let params = self.type_param_rigids[def.0]
                    .iter()
                    .map(|r| r.name.to_string())
                    .collect::<Vec<_>>()
                    .join(", ");
                if params.is_empty() {
                    name.to_string()
                } else {
                    format!("{name}<{params}>")
                }
            }
        }
    }

    fn resolve_app(&mut self, span: Span, head: &Ident, args: &[crate::ast::Type]) -> Type {
        let head_name = head.name.as_str();
        let owner = match head_name {
            "Option" => Some(TypeOwner::Option),
            "Result" => Some(TypeOwner::Result),
            other => match self.resolution.type_for(self.current, other) {
                NameLookup::Found(owner) => Some(owner),
                NameLookup::Ambiguous(candidates) => {
                    let candidates = candidates
                        .into_iter()
                        .map(|(module, _)| {
                            (module, self.resolution.module_name(module).to_string())
                        })
                        .collect::<Vec<_>>();
                    let diagnostic = self
                        .resolution
                        .ambiguous_diagnostic(span, other, &candidates);
                    self.diagnostics.push(diagnostic);
                    return Type::Error;
                }
                NameLookup::Missing => None,
            },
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
                    "类型变量不接受类型参数；泛型类型 `Tree<a>` 要先声明 `Tree<a>: type = …`",
                );
            }
            self.diagnostics.push(diag);
            return Type::Error;
        };
        self.resolve_owner_type(span, head_name, owner, args)
    }

    fn resolve_owner_type(
        &mut self,
        span: Span,
        name: &str,
        owner: TypeOwner,
        args: &[crate::ast::Type],
    ) -> Type {
        let arity = self.type_arity(owner);
        if args.is_empty() {
            if arity > 0 {
                let example = self.type_example(name, owner);
                self.error(
                    codes::UNKNOWN_TYPE,
                    span,
                    format!("`{name}` 需要 {arity} 个类型参数（如 `{example}`）"),
                );
                return Type::Error;
            }
            return match owner {
                TypeOwner::User(def) if self.is_newtype(def) => {
                    Type::newtype(def, name, Vec::new())
                }
                _ => self.sum_type(owner, name, Vec::new()),
            };
        }
        if arity == 0 {
            self.error(
                codes::UNKNOWN_TYPE,
                span,
                format!("类型 `{name}` 不接受类型参数（它没有声明类型参数）"),
            );
            return Type::Error;
        }
        if args.len() != arity {
            let example = self.type_example(name, owner);
            self.error(
                codes::UNKNOWN_TYPE,
                span,
                format!(
                    "`{name}` 需要 {arity} 个类型参数，得到 {}（如 `{example}`）",
                    args.len()
                ),
            );
            return Type::Error;
        }
        let args: Vec<Type> = args.iter().map(|a| self.resolve_type(a)).collect();
        match owner {
            TypeOwner::User(def) if self.is_newtype(def) => Type::newtype(def, name, args),
            _ => self.sum_type(owner, name, args),
        }
    }

    /// 和类型应用。参数里有 `Error` 时整体仍是该和类型（不级联），参数照常保存。
    fn sum_type(&self, owner: TypeOwner, name: &str, args: Vec<Type>) -> Type {
        Type::sum(
            match owner {
                TypeOwner::Option => SumId::Option,
                TypeOwner::Result => SumId::Result,
                TypeOwner::IntErr => SumId::IntErr,
                TypeOwner::FsErr => SumId::FsErr,
                TypeOwner::User(def) => SumId::User(def),
            },
            name,
            args,
        )
    }

    fn ctor(&self, id: CtorId) -> &CtorDecl {
        &self.resolution.ctors[id.0 as usize]
    }

    /// 构造器（不带实参）的结果类型：没有期望类型时每个类型参数一个 fresh 变量。
    /// 表达式位的 fresh 变量是 E3007 候选（`Leaf` 不知道 `Tree<a>` 的 `a`）；模式位不是
    ///（`case x: None -> …` 把 `x` 定成任意 `Option<a>` 是正常推断）。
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
            TypeOwner::FsErr => self.sum_type(owner, "FsErr", Vec::new()),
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
                if self.is_newtype(def) {
                    Type::newtype(def, &owner_name, args)
                } else {
                    self.sum_type(owner, &owner_name, args)
                }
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
            builtin_ctor::NOT_FOUND | builtin_ctor::PERMISSION => vec![Type::Str],
            builtin_ctor::IO => vec![Type::Str, Type::Str],
            builtin_ctor::BAD_UTF8 => vec![Type::Str, Type::Int],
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
        match id {
            builtin_ctor::NOT_FOUND | builtin_ctor::PERMISSION => {
                return Some(vec![("path".to_string(), Type::Str)]);
            }
            builtin_ctor::IO => {
                return Some(vec![
                    ("path".to_string(), Type::Str),
                    ("msg".to_string(), Type::Str),
                ]);
            }
            builtin_ctor::BAD_UTF8 => {
                return Some(vec![
                    ("path".to_string(), Type::Str),
                    ("at".to_string(), Type::Int),
                ]);
            }
            _ => {}
        }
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
        if !matches!(decl.owner, TypeOwner::User(_)) {
            return decl
                .fields
                .as_ref()
                .map(|fields| fields.iter().map(|field| field.name.name.clone()).collect());
        }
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

    /// 构造器属于哪个和类型：被匹配值 / 期望类型是否就是它。
    fn ctor_matches_sum(&self, id: CtorId, sum: &SumType) -> bool {
        let owner = self.ctor(id).owner;
        let direct = match owner {
            TypeOwner::Option => sum.id == SumId::Option,
            TypeOwner::Result => sum.id == SumId::Result,
            TypeOwner::IntErr => sum.id == SumId::IntErr,
            TypeOwner::FsErr => sum.id == SumId::FsErr,
            TypeOwner::User(def) => sum.id == SumId::User(def),
        };
        if direct {
            return true;
        }
        self.closed_owner_type(owner)
            .is_some_and(|child| self.is_subtype(&child, &Type::Sum(sum.clone())))
    }

    /// 这个和类型的全部构造器（按声明顺序）；用于穷尽性分析。
    fn sum_ctors(&self, sum: &SumType) -> Vec<CtorId> {
        (0..self.resolution.ctors.len() as u32)
            .map(CtorId)
            .filter(|&c| self.ctor_matches_sum(c, sum))
            .collect()
    }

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
                effect: None,
                open: false,
                what: format!("类型 `{}`", decl.name.name),
            };
            self.push_scope(scope);
            if let Some(representation) = &ty.representation {
                self.newtype_reprs[i] = Some(self.resolve_type(representation));
                self.pop_scope();
                self.end();
                continue;
            }
            let mut payloads = Vec::with_capacity(ty.variants.len());
            for variant in &ty.variants {
                if let Some(child) = self.flatten_owner(def, variant) {
                    if !ty.params.is_empty() || self.type_arity(child) != 0 {
                        self.unsupported(
                            variant.span,
                            "带泛型参数的裸变体平铺（先写非泛型错误类型）",
                        );
                    } else if matches!(child, TypeOwner::User(child_def) if self.is_newtype(child_def))
                    {
                        self.error(
                            codes::TYPE_MISMATCH,
                            variant.span,
                            "裸变体平铺的右边必须是和类型，不能是 newtype",
                        );
                    }
                    payloads.push(None);
                    continue;
                }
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
        self.infer_variances();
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
                    if f.owner.is_some() && f.params.is_empty() {
                        self.error(codes::ARITY, decl.span, "方法至少要有接收者这个第一个参数");
                    }
                    let mut scope = TyScope::new(true, what);
                    if f.params.iter().any(|p| Self::ast_has_question(&p.ty)) {
                        scope.effect = Some(self.infer.fresh_effect(decl.span, true));
                    }
                    self.push_scope(scope);
                    for param in &f.static_params {
                        self.declare_type_var(&param.name, param.span);
                    }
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
                    let effect = self.resolve_arrow(f.arrow, decl.span).ok();
                    for bound in &f.bounds {
                        let Some(rigid) = self.lookup_type_var(&bound.var.name) else {
                            self.error(
                                codes::UNKNOWN_TYPE,
                                bound.var.span,
                                format!(
                                    "where 约束的类型变量 `{}` 未在 `<...>` 或签名中声明",
                                    bound.var.name
                                ),
                            );
                            continue;
                        };
                        let upper = self.resolve_type(&bound.upper);
                        self.record_rigid_bound(&rigid, BoundKind::Upper, &upper, bound.span);
                    }
                    let scope = self.pop_scope();
                    self.decl_scopes[i] = scope;
                    match effect {
                        Some(effect) => Type::fn_(params, ret, effect),
                        None => Type::Error,
                    }
                }
                DeclKind::Binding(b) => match &b.ty {
                    Some(t) => {
                        let mut scope = TyScope::new(true, what);
                        let binds_effect = matches!(&t.kind, TypeKind::Fn { params, .. }
                            if params.iter().any(|p| Self::ast_has_question(&p.ty)));
                        if binds_effect {
                            scope.effect = Some(self.infer.fresh_effect(decl.span, true));
                        }
                        self.push_scope(scope);
                        for param in &b.static_params {
                            self.declare_type_var(&param.name, param.span);
                        }
                        let ty = self.resolve_type(t);
                        for bound in &b.bounds {
                            let Some(rigid) = self.lookup_type_var(&bound.var.name) else {
                                self.error(
                                    codes::UNKNOWN_TYPE,
                                    bound.var.span,
                                    format!(
                                        "where 约束的类型变量 `{}` 未在 `<...>` 或注解中声明",
                                        bound.var.name
                                    ),
                                );
                                continue;
                            };
                            let upper = self.resolve_type(&bound.upper);
                            self.record_rigid_bound(&rigid, BoundKind::Upper, &upper, bound.span);
                        }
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
                DeclKind::Alias(_) => {
                    self.unsupported(decl.span, "`alias` 透明类型同义（M9 实现）");
                    Type::Error
                }
                DeclKind::Opaque(_) => {
                    self.unsupported(decl.span, "`opaque type` 表示隐藏（M9 实现）");
                    Type::Error
                }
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
                    DeclKind::Type(_)
                    | DeclKind::Alias(_)
                    | DeclKind::Opaque(_)
                    | DeclKind::Error => {}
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
            // 过宽只发 E3012 警告：显式签名是公开契约，调用方始终按声明的箭头检查，
            // 是否收窄由作者改声明决定。
            self.check_body(
                &f.body,
                Some(ret),
                Some(ret.clone()),
                Some(effect),
                Effect::PURE,
                f.arrow,
                decl.span,
                true,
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
            Effect::PURE,
            ArrowKind::PURE,
            decl.span,
            false,
        );
        self.ambiguous_literals();
        self.pop_scope();
        self.end();
    }

    /// SCC 完成：把签名里的显式类型变量换成推断变量并泛化（`id<a>: (x: a) -> a` 成为
    /// `∀a. a -> a`）。推断出来的自由变量（省略的返回类型）一并量化。
    fn finalize(&mut self, def: DefId) {
        if !matches!(
            self.decls[def.0].kind,
            DeclKind::Func(_) | DeclKind::Binding(_)
        ) {
            return;
        }
        self.propagate_rigid_instances();
        self.validate_instantiated_bounds();
        self.validate_rigid_bounds(def);
        let ty = self.infer.resolve(&self.sigs[def.0]);
        let rigids = self.decl_rigids[def.0].clone();
        let (ty, rigid_map) = self.infer.derigidify_with_map(&ty, &rigids, 1);
        // 体已检查并 end 过（缓冲为空）：这里追加，不清 literals / reported，去重靠它们。
        self.current = def;
        let mut scheme = self.generalize(&ty, 0);
        for rigid in &rigids {
            let Some(&var) = rigid_map.get(&rigid.id) else {
                continue;
            };
            if !scheme.vars.contains(&var) {
                continue;
            }
            for bound in self
                .rigid_bounds
                .get(&rigid.id)
                .cloned()
                .unwrap_or_default()
            {
                let bound_ty = rewrite(&bound.ty, &mut |leaf| match leaf {
                    Type::Rigid(r) => rigid_map.get(&r.id).copied().map(Type::Var),
                    _ => None,
                });
                scheme.bounds.push((
                    var,
                    TypeBound {
                        kind: bound.kind,
                        ty: bound_ty,
                        span: bound.span,
                    },
                ));
            }
        }
        self.validate_scheme_bound_cycles(&scheme);
        self.validate_instantiated_bounds();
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
        let (ty, map) = self
            .infer
            .instantiate_rigids_with_map(&ty, &rigids, span, origin);
        let ty = self.infer.instantiate_all_effects(&ty, span);
        // SCC 内尚未形成 scheme：约束也随 rigid 实例化，不能只复制类型形状。
        for rigid in &rigids {
            let Some(&fresh) = map.get(&rigid.id) else {
                continue;
            };
            self.rigid_instances.push((rigid.clone(), fresh));
            for bound in self
                .rigid_bounds
                .get(&rigid.id)
                .cloned()
                .unwrap_or_default()
            {
                let bound_ty = rewrite(&bound.ty, &mut |leaf| match leaf {
                    Type::Rigid(r) => map.get(&r.id).copied().map(Type::Var),
                    _ => None,
                });
                self.infer.vars[fresh.0 as usize].bounds.push(TypeBound {
                    kind: bound.kind,
                    ty: bound_ty,
                    span: bound.span,
                });
            }
        }
        ty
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

    /// 检查一个块。`expected` 为 `None` 时推导最后一个表达式的类型（推断位），
    /// 为 `Some` 时按它检查（检查位）。返回块的类型。
    fn block(&mut self, block: &Block, expected: Option<&Type>) -> Type {
        let last = block.items.len().checked_sub(1);
        for (i, item) in block.items.iter().enumerate() {
            let is_last = Some(i) == last;
            match item {
                BlockItem::Let(l) => self.check_let(l),
                BlockItem::Assign(a) => self.check_assignment(a),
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
                if l.mutable {
                    // var 的类型钉在声明点且不做 let 泛化；否则同一 cell 可先存
                    // `(Int) -> Int` 再存 `(Str) -> Str`，破坏类型安全。
                    self.local_types[local.0] = self.infer.resolve(&t);
                    self.local_schemes[local.0] = None;
                } else {
                    let level = self.infer.level;
                    let scheme = self.generalize(&t, level);
                    self.local_schemes[local.0] = Some(scheme);
                }
            }
        }
    }

    /// 局部 `var` 的重新绑定。赋值不是表达式，只产生 `()`；普通赋值要求与声明
    /// 类型完全相等，不能借检查位上行把表示值装回牌子 cell。`x += rhs` 等价于
    /// `x = x + rhs`，当前只适用于 `Int`。
    fn check_assignment(&mut self, a: &Assign) {
        let value = self.infer(&a.value);
        let Some(local) = a.local else {
            return;
        };
        if !matches!(&self.resolution.locals[local.0].kind, LocalKind::Var) {
            let name = &self.resolution.locals[local.0].name;
            self.diagnostics.push(
                Diagnostic::error(
                    codes::TYPE_MISMATCH,
                    a.name.span,
                    format!("不可变绑定 `{name}` 不能重新赋值；请改成局部 `var {name} := …`"),
                )
                .with_label(
                    self.resolution.locals[local.0].span,
                    "这里声明的是不可变绑定",
                ),
            );
            return;
        }
        let target = self.local_types[local.0].clone();
        let target = self.infer.resolve(&target);
        let value = self.infer.resolve(&value);
        let (actual, expected, what) = match a.op {
            AssignOp::Set => (value, target, "`var` 重新赋值必须保持声明类型"),
            AssignOp::Add => {
                if let Err(err) = self.infer.unify(&target, &Type::Int) {
                    self.report_unify(err, &target, &Type::Int, a.name.span, "`+=` 的目标");
                    // 目标已经错了，不再把同一个非 Int 右值重复报成第二个错误。
                    return;
                }
                (value, Type::Int, "`+=` 的右边")
            }
        };
        if let Err(err) = self.infer.unify(&actual, &expected) {
            self.report_unify(err, &actual, &expected, a.value.span, what);
        }
    }

    /// `x <- expr` / `_ <- expr`：右边是 `Option<T>` 或 `Result<T, E>`，绑定 `x: T`；
    /// `None` / `Err` 原样作为当前函数的返回值，所以函数必须返回同形状的类型
    ///（`Result` 的错误类型自 M6 起可按上行图平铺）。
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
                        "`<-` 的右边需要 `Option<T>` 或 `Result<T, E>`，得到 `{}`",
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
                    // None / Err 只决定外层返回的“形状”（以及 Result 的错误类型），
                    // 不决定正常路径最终返回的成功载荷。成功类型留给后续表达式确定。
                    let success = Type::Var(
                        self.infer
                            .fresh_here(e.span, VarOrigin::Ret("<- 提前返回所在函数".to_string())),
                    );
                    let early = if shape == "Option" {
                        Type::sum(SumId::Option, "Option", vec![success])
                    } else {
                        Type::sum(
                            SumId::Result,
                            "Result",
                            vec![success, err_ty.clone().unwrap_or(Type::Error)],
                        )
                    };
                    self.quiet_unify(&ret, &early);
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
                // None / Err 提前返回不要求右边与外层有相同的成功载荷：例如
                // `f <- fs.open(…)` 可以位于返回 `Result<Str, FsErr>` 的函数里。
                if shape == "Result" {
                    let declared_err = s.args.get(1).cloned().unwrap_or(Type::Error);
                    let err_ty = err_ty.clone().unwrap_or(Type::Error);
                    self.pin_expected_vars(&err_ty, &declared_err);
                    let declared_err = self.infer.resolve(&declared_err);
                    let err_ty = self.infer.resolve(&err_ty);
                    let concrete = !matches!(declared_err, Type::Var(_) | Type::Rigid(_))
                        && !matches!(err_ty, Type::Var(_) | Type::Rigid(_));
                    if concrete
                        && declared_err != Type::Error
                        && err_ty != Type::Error
                        && !self.is_subtype(&err_ty, &declared_err)
                    {
                        let (err, declared) = self.show2(&err_ty, &declared_err);
                        self.diagnostics.push(
                            Diagnostic::error(
                                codes::TYPE_MISMATCH,
                                e.span,
                                format!(
                                    "`<-` 的右边错误类型是 `{err}`，不能上行到函数声明的 `{declared}`"
                                ),
                            )
                            .with_help("裸变体 `| F` 才能平铺上行；普通构造器要用 `map_err` 显式包装"),
                        );
                    } else {
                        // 具体类型查上行；rigid / 变量则记录或传播约束。
                        self.expect_type(&err_ty, &declared_err, e.span, "`<-` 的错误类型");
                    }
                }
            }
        }
    }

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
                    self.check_concat(expr.span, lhs, rhs, &expected);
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
                    let actual = self.builtin_call(
                        builtin,
                        callee.span,
                        builtin_args,
                        expr.span,
                        Some(&expected),
                        None,
                    );
                    self.expect_type(&actual, &expected, expr.span, "这个表达式");
                }
                ExprKind::Call { callee, args } => {
                    let actual = self.call(expr.span, callee, args, Some(&expected));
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
        // 读 cell 的闭包只有调用碰世界；写 cell 的闭包连创建也分配状态。创建写闭包的
        // 世界效应属于外层，读 / 写 cell 的调用效应属于 lambda 自己。
        let capture = self
            .resolution
            .lambda_var_captures
            .get(&span)
            .copied()
            .unwrap_or_default();
        if capture.write {
            self.worldly(span, "创建了写外层 `var` cell 的闭包（分配共享状态）");
        }
        let initial = if capture.read || capture.write {
            ArrowKind::WORLD.effect()
        } else {
            Effect::PURE
        };
        let flexible = effect
            .variable
            .is_some_and(|v| self.infer.effect_is_flexible(v));
        let arrow = self
            .infer
            .resolve_effect(effect)
            .arrow()
            .unwrap_or(ArrowKind::PURE);
        let (_, used) = self.check_body(
            body,
            Some(ret),
            Some(ret.clone()),
            if flexible { None } else { Some(effect) },
            initial,
            arrow,
            span,
            false,
        );
        if flexible && !self.effect_subtype(used, effect) {
            self.error(
                codes::EFFECT_MISMATCH,
                span,
                format!(
                    "lambda 的效应 `{}` 无法装入期望的 `{arrow}`",
                    used.arrow().unwrap_or(arrow)
                ),
            );
        }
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
        } else if !matches!(expected, Type::Error | Type::Abort | Type::Var(_))
            && self.is_subtype(&then_ty, expected)
            && self.is_subtype(&else_ty, expected)
        {
            // 两个分支分别上行到检查位的期望类型；推断位的分支仍要求等式。
            expected.clone()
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

    /// 构造器引用（不带实参）：空构造器就是它的和类型值；`None` 的 `Option<T>` 由上下文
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
    /// 每个 fresh：`Some v` 推断位可得 `Option<T>`；`Ok v` / `Err e` 的另一半是 E3007 候选。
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
        if decl.transparent {
            let TypeOwner::User(def) = decl.owner else {
                self.internal(span, "内建构造器不能标记为透明 newtype");
                return Type::Error;
            };
            let result = match expected.map(|t| self.infer.resolve(t)) {
                Some(Type::Newtype(newtype)) if newtype.id == def => Type::Newtype(newtype),
                _ => self.ctor_result(ctor, span, false),
            };
            let args = match &result {
                Type::Newtype(newtype) => newtype.args.clone(),
                _ => Vec::new(),
            };
            let arg_ty = self.newtype_reprs[def.0]
                .clone()
                .map(|repr| substitute_rigids(&repr, &self.type_param_rigids[def.0], &args))
                .unwrap_or(Type::Error);
            // 构造器实参是检查位：表示类型仍要匹配，但不能反过来把裸值当成 newtype。
            self.check(arg, &arg_ty);
            return result;
        }
        match ctor {
            builtin_ctor::SOME => {
                if let Some(Type::Sum(sum)) = expected.map(|t| self.infer.resolve(t)) {
                    if sum.id == SumId::Option && sum.args.len() == 1 {
                        self.check(arg, &sum.args[0]);
                        return Type::Sum(sum);
                    }
                }
                let t = self.infer(arg);
                let t = self.infer.resolve(&t);
                Type::sum(SumId::Option, "Option", vec![t])
            }
            builtin_ctor::OK | builtin_ctor::ERR => {
                if let Some(Type::Sum(sum)) = expected.map(|t| self.infer.resolve(t)) {
                    if sum.id == SumId::Result && sum.args.len() == 2 {
                        let index = usize::from(ctor == builtin_ctor::ERR);
                        self.check(arg, &sum.args[index]);
                        return Type::Sum(sum);
                    }
                }
                let t = self.infer(arg);
                let t = self.infer.resolve(&t);
                if ctor == builtin_ctor::OK {
                    let e = self.literal_var(span, VarOrigin::Ok(t.clone()));
                    Type::sum(SumId::Result, "Result", vec![t, Type::Var(e)])
                } else {
                    let ok = self.literal_var(span, VarOrigin::Err(t.clone()));
                    Type::sum(SumId::Result, "Result", vec![Type::Var(ok), t])
                }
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

    /// 检查位的 `++`：期望类型先定操作数，所以 `[Meters] ++ [Int]` 可以按 `[Int]`
    /// 检查；推断位仍走 `concat` 的 HM 等式，不偷偷选公共上行类型。
    fn check_concat(&mut self, span: Span, lhs: &Expr, rhs: &Expr, expected: &Type) -> Type {
        match self.infer.resolve(expected) {
            Type::Str => {
                self.check(lhs, &Type::Str);
                self.check(rhs, &Type::Str);
                Type::Str
            }
            Type::List(_) => {
                self.check(lhs, expected);
                self.check(rhs, expected);
                self.infer.resolve(expected)
            }
            _ => {
                let actual = self.concat(span, lhs, rhs);
                self.expect_type(&actual, expected, span, "这个表达式");
                actual
            }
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
        if let Some(Type::Capability(capability)) = scrutinee {
            self.unsupported(
                span,
                format!("不透明能力 `{}` 的模式匹配", capability.name()),
            );
            return Type::Error;
        }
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
}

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
                DeclKind::Type(_) | DeclKind::Alias(_) | DeclKind::Opaque(_) | DeclKind::Error => {}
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
            BlockItem::Assign(a) => expr_refs(&a.value, out),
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
        ExprKind::With { obj, fields } => {
            expr_refs(obj, out);
            for field in fields {
                expr_refs(&field.value, out);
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
classify: (n: Int) -> Str =
    if n < 0: \"negative\" else: if n == 0: \"zero\" else: \"positive\"
sign: (n: Int) -> Int =
    r: Int = if n > 0: 1 else: 0 - 1
    r * 100
show: (b: Bool) -> Str = if b: \"yes\" else: \"no\"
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
            ("f: (s: Str) -> Int = s.no_such()\n", "没有方法"),
            ("f: (p: Point) -> Int = 1\n", "未知类型 `Point`"),
            (
                "f: (g: (Int) -> Int) -> Int = if g == g: 1 else: 2\n",
                "函数值的相等比较",
            ),
            ("f: () -> Int = frobnicate([1], (x): x)\n", "E2002"),
            ("f: (o: Option) -> Int = 1\n", "类型参数"),
            ("f: (o: Option<Int, Int>) -> Int = 1\n", "类型参数"),
            ("f: (o: Result<Int>) -> Int = 1\n", "类型参数"),
            ("f: (o: Tree<Int>) -> Int = 1\n", "未知类型 `Tree`"),
            ("f: (o: Tree) -> Int = 1\n", "未知类型 `Tree`"),
            ("Point<a>: type = extern\nf: () -> Int = 1\n", "E4001"),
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
        let src = "\norigin: {x: Int, y: Int} = {x: 0, y: 0}\npair: (Int, Str) = (42, \"answer\")\nempty: [Int] = []\nshift: (p: {x: Int, y: Int}) -> {x: Int, y: Int} =\n    {x: p.x + 1, y: p.y}\nnorm2: (p: {x: Int, y: Int}) -> Int = p.x * p.x + p.y * p.y\nbuild: (n: Int, acc: [Int]) -> [Int] =\n    if n == 0: acc else: build(n - 1, acc ++ [n])\noffsets: (base: {x: Int, y: Int}) -> ({x: Int, y: Int}) -> {x: Int, y: Int} =\n    (p): {x: p.x + base.x, y: p.y + base.y}\nmain: () -> Str =\n    xs: [Int] = build(3, empty)\n    ys: [Int] = if True: [] else: [1]\n    nested: [[Int]] = [[]]\n    moved: {x: Int, y: Int} = offsets(origin)(shift(origin))\n    p: (Int, Str) = pair\n    c: Char = '中'\n    s: Str = \"a\" ++ \"b\"\n    ok: Bool = xs == [3, 2, 1] && ys == [] && {y: 2, x: 1} == {x: 1, y: 2} && 'a' < '中' && c != 'a'\n    \"{xs} {moved} {p} {c} {s} {ok} {norm2(origin)} {nested}\"\n";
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
        let diags = full_check("f: () -> Str = \"\" ++ \"\"\n");
        assert!(diags.is_empty(), "{diags:#?}");

        let cases: Vec<(&str, &str)> = vec![
            // list 元素类型必须一致
            ("f: () -> [Int] = [1, \"a\"]\n", "E3001"),
            ("f: () -> [Int] = [1, 2] + [3]\n", "E3001"),
            // ++ 的类型规则
            ("f: () -> Int = 1 ++ 2\n", "E3001"),
            ("f: () -> Str = \"a\" ++ [1]\n", "E3001"),
            ("f: () -> [Int] = [1] ++ [\"a\"]\n", "E3001"),
            ("f: () -> [Int] = [] ++ \"a\"\n", "E3001"),
            // tuple  arity 与元素类型
            ("f: () -> (Int, Str) = (1, 2)\n", "E3001"),
            ("f: () -> (Int, Str) = (1, \"a\", 2)\n", "E3001"),
            ("f: () -> (Int, Int) = (1, 2, 3)\n", "E3001"),
            // record：重复 / 缺失 / 未知字段
            ("f: () -> {x: Int} = {x: 1, x: 2}\n", "E3001"),
            ("f: () -> {x: Int, y: Int} = {x: 1}\n", "E3001"),
            ("f: () -> {x: Int} = {x: 1, y: 2}\n", "E3001"),
            ("f: () -> {x: Int} = {x: \"a\"}\n", "E3001"),
            ("f: (p: {x: Int, y: Int}) -> Int = p.z\n", "E3001"),
            ("f: () -> {x: Int, x: Int} = {x: 1}\n", "E3001"),
            // 记录字段顺序无关，但类型要结构一致
            ("f: () -> {x: Int, y: Str} = {y: \"a\", x: 1}\n", ""),
            // Char 不与 Str / Int 隐式转换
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
            // 裸变体也不能把含函数的子类型载荷藏进父类型。
            "FnErr: type =\n    | Call ((Int) -> Int)\nAppErr: type =\n    | FnErr\nf: (e: AppErr) -> Bool = e == e\n",
            // 插值同样拒绝函数值（显示语义设计未定）
            "f: (g: (Int) -> Int) -> Str = \"{g}\"\n",
            "f: (g: (Int) -> Int) -> Str =\n    xs: [(Int) -> Int] = [g]\n    \"{xs}\"\n",
        ];
        for src in cases {
            let diags = full_check(src);
            assert!(
                diags.iter().all(|d| d.code == "E4001")
                    && diags.iter().any(|d| d.message.contains("函数")),
                "{src}: {diags:#?}"
            );
        }
        // with 的未知字段是静态类型错误；非记录上的纯字段读取仍不是 UFCS 调用。
        let diags = full_check("f: (p: {x: Int}) -> Int = p.with(y: 1)\n");
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::TYPE_MISMATCH && d.message.contains("with")),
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
            // `?` 箭头自 M7d 接受；这里仍检查函数体 / 值的普通类型不匹配。
            ("f: (g: (Int) !-> Int) -> Int = 1\n", ""),
            ("f: ((Int) ?-> Int) -> Int = 1\n", "E3001"),
            ("f: (g: () ?~> Int) -> Int = 1\n", ""),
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
id<a>: (x: a) -> a = x
compose<a, b, c>: (f: (b) -> c, g: (a) -> b) -> (a) -> c = (x): f(g(x))
main: () -> Str =
    a := id(1)
    b := id(\"s\")
    c := id(id)(True)
    d := id(id(id))([1])
    \"{a} {b} {c} {d} {id(1) + 1}{id(\"x\") ++ \"y\"}\"
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 同一个 id 在同一表达式里取不同类型；函数类型的值也行
        let src = "id<a>: (x: a) -> a = x\nmain: () -> Int = id((n): n * 2)(20) + id(2)\n";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // M6：运算给 rigid 记录 `a <: Int`，不再在定义处把 a 单态化；
        // 约束随方案实例化，错误实参在调用点被拒绝。
        assert!(full_check("id<a>: (x: a) -> a = x + 1\nmain: () -> Int = 0\n").is_empty());
        let d = first_diag("id<a>: (x: a) -> a = x + 1\nmain: () -> Str = id(\"x\")\n");
        assert_eq!(d.code, codes::TYPE_MISMATCH);
        assert!(d.message.contains("约束"), "{d:#?}");
        // 两个不同的类型变量不能互换
        let d = first_diag("f<a, b>: (x: a, y: b) -> a = y\nmain: () -> Int = 0\n");
        assert!(
            d.message.contains("`a`") && d.message.contains("`b`"),
            "{d:#?}"
        );
        assert_eq!(d.labels.len(), 2, "{d:#?}");
    }

    #[test]
    fn local_let_generalization_and_lambda_inference() {
        let src = "\
main: () -> Str =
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
            "f: (x: Int) -> Str =\n    g := (y): (y, x)\n    q := g(\"s\")\n    case q:\n        (_, n) -> n ++ \"\"\nmain: () -> Int = 0\n",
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
        // 推断出的参数类型由体里的运算定下：`x + 1` 让 x 是 Int，再传 Str 就错
        let diags = full_check("f := (g): g(1) + g(\"s\")\nmain: () -> Int = 0\n");
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::TYPE_MISMATCH && d.message.contains("Str")),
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
main: () -> Str = \"{double(21)}, {n}, {fact(5)}, {even(10)}, {odd(7)}, {swap(swap((1, 2)))}\"
double: (x: Int) = x * 2
fact: (n: Int) = if n <= 1: 1 else: n * fact(n - 1)
even: (n: Int) = if n == 0: True else: odd(n - 1)
odd: (n: Int) = if n == 0: False else: even(n - 1)
swap<a, b>: (p: (a, b)) -> (b, a) =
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
main: () -> Str = \"{f(1)}, {g(\"s\")}\"
f<a>: (x: a) -> a = if True: x else: g(x)
g<b>: (y: b) -> b = if True: y else: f(y)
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
Pair<a, b>: type =
    | Pair {first: a, second: b}
Tree<a>: type =
    | Leaf
    | Node {left: Tree<a>, value: a, right: Tree<a>}
swap<a, b>: (p: Pair<a, b>) -> Pair<b, a> =
    case p:
        Pair {first, second} -> Pair {first: second, second: first}
size<a>: (t: Tree<a>) -> Int =
    case t:
        Leaf                  -> 0
        Node {left, _, right} -> 1 + size(left) + size(right)
find: (t: Tree<Int>, want: Int) -> Bool =
    case t:
        Leaf                   -> False
        Node {left, value, right} -> value == want || find(left, want) || find(right, want)
main: () -> Str =
    p: Pair<Int, Str> = Pair {first: 1, second: \"one\"}
    q := swap(p)
    swapped_back := swap(q)
    t: Tree<Int> = Node {left: Leaf, value: 1, right: Node {left: Leaf, value: 2, right: Leaf}}
    s: Tree<Str> = Node {left: Leaf, value: \"a\", right: Leaf}
    nested: Tree<Option<Int>> = Node {left: Leaf, value: None, right: Leaf}
    \"{q}, {swapped_back}, {swapped_back == p}, {size(t)}, {find(t, 2)}, {nested}\"
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 载荷里的类型参数按应用点替换：Tree<Str> 的 value 是 Str
        let diags = full_check(
            "Tree<a>: type =\n    | Leaf\n    | Node {left: Tree<a>, value: a, right: Tree<a>}\nf: (t: Tree<Str>) -> Int =\n    case t:\n        Leaf -> 0\n        Node {value, ..} -> value\nmain: () -> Int = 0\n",
        );
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::TYPE_MISMATCH && d.message.contains("Str")),
            "{diags:#?}"
        );
        // 同一个构造器在不同应用点：Leaf 既是 Tree<Int> 又是 Tree<Str>
        let diags = full_check(
            "Tree<a>: type =\n    | Leaf\n    | Node {left: Tree<a>, value: a, right: Tree<a>}\nf: () -> Bool =\n    a: Tree<Int> = Leaf\n    b: Tree<Str> = Leaf\n    a == b\nmain: () -> Int = 0\n",
        );
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::TYPE_MISMATCH && d.message.contains("Tree")),
            "{diags:#?}"
        );
        // 用户泛型里的函数值同样不可比较（载荷展开时替换类型参数）
        let diags = full_check(
            "Box<a>: type =\n    | Box ((a) -> Int)\nf: (b: Box<Int>) -> Bool = b == b\nmain: () -> Int = 0\n",
        );
        assert!(
            diags.iter().all(|d| d.code == codes::UNSUPPORTED)
                && diags.iter().any(|d| d.message.contains("函数")),
            "{diags:#?}"
        );
        // Option / Result 与用户泛型嵌套
        let src = "\
main: () -> Str =
    x: Option<Result<Int, IntErr>> = Some (Ok 1)
    y: [Option<Int>] = [Some 1, None, Some 2]
    z: Option<Option<Int>> = Some None
    w: Result<Option<Int>, IntErr> = Ok (Some 3)
    \"{x}, {y}, {z}, {w}, {[Some (Some 1), None]}\"
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
    }

    #[test]
    fn type_argument_arity_and_unbound_type_variables() {
        // 类型参数个数
        for (src, needle) in [
            ("Tree<a>: type =\n    | Leaf\na: Tree = Leaf\nmain: () -> Int = 0\n", "需要 1 个类型参数"),
            ("Tree<a>: type =\n    | Leaf\na: Tree<Int, Int> = Leaf\nmain: () -> Int = 0\n", "得到 2"),
            ("Shape: type =\n    | Circle Int\na: Shape<Int> = Circle 1\nmain: () -> Int = 0\n", "不接受类型参数"),
            ("Pair<a, b>: type =\n    | Pair {first: a, second: b}\na: Pair<Int> = Pair {first: 1, second: 2}\nmain: () -> Int = 0\n", "需要 2 个类型参数"),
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
        // 显式声明的类型变量（`f<b>: (x: b) -> Int` 合法）；未绑定只发生在
        // 局部注解与类型声明的载荷里
        let diags = full_check("f<b>: (x: b) -> Int = 1\nmain: () -> Int = f(1)\n");
        assert!(diags.is_empty(), "{diags:#?}");
        let diags = full_check("f: (x: Int) -> Int =\n    y: a = 1\n    y\nmain: () -> Int = 0\n");
        assert!(
            diags
                .iter()
                .any(|d| d.code == codes::UNKNOWN_TYPE && d.message.contains("`a`")),
            "{diags:#?}"
        );
        let diags = full_check(
            "Tree<a>: type =\n    | Leaf\n    | Node {left: Tree<a>, value: b, right: Tree<a>}\nmain: () -> Int = 0\n",
        );
        assert!(
            diags.iter().any(|d| d.code == codes::UNKNOWN_TYPE
                && d.message.contains("`b`")
                && d.help.as_deref().is_some_and(|h| h.contains("`a`"))),
            "{diags:#?}"
        );
        // 整个签名是一个作用域：参数与返回类型、嵌套函数类型里的 a 是同一个变量
        let src = "\
apply<a>: (f: (a) -> a, x: a) -> a = f(x)
main: () -> Str = \"{apply((n): n * 2, 21)}, {apply((s): s ++ \"!\", \"a\")}\"
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 两个 a：参数类型与 f 的参数类型要一致
        let diags = full_check(
            "apply<a>: (f: (a) -> a, x: a) -> a = f(x)\nmain: () -> Int = apply((n): n * 2, \"s\")\n",
        );
        assert!(
            diags.iter().any(|d| d.code == codes::TYPE_MISMATCH),
            "{diags:#?}"
        );
        // 局部注解可以引用所在签名的类型变量
        let src = "f<a>: (x: a) -> a =\n    copy: a = x\n    copy\nmain: () -> Int = f(1)\n";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 顶层值注解里的类型变量同样量化：`nothing<a>: Option<a> = None` 是合法的多态值，
        // 每次引用可实例化成不同具体类型；插值仍需具体的数据类型。
        let src = "nothing<a>: Option<a> = None\nmain: () -> Option<Int> = nothing\n";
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
                "Tree<a>: type =\n    | Leaf\n    | Node {left: Tree<a>, value: a, right: Tree<a>}\nsize<a>: (t: Tree<a>) -> Int = 0\nf: () -> Int = size(Leaf)\nmain: () -> Int = 0\n",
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
            "f<a>: (xs: [a]) -> [a] = xs ++ []\nmain: () -> [Int] = f([1])\n",
            "f<a>: (o: Option<a>) -> Option<a> = if True: None else: o\nmain: () -> Option<Int> = f(Some 1)\n",
            "f: () -> Option<Int> = if True: None else: Some 1\n",
            "f: () -> [Int] = [] ++ []\n",
            "f: () -> Result<Int, IntErr> = if True: Ok 1 else: Err DivByZero\n",
            "f: (xs: [Int]) -> Bool = xs == []\n",
            "f: () -> Option<Int> =\n    x: Option<Int> = None\n    x\n",
            "f: () -> Option<Int> =\n    x <- first([])\n    Some x\n",
            "f := (x): if True: [] else: [x]\nmain: () -> Str = \"{f([1])}, {f(\"ab\")}\"\n",
            "main: () -> Str =\n    f := (x): case x:\n        None -> []\n        Some v -> [v]\n    \"{f(Some 1)}\"\n",
            "f: () -> [Int] =\n    xs: [Int] = []\n    xs ++ [1]\nmain: () -> Int = 0\n",
            "f: (xs: [Int]) -> [Int] =\n    ys := xs ++ []\n    ys\nmain: () -> Int = 0\n",
            "f: () -> [Int] =\n    x: Int = length([1])\n    xs := [x]\n    xs\nmain: () -> Int = 0\n",
            "nothing<a>: Option<a> = None\nmain: () -> Option<Int> = nothing\n",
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
        let diags = full_check("f<a>: (x: a) -> a = x(x)\nmain: () -> Int = 0\n");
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
g: (xs: [Int]) -> Option<Int> =
    x <- first(xs)
    Some x
main: () -> Str =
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
        let diags = full_check("f: () -> Option<Int> = first([])\n");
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
    fn wide_arrow_warns_and_suggests_the_narrowed_fixed_arrow() {
        // 过宽只是警告：不产出任何 error。
        let warnings = |src: &str| -> Vec<Diagnostic> {
            let diags = full_check(src);
            assert!(
                diags.iter().all(|d| !d.is_error()),
                "{src}: 过宽只是警告：{diags:#?}"
            );
            diags
        };
        // !~> → ~>
        let diags = warnings("f: () !~> Int = 1 / 2\nmain: () -> Int = 0\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::WIDE_ARROW],
            "{diags:#?}"
        );
        assert!(diags[0].message.contains("`~>`"), "{diags:#?}");
        // !-> → -> 与 !~> → ->
        for src in [
            "f: () !-> Int = 1\nmain: () -> Int = 0\n",
            "f: () !~> Int = 1\nmain: () -> Int = 0\n",
        ] {
            let diags = warnings(src);
            assert_eq!(
                diags.iter().map(|d| d.code).collect::<Vec<_>>(),
                vec![codes::WIDE_ARROW],
                "{src}: {diags:#?}"
            );
            assert!(diags[0].message.contains("`->`"), "{src}: {diags:#?}");
        }
        // !~> → !->：世界效应来自 `Out.println`
        let diags =
            warnings("f: (o: Out) !~> () = o.println(\"x\")\nmain: (o: Out) !~> () = f(o)\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::WIDE_ARROW],
            "{diags:#?}"
        );
        assert!(diags[0].message.contains("`!->`"), "{diags:#?}");
        // ~> → ->
        let diags = warnings("f: () ~> Int = 1\nmain: () -> Int = 0\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::WIDE_ARROW],
            "{diags:#?}"
        );
        assert!(diags[0].message.contains("`->`"), "{diags:#?}");
        // 准确声明不警告：-> ~> !-> !~> 都与体的效应一致
        for src in [
            "f: () -> Int = 1\nmain: () -> Int = f()\n",
            "f: () ~> Int = 1 / 2\nmain: () -> Int = 0\n",
            "f: (o: Out) !-> () = o.println(\"x\")\nmain: (o: Out) !-> () = f(o)\n",
            "f: (o: Out) !~> () =\n    o.println(\"x\")\n    abort(\"y\")\nmain: (o: Out) !~> () = f(o)\n",
            // 绑定与推断位 lambda（declared 为 None）不误报
            "main: () -> Int =\n    g := (x): x + 1\n    g(4)\n",
            "main: () ~> Int =\n    g := (x): x / 2\n    g(4)\n",
        ] {
            let diags = full_check(src);
            assert!(diags.is_empty(), "{src}: {diags:#?}");
        }
    }

    #[test]
    fn world_effect_mismatch_has_formal_message_and_sites() {
        // 声明装不下世界效应：E3010 指向声明，相关位置指向世界效应的来源，不再是 M4 占位。
        let diags =
            full_check("f: (o: Out) -> () = o.println(\"x\")\nmain: (o: Out) -> () = f(o)\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::EFFECT_MISMATCH],
            "{diags:#?}"
        );
        let d = &diags[0];
        assert!(d.message.contains("世界"), "{d:#?}");
        assert!(!d.message.contains("M4"), "{d:#?}");
        assert_eq!(d.labels.len(), 1, "相关位置指向 println 调用：{d:#?}");
        assert!(d.labels[0].message.contains("Out.println"), "{d:#?}");
        let help = d.help.as_deref().unwrap_or("");
        assert!(help.contains("!->"), "{d:#?}");
        // ~> 装不下世界效应；!-> 装不下中止（消息按超出的效应区分）
        let diags =
            full_check("f: (o: Out) ~> () = o.println(\"x\")\nmain: (o: Out) ~> () = f(o)\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::EFFECT_MISMATCH],
            "{diags:#?}"
        );
        assert!(diags[0].message.contains("世界"), "{diags:#?}");
        let diags = full_check("f: (x: Int) !-> Int = x / 2\nmain: () -> Int = 0\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::EFFECT_MISMATCH],
            "{diags:#?}"
        );
        assert!(diags[0].message.contains("中止"), "{diags:#?}");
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
Tree<a>: type =
    | Leaf
    | Node {left: Tree<a>, value: a, right: Tree<a>}
size<a>: (t: Tree<a>) -> Int =
    case t:
        Leaf                  -> 0
        Node {left, _, right} -> 1 + size(left) + size(right)
main: () -> Int =
    t: Tree<Int> = Leaf
    size(t)
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        let diags = full_check(
            "Tree<a>: type =\n    | Leaf\n    | Node {left: Tree<a>, value: a, right: Tree<a>}\nf<a>: (t: Tree<a>) -> Int =\n    case t:\n        Leaf -> 0\n        Node {left, _, right} -> 1\n        Node {left, _, right} -> 2\nmain: () -> Int = 0\n",
        );
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::UNREACHABLE],
            "{diags:#?}"
        );
        let diags = full_check(
            "Tree<a>: type =\n    | Leaf\n    | Node {left: Tree<a>, value: a, right: Tree<a>}\nf<a>: (t: Tree<a>) -> Int =\n    case t:\n        Leaf -> 0\n        Node {left, _, right} -> size(left)\nmain: () -> Int = 0\n",
        );
        assert_eq!(diags[0].code, codes::UNDEFINED_NAME, "{diags:#?}");
        // 模式把推断变量定成形状：`case x: Some v` 让 x 是 Option
        let src = "\
main: () -> Str =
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
