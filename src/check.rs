//! 显式类型检查。入口分 `infer`（推导）与 `check`（按期望类型检查）两层；MVP 的 check
//! 只做类型相等，但 if / case / 块在 check 位按期望类型分派，后续加入上行与推断时不必改结构。
//!
//! M4：和类型与构造器（内建 `Option` / `Result` / `IntErr` 与用户 `type`）、`case` 的模式
//! 类型检查与穷尽性 / 不可达分析（模式矩阵的 usefulness 算法）、固定效应 `->` `~>` `!->`
//! `!~>` 的检查（`/` `%` `[]` `abort` `assert` 与调用 `~>` 函数都会把中止效应传给调用方）、
//! `<-` 的 early-return 类型规则，以及内建自由函数与 `Int.div` / `Int.rem`。
//!
//! 所有用户错误在这里都是 `Diagnostic`；类型已报错的子树返回 `Type::Error`，不再级联。

use crate::ast::*;
use crate::diagnostic::{codes, Diagnostic};
use crate::resolve::{CtorDecl, Resolution, TypeOwner};
use crate::span::Span;
use crate::types::{Effect, SumId, Type};

/// 顶层声明的类型；下标即 `DefId`。函数是 `Type::Fn`（参数、返回类型、声明的效应），
/// 值绑定是它的注解类型（可以是函数类型），类型声明没有值类型。
struct Sig(Type);

/// 变体的载荷类型（用户类型；内建的由检查器按类型参数现算）。
#[derive(Clone, Debug, PartialEq)]
enum PayloadType {
    /// 位置载荷：一个类型。
    Positional(Type),
    /// 记录载荷：字段按**声明顺序**（记录模式的 `_` 按位置对应，构造与比较再按名字排序）。
    Record(Vec<(String, Type)>),
}

/// 一个变体的全部载荷类型（按位置），穷尽性分析与模式检查共用。
fn payload_types(payload: &Option<PayloadType>) -> Vec<Type> {
    match payload {
        Some(PayloadType::Positional(t)) => vec![t.clone()],
        Some(PayloadType::Record(fields)) => fields.iter().map(|(_, t)| t.clone()).collect(),
        None => Vec::new(),
    }
}

pub fn check(program: &Program, resolution: &Resolution) -> Vec<Diagnostic> {
    let mut checker = Checker {
        decls: &program.decls,
        resolution,
        local_types: vec![Type::Error; resolution.locals.len()],
        sigs: Vec::with_capacity(program.decls.len()),
        payload_types: vec![None; program.decls.len()],
        diagnostics: Vec::new(),
        effect: Effect::PURE,
        abort_sites: Vec::new(),
        current_ret: None,
    };
    // 第 0 遍：和类型声明里的载荷类型。类型名已经全部登记，顺序无关、允许互相递归。
    for (i, decl) in program.decls.iter().enumerate() {
        let DeclKind::Type(ty) = &decl.kind else {
            continue;
        };
        let mut payloads = Vec::with_capacity(ty.variants.len());
        for variant in &ty.variants {
            let payload = match &variant.payload {
                Some(VariantPayload::Positional(t)) => {
                    Some(PayloadType::Positional(checker.resolve_type(t)))
                }
                Some(VariantPayload::Record(fields)) => {
                    let mut resolved = Vec::with_capacity(fields.len());
                    let mut dup = false;
                    for f in fields {
                        if resolved.iter().any(|(n, _)| n == &f.name.name) {
                            checker.error(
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
                        resolved.push((f.name.name.clone(), checker.resolve_type(&f.ty)));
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
        checker.payload_types[i] = Some(payloads);
    }
    // 第一遍：签名。每个签名只解析一次，类型名错误只报一次。
    for decl in &program.decls {
        let ty = match &decl.kind {
            DeclKind::Func(f) => Type::Fn {
                params: f
                    .params
                    .iter()
                    .map(|p| checker.resolve_type(&p.ty))
                    .collect(),
                ret: Box::new(checker.resolve_type(&f.ret)),
                effect: f.arrow.effect(),
            },
            DeclKind::Binding(b) => checker.resolve_type(&b.ty),
            DeclKind::Type(_) | DeclKind::Error => Type::Error,
        };
        checker.sigs.push(Sig(ty));
    }
    // 第二遍：函数体按声明的返回类型与箭头检查，顶层绑定的右边按注解检查（必须是纯的）。
    for (i, decl) in program.decls.iter().enumerate() {
        match &decl.kind {
            DeclKind::Func(f) => {
                let sig = checker.sigs[i].0.clone();
                let Type::Fn {
                    params,
                    ret,
                    effect,
                } = &sig
                else {
                    continue;
                };
                for (p, ty) in f.params.iter().zip(params) {
                    if let Some(local) = p.local {
                        checker.local_types[local.0].clone_from(ty);
                    }
                }
                let arrow = f.arrow;
                checker.check_body(
                    &f.body,
                    ret,
                    Some((**ret).clone()),
                    *effect,
                    arrow,
                    decl.span,
                );
            }
            DeclKind::Binding(b) => {
                let ty = checker.sigs[i].0.clone();
                checker.check_body(&b.init, &ty, None, Effect::PURE, ArrowKind::PURE, decl.span);
            }
            DeclKind::Type(_) | DeclKind::Error => {}
        }
    }
    checker.diagnostics
}

struct Checker<'a> {
    decls: &'a [Decl],
    resolution: &'a Resolution,
    /// `LocalId` → 类型。参数在进入函数时填，绑定在检查右边之后填，模式绑定在检查模式时填。
    local_types: Vec<Type>,
    sigs: Vec<Sig>,
    /// 类型声明（按 `DefId`）→ 每个变体的载荷类型。
    payload_types: Vec<Option<Vec<Option<PayloadType>>>>,
    diagnostics: Vec<Diagnostic>,
    /// 当前函数 / lambda 体累计的效应。
    effect: Effect,
    /// 产生中止效应的位置与描述：声明装不下时作相关标签。
    abort_sites: Vec<(Span, String)>,
    /// 当前函数 / lambda 的返回类型；`<-` 据此检查能否原样提前返回。顶层值为 `None`。
    current_ret: Option<Type>,
}

impl Checker<'_> {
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

    /// 记一处中止效应。
    fn aborting(&mut self, span: Span, what: impl Into<String>) {
        self.effect = self.effect.union(ArrowKind::ABORT.effect());
        self.abort_sites.push((span, what.into()));
    }

    /// 递归解析容器参数；M5 的类型变量解析会在这里加入。
    fn resolved(&self, t: &Type) -> Type {
        match t {
            Type::List(elem) => Type::List(Box::new(self.resolved(elem))),
            Type::Tuple(elems) => Type::Tuple(elems.iter().map(|e| self.resolved(e)).collect()),
            Type::Record(fields) => Type::Record(
                fields
                    .iter()
                    .map(|(n, t)| (n.clone(), self.resolved(t)))
                    .collect(),
            ),
            Type::Sum(sum) => Type::Sum(crate::types::SumType::new(
                sum.id,
                &sum.name,
                sum.args.iter().map(|a| self.resolved(a)).collect(),
            )),
            Type::Fn {
                params,
                ret,
                effect,
            } => Type::Fn {
                params: params.iter().map(|p| self.resolved(p)).collect(),
                ret: Box::new(self.resolved(ret)),
                effect: *effect,
            },
            _ => t.clone(),
        }
    }

    /// 结构类型相等检查，递归比较容器与和类型参数。`Error` 与 `Abort` 不在这里处理
    ///（调用方先把它们排除）；M5 会在这里加入类型变量合一，而不是复用检查位上行。
    fn unify(&mut self, a: &Type, b: &Type) -> bool {
        let a = self.resolved(a);
        let b = self.resolved(b);
        if a == b {
            return true;
        }
        match (&a, &b) {
            (Type::List(x), Type::List(y)) => self.unify(x, y),
            (Type::Tuple(x), Type::Tuple(y)) => {
                x.len() == y.len() && x.iter().zip(y).all(|(p, q)| self.unify(p, q))
            }
            (Type::Record(x), Type::Record(y)) => {
                x.len() == y.len()
                    && x.iter()
                        .zip(y)
                        .all(|((nx, px), (ny, py))| nx == ny && self.unify(px, py))
            }
            (Type::Sum(x), Type::Sum(y)) => {
                x.id == y.id
                    && x.args.len() == y.args.len()
                    && x.args.iter().zip(&y.args).all(|(p, q)| self.unify(p, q))
            }
            (
                Type::Fn {
                    params: px,
                    ret: rx,
                    effect: ex,
                },
                Type::Fn {
                    params: py,
                    ret: ry,
                    effect: ey,
                },
            ) => {
                px.len() == py.len()
                    && px.iter().zip(py).all(|(p, q)| self.unify(p, q))
                    && self.unify(rx, ry)
                    && ex == ey
            }
            _ => false,
        }
    }

    /// 表面类型 → 内部类型。parser 已经报过的 `Error` 这里不再报。
    fn resolve_type(&mut self, ann: &crate::ast::Type) -> Type {
        match &ann.kind {
            TypeKind::Name(name) => match name.name.as_str() {
                "Int" => Type::Int,
                "Bool" => Type::Bool,
                "String" => Type::Str,
                "Char" => Type::Char,
                "Option" | "Result" => {
                    self.error(
                        codes::UNKNOWN_TYPE,
                        ann.span,
                        format!(
                            "`{}` 需要类型参数：`Option Int` / `Result Int IntErr`",
                            name.name
                        ),
                    );
                    Type::Error
                }
                other => match self.resolution.types.get(other) {
                    Some(owner) => self.sum_type(*owner, other, Vec::new()),
                    None => {
                        let mut diag = Diagnostic::error(
                            codes::UNKNOWN_TYPE,
                            ann.span,
                            format!("未知类型 `{other}`（MVP 只有 Int、Bool、String、Char、() 与结构类型）"),
                        );
                        if name.is_upper() {
                            diag = diag.with_help(format!(
                                "自定义和类型先声明：`{other}: type =\\n    | …`"
                            ));
                        } else {
                            diag = diag.with_help("类型变量与用户泛型在 M5；现在的类型都要写具体");
                        }
                        self.diagnostics.push(diag);
                        Type::Error
                    }
                },
            },
            TypeKind::Unit => Type::Unit,
            TypeKind::List(elem) => Type::List(Box::new(self.resolve_type(elem))),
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
                Type::Fn {
                    params: params.iter().map(|p| self.resolve_type(&p.ty)).collect(),
                    ret: Box::new(self.resolve_type(ret)),
                    effect,
                }
            }
            TypeKind::App { head, args } => {
                let head_name = head.name.as_str();
                let (owner, arity) = match head_name {
                    "Option" => (TypeOwner::Option, 1),
                    "Result" => (TypeOwner::Result, 2),
                    _ => {
                        if self.resolution.types.contains_key(head_name) {
                            self.unsupported(
                                ann.span,
                                format!("类型 `{head_name}` 的类型参数（用户泛型在 M5）"),
                            );
                        } else {
                            self.unsupported(
                                ann.span,
                                format!("泛型类型 `{head_name}`（用户泛型在 M5）"),
                            );
                        }
                        return Type::Error;
                    }
                };
                if args.len() != arity {
                    self.error(
                        codes::UNKNOWN_TYPE,
                        ann.span,
                        format!(
                            "`{head_name}` 需要 {arity} 个类型参数，得到 {}（如 `{}`）",
                            args.len(),
                            if arity == 1 {
                                "Option Int"
                            } else {
                                "Result Int IntErr"
                            }
                        ),
                    );
                    return Type::Error;
                }
                let args: Vec<Type> = args.iter().map(|a| self.resolve_type(a)).collect();
                self.sum_type(owner, head_name, args)
            }
            TypeKind::Error => Type::Error,
        }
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

    fn ctor(&self, id: CtorId) -> &CtorDecl {
        &self.resolution.ctors[id.0 as usize]
    }

    /// 构造器在给定和类型下的载荷类型（按位置）。内建的 `Some` / `Ok` / `Err` 由类型参数确定。
    fn ctor_arg_types(&self, id: CtorId, sum: &crate::types::SumType) -> Vec<Type> {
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
                self.payload_types[def.0]
                    .as_ref()
                    .and_then(|payloads| payloads.get(decl.index))
                    .map_or_else(Vec::new, payload_types)
            }
        }
    }

    /// 记录载荷的字段（声明顺序）；不是记录载荷就是 `None`。
    fn ctor_fields(&self, id: CtorId) -> Option<Vec<(String, Type)>> {
        let decl = self.ctor(id);
        let TypeOwner::User(def) = decl.owner else {
            return None;
        };
        match self.payload_types[def.0]
            .as_ref()
            .and_then(|payloads| payloads.get(decl.index))
        {
            Some(Some(PayloadType::Record(fields))) => Some(fields.clone()),
            _ => None,
        }
    }

    /// 类型里是否递归含函数值。用户和类型的载荷在声明表而不在 `SumType.args`，
    /// 必须沿声明展开；递归和类型用 visiting 防止无限展开。
    fn type_contains_fn(&self, ty: &Type) -> bool {
        fn visit(checker: &Checker, ty: &Type, visiting: &mut Vec<DefId>) -> bool {
            match ty {
                Type::Fn { .. } => true,
                Type::List(elem) => visit(checker, elem, visiting),
                Type::Tuple(elems) => elems.iter().any(|t| visit(checker, t, visiting)),
                Type::Record(fields) => fields.iter().any(|(_, t)| visit(checker, t, visiting)),
                Type::Sum(sum) => {
                    if sum.args.iter().any(|t| visit(checker, t, visiting)) {
                        return true;
                    }
                    let SumId::User(def) = sum.id else {
                        return false;
                    };
                    if visiting.contains(&def) {
                        return false;
                    }
                    visiting.push(def);
                    let found = checker.payload_types[def.0]
                        .as_ref()
                        .is_some_and(|variants| {
                            variants.iter().flatten().any(|payload| match payload {
                                PayloadType::Positional(t) => visit(checker, t, visiting),
                                PayloadType::Record(fields) => {
                                    fields.iter().any(|(_, t)| visit(checker, t, visiting))
                                }
                            })
                        });
                    visiting.pop();
                    found
                }
                Type::Int
                | Type::Bool
                | Type::Str
                | Type::Char
                | Type::Unit
                | Type::Abort
                | Type::Error => false,
            }
        }
        visit(self, ty, &mut Vec::new())
    }

    /// 构造器属于哪个和类型：被匹配值 / 期望类型是否就是它。
    fn ctor_matches_sum(&self, id: CtorId, sum: &crate::types::SumType) -> bool {
        match self.ctor(id).owner {
            TypeOwner::Option => sum.id == SumId::Option,
            TypeOwner::Result => sum.id == SumId::Result,
            TypeOwner::IntErr => sum.id == SumId::IntErr,
            TypeOwner::User(def) => sum.id == SumId::User(def),
        }
    }

    /// 这个和类型的全部构造器（按声明顺序）；用于穷尽性分析。
    fn sum_ctors(&self, sum: &crate::types::SumType) -> Vec<CtorId> {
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

    /// 检查一个函数体 / lambda 体：按返回类型检查，再把累计效应与声明的箭头对照。
    #[allow(clippy::too_many_arguments)]
    fn check_body(
        &mut self,
        body: &Block,
        ret: &Type,
        current_ret: Option<Type>,
        declared: Effect,
        arrow: ArrowKind,
        decl_span: Span,
    ) {
        let saved = (
            self.effect,
            std::mem::take(&mut self.abort_sites),
            self.current_ret.take(),
        );
        self.effect = Effect::PURE;
        self.current_ret = current_ret;
        self.block(body, Some(ret));
        let (effect, sites) = (self.effect, std::mem::take(&mut self.abort_sites));
        self.effect = saved.0;
        self.abort_sites = saved.1;
        self.current_ret = saved.2;
        if declared.allows(effect) {
            return;
        }
        let what = if self.current_ret.is_none() && arrow == ArrowKind::PURE && decl_span.start == 0
        {
            "顶层值绑定"
        } else {
            "函数"
        };
        let _ = what;
        let message = if effect.world {
            format!("声明为 `{arrow}`，但函数体碰了世界（M4 还没有世界效应的来源）")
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
                    let t = self.resolved(&inferred);
                    if !matches!(t, Type::Unit | Type::Error | Type::Abort) {
                        let mut diag = Diagnostic::error(
                            codes::TYPE_MISMATCH,
                            e.span,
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
                BlockItem::Expr(e) => {
                    if let Some(t) = expected {
                        self.check(e, t);
                    } else {
                        return self.infer(e);
                    }
                }
            }
        }
        expected.cloned().unwrap_or(Type::Error)
    }

    fn check_let(&mut self, l: &Let) {
        let ty = self.resolve_type(&l.ty);
        self.check(&l.init, &ty);
        if let Some(local) = l.local {
            self.local_types[local.0] = ty;
        }
    }

    /// `x <- expr` / `_ <- expr`：右边是 `Option T` 或 `Result T E`，绑定 `x: T`；
    /// `None` / `Err` 原样作为当前函数的返回值，所以函数必须返回同形状的类型
    ///（`Result` 还要同一个错误类型；跨错误类型的平铺在 M6）。
    fn check_early_return(&mut self, e: &EarlyReturn) {
        let inferred = self.infer(&e.init);
        let ty = self.resolved(&inferred);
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
                    format!("`<-` 的右边需要 `Option T` 或 `Result T E`，得到 `{other}`"),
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
                    annot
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
        match &self.current_ret {
            None => self.error(
                codes::TYPE_MISMATCH,
                e.span,
                "`<-` 只能用在函数或 lambda 体里：顶层值绑定没有可以提前返回的函数",
            ),
            Some(Type::Error) => {}
            Some(ret @ Type::Sum(s)) if s.id == SumId::Option && shape == "Option" => {
                let _ = ret;
            }
            Some(Type::Sum(s)) if s.id == SumId::Result && shape == "Result" => {
                let declared_err = s.args.get(1).cloned().unwrap_or(Type::Error);
                let same_err = err_ty
                    .as_ref()
                    .is_some_and(|err| self.unify(err, &declared_err));
                if declared_err != Type::Error && !same_err {
                    let err = err_ty.clone().unwrap_or(Type::Error);
                    let ret = self.current_ret.clone().unwrap_or(Type::Error);
                    self.error(
                        codes::TYPE_MISMATCH,
                        e.span,
                        format!(
                            "`<-` 的右边错误类型是 `{err}`，但函数返回 `{ret}`：M4 只支持同错误类型的提前返回（跨错误类型的平铺在 M6，先用 `case` 自己处理）"
                        ),
                    );
                }
            }
            Some(ret) => {
                self.error(
                    codes::TYPE_MISMATCH,
                    e.span,
                    format!(
                        "`<-` 的右边是 `{shape} …`，遇到 `{}` 要把它原样作为返回值，但函数返回 `{ret}`：函数的返回类型要是同形状的 `{shape} T`",
                        if shape == "Option" { "None" } else { "Err" }
                    ),
                );
            }
        }
    }

    /// 检查位：按期望类型检查表达式。
    fn check(&mut self, expr: &Expr, expected: &Type) {
        match &expr.kind {
            ExprKind::If { cond, then, else_ } => {
                self.check_if(expr.span, cond, then, else_.as_ref(), expected);
            }
            ExprKind::Block(b) => {
                self.block(b, Some(expected));
            }
            ExprKind::Lambda { params, body } => {
                self.check_lambda(expr.span, params, body, expected);
            }
            ExprKind::Case(case) => {
                self.check_case(expr.span, case, Some(expected));
            }
            // 容器字面量在检查位按期望类型分派：空 list、嵌套空 list 等推不出的
            // 情形由期望类型确定（M3b）。
            ExprKind::List(elems) => self.check_list(expr.span, elems, expected),
            ExprKind::Tuple(elems) => self.check_tuple(expr.span, elems, expected),
            ExprKind::Record(fields) => self.check_record(expr.span, fields, expected),
            ExprKind::Binary {
                op: BinaryOp::Concat,
                lhs,
                rhs,
            } => {
                let actual = self.concat(expr.span, lhs, rhs, Some(expected));
                self.expect_type(&actual, expected, expr.span, "这个表达式");
            }
            ExprKind::Var(Var::Ctor(ctor)) => {
                self.ctor_value(expr.span, *ctor, Some(expected));
            }
            ExprKind::Call {
                callee,
                args: ctor_args,
            } if matches!(callee.kind, ExprKind::Var(Var::Ctor(_))) => {
                let ExprKind::Var(Var::Ctor(ctor)) = callee.kind else {
                    unreachable!()
                };
                let actual =
                    self.ctor_call(expr.span, callee.span, ctor, ctor_args, Some(expected));
                self.expect_type(&actual, expected, expr.span, "这个表达式");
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
                    Some(expected),
                );
                self.expect_type(&actual, expected, expr.span, "这个表达式");
            }
            _ => {
                let actual = self.infer(expr);
                self.expect_type(&actual, expected, expr.span, "这个表达式");
            }
        }
    }

    /// lambda 只在检查位有意义：参数类型逐个取自期望的函数类型（M3a 不做 HM，不猜类型）。
    fn check_lambda(&mut self, span: Span, params: &[LambdaParam], body: &Block, expected: &Type) {
        let Type::Fn {
            params: expected_params,
            ret,
            effect,
        } = expected
        else {
            if *expected != Type::Error {
                self.error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!("lambda 需要函数类型，期望 `{expected}`"),
                );
            }
            return;
        };
        if params.len() != expected_params.len() {
            self.error(
                codes::ARITY,
                span,
                format!(
                    "lambda 有 {} 个参数，期望的函数类型 `{expected}` 需要 {} 个",
                    params.len(),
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
        self.check_body(body, ret, Some((**ret).clone()), *effect, arrow, span);
    }

    /// 两个分支先各按推断位检查并要求类型一致，再与期望类型比对（MVP 没有推断，
    /// 所以等价于按期望类型检查每个分支，但“分支类型不同”能单独报出来）。返回 if 的类型。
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
        // 期望是函数 / 容器 / 和类型时，分支可能是 lambda、空 list、`None` 等推不出类型的
        // 字面量：两个分支都按期望类型检查。其余期望仍先推断，保留 lambda 的 E3006。
        let both_against_expected = matches!(
            expected,
            Type::Fn { .. } | Type::List(_) | Type::Tuple(_) | Type::Record(_) | Type::Sum(_)
        );
        if both_against_expected {
            self.block(then, Some(expected));
            match else_ {
                Some(else_block) => {
                    self.block(else_block, Some(expected));
                }
                None => self.expect_type(&Type::Unit, expected, span, "没有 else 的 if 表达式"),
            }
            return expected.clone();
        }
        let then_ty = self.block(then, None);
        let Some(else_block) = else_ else {
            // 没有 else：整个 if 是 `()`。
            if *expected == Type::Error || *expected == Type::Unit {
                if then_ty != Type::Error && then_ty != Type::Unit && then_ty != Type::Abort {
                    self.error(
                        codes::TYPE_MISMATCH,
                        then.span,
                        format!(
                            "没有 else 的 if 类型为 `()`，但分支的类型是 `{then_ty}`（值被丢弃）"
                        ),
                    );
                }
            } else {
                self.expect_type(&Type::Unit, expected, span, "没有 else 的 if 表达式");
            }
            return Type::Unit;
        };
        let else_ty = self.block(else_block, None);
        if then_ty == Type::Error || else_ty == Type::Error {
            return Type::Error;
        }
        // `abort(…)` 不返回：另一个分支的类型就是 if 的类型。
        if then_ty == Type::Abort {
            return else_ty;
        }
        if else_ty == Type::Abort {
            return then_ty;
        }
        if !self.unify(&then_ty, &else_ty) {
            let then_ty = self.resolved(&then_ty);
            let else_ty = self.resolved(&else_ty);
            let diag = Diagnostic::error(codes::BRANCH_MISMATCH, span, "if 两个分支类型不同")
                .with_label(then.span, format!("这个分支是 `{then_ty}`"))
                .with_label(else_block.span, format!("这个分支是 `{else_ty}`"));
            self.diagnostics.push(diag);
            return Type::Error;
        }
        self.expect_type(&then_ty, expected, span, "if 表达式");
        then_ty
    }

    /// 推断位：推导表达式的类型。
    fn infer(&mut self, expr: &Expr) -> Type {
        match &expr.kind {
            ExprKind::Lit(Lit::Int(_)) => Type::Int,
            ExprKind::Lit(Lit::Bool(_)) => Type::Bool,
            ExprKind::Lit(Lit::Unit) => Type::Unit,
            ExprKind::Lit(Lit::Char(_)) => Type::Char,
            ExprKind::Lit(Lit::Str(parts)) => {
                // 插值表达式按普通规则检查；函数值（含容器里的）不能插值——
                // 函数值的显示语义设计未定，不擅自规定（M3b）。
                for part in parts {
                    if let StrPart::Interp(inner) = part {
                        let t = self.infer(inner);
                        if t != Type::Error && self.type_contains_fn(&t) {
                            self.unsupported(inner.span, "函数值插值（函数值的显示语义设计未定）");
                        }
                    }
                }
                Type::Str
            }
            ExprKind::Tuple(elems) => Type::Tuple(elems.iter().map(|e| self.infer(e)).collect()),
            ExprKind::List(elems) => self.infer_list(expr.span, elems),
            ExprKind::Record(fields) => self.infer_record(fields),
            ExprKind::Name(_) | ExprKind::Error => Type::Error,
            // 顶层函数与顶层值一样可以作为值使用（M3a）。
            ExprKind::Var(Var::Top(def)) => self.sigs[def.0].0.clone(),
            ExprKind::Lambda { .. } => {
                let diag = Diagnostic::error(
                    codes::LAMBDA_NO_TYPE,
                    expr.span,
                    "推断不出 lambda 的类型：参数类型只能来自期望的函数类型",
                )
                .with_help(
                    "给绑定写函数类型注解（`f: (Int) -> Int = (x): …`），或把 lambda 传给参数类型已知的函数",
                );
                self.diagnostics.push(diag);
                Type::Error
            }
            ExprKind::Var(Var::Ctor(ctor)) => self.ctor_value(expr.span, *ctor, None),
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
            ExprKind::Var(Var::Local(id)) => self.local_types[id.0].clone(),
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
                self.ctor_call(expr.span, callee.span, ctor, ctor_args, None)
            }
            ExprKind::Call {
                callee,
                args: builtin_args,
            } if matches!(callee.kind, ExprKind::Var(Var::Builtin(_))) => {
                let ExprKind::Var(Var::Builtin(builtin)) = callee.kind else {
                    unreachable!()
                };
                self.builtin_call(builtin, callee.span, builtin_args, expr.span, None)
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
                    other => {
                        self.error(
                            codes::TYPE_MISMATCH,
                            obj.span,
                            format!("只有 list 与 String 可以索引，得到 `{other}`"),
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
                match &obj_ty {
                    Type::List(_) | Type::Str => obj_ty,
                    Type::Error => Type::Error,
                    other => {
                        self.error(
                            codes::TYPE_MISMATCH,
                            obj.span,
                            format!("只有 list 与 String 可以切片，得到 `{other}`"),
                        );
                        Type::Error
                    }
                }
            }
            // 字段访问只对记录开放（UFCS 三级解析的第 1 级）；其余 `.` 是 M6 的方法调用。
            ExprKind::Member { obj, name } => {
                let obj_ty = self.infer(obj);
                match &obj_ty {
                    Type::Record(fields) => match fields.iter().find(|(n, _)| n == &name.name) {
                        Some((_, t)) => t.clone(),
                        None => {
                            self.error(
                                codes::TYPE_MISMATCH,
                                name.span,
                                format!("记录 `{obj_ty}` 没有字段 `{}`", name.name),
                            );
                            Type::Error
                        }
                    },
                    Type::Error => Type::Error,
                    _ => {
                        self.unsupported(expr.span, "方法调用 / UFCS（`.` 目前只对记录字段开放）");
                        Type::Error
                    }
                }
            }
        }
    }

    /// 构造器引用（不带实参）：空构造器就是它的和类型值；`None` 需要期望类型给出 `Option T`；
    /// 带载荷的构造器不能裸用。
    fn ctor_value(&mut self, span: Span, ctor: CtorId, expected: Option<&Type>) -> Type {
        let decl = self.ctor(ctor);
        let name = decl.name.clone();
        let takes_payload = decl.takes_positional_arg() || decl.takes_record();
        if takes_payload {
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
        if ctor == builtin_ctor::NONE {
            return match expected {
                Some(t @ Type::Sum(s)) if s.id == SumId::Option => t.clone(),
                Some(Type::Error) => Type::Error,
                Some(other) => {
                    self.error(
                        codes::TYPE_MISMATCH,
                        span,
                        format!("`None` 需要 `Option T`，得到 `{other}`"),
                    );
                    Type::Error
                }
                None => {
                    let diag = Diagnostic::error(
                        codes::NO_INFER,
                        span,
                        "推断不出 `None` 的类型：`Option T` 的 `T` 要由上下文确定",
                    )
                    .with_help(
                        "写类型注解（`x: Option Int = None`），或让类型来自参数 / 返回类型 / 另一边的操作数",
                    );
                    self.diagnostics.push(diag);
                    Type::Error
                }
            };
        }
        let result = match decl.owner {
            TypeOwner::User(def) => {
                self.sum_type(decl.owner, &self.decls[def.0].name.name, Vec::new())
            }
            TypeOwner::IntErr => self.sum_type(TypeOwner::IntErr, "IntErr", Vec::new()),
            TypeOwner::Option | TypeOwner::Result => Type::Error,
        };
        if let Some(expected) = expected {
            self.expect_type(&result, expected, span, format!("构造器 `{name}`").as_str());
        }
        result
    }

    /// 构造器应用。内建的 `Some` / `Ok` / `Err` 由期望类型补全另一个类型参数：
    /// `Some v` 推断位可得 `Option T`；`Ok v` / `Err e` 在推断位报 E3007（另一半未知）。
    fn ctor_call(
        &mut self,
        span: Span,
        _name_span: Span,
        ctor: CtorId,
        args: &[Expr],
        expected: Option<&Type>,
    ) -> Type {
        let decl = self.ctor(ctor);
        let name = decl.name.clone();
        let owner = decl.owner;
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
        let arg = args.first();
        match ctor {
            builtin_ctor::SOME => self.some_call(span, arg.unwrap(), expected),
            builtin_ctor::OK => self.ok_call(span, arg.unwrap(), expected, true),
            builtin_ctor::ERR => self.ok_call(span, arg.unwrap(), expected, false),
            _ if decl.takes_positional_arg() => {
                let arg_ty = self
                    .ctor_arg_types(
                        ctor,
                        &crate::types::SumType {
                            id: match owner {
                                TypeOwner::User(def) => SumId::User(def),
                                TypeOwner::IntErr => SumId::IntErr,
                                TypeOwner::Option | TypeOwner::Result => SumId::Option,
                            },
                            name: name.as_str().into(),
                            args: Vec::new(),
                        },
                    )
                    .into_iter()
                    .next()
                    .unwrap_or(Type::Error);
                self.check(arg.unwrap(), &arg_ty);
                let result = match owner {
                    TypeOwner::User(def) => {
                        self.sum_type(owner, &self.decls[def.0].name.name, Vec::new())
                    }
                    TypeOwner::IntErr => self.sum_type(TypeOwner::IntErr, "IntErr", Vec::new()),
                    TypeOwner::Option | TypeOwner::Result => Type::Error,
                };
                if let Some(expected) = expected {
                    self.expect_type(&result, expected, span, format!("构造器 `{name}`").as_str());
                }
                result
            }
            _ if decl.takes_record() => {
                let fields = self.ctor_fields(ctor).unwrap_or_default();
                let mut sorted = fields.clone();
                sorted.sort_by(|a, b| a.0.cmp(&b.0));
                self.check(arg.unwrap(), &Type::Record(sorted));
                let result = match owner {
                    TypeOwner::User(def) => {
                        self.sum_type(owner, &self.decls[def.0].name.name, Vec::new())
                    }
                    _ => Type::Error,
                };
                if let Some(expected) = expected {
                    self.expect_type(&result, expected, span, format!("构造器 `{name}`").as_str());
                }
                result
            }
            _ => {
                // 空构造器（Horse / DivByZero）：args 为空（数量已在上面检查）。
                self.ctor_value(span, ctor, expected)
            }
        }
    }

    fn some_call(&mut self, span: Span, arg: &Expr, expected: Option<&Type>) -> Type {
        match expected {
            Some(t @ Type::Sum(s)) if s.id == SumId::Option && s.args.len() == 1 => {
                let elem = s.args[0].clone();
                self.check(arg, &elem);
                t.clone()
            }
            Some(Type::Error) => {
                self.infer(arg);
                Type::Error
            }
            Some(other) => {
                let t = self.infer(arg);
                if t == Type::Error {
                    return Type::Error;
                }
                self.error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!("`Some …` 需要 `Option T`，得到 `{other}`"),
                );
                Type::Error
            }
            None => {
                let t = self.infer(arg);
                if t == Type::Error {
                    Type::Error
                } else {
                    Type::sum(SumId::Option, "Option", vec![t])
                }
            }
        }
    }

    /// `Ok v`（`is_ok`）或 `Err e`：成功类型 / 错误类型来自期望的 `Result T E`。
    fn ok_call(&mut self, span: Span, arg: &Expr, expected: Option<&Type>, is_ok: bool) -> Type {
        let (name, missing, other_half) = if is_ok {
            ("Ok", "错误类型 `E`", "成功类型")
        } else {
            ("Err", "成功类型 `T`", "错误类型")
        };
        match expected {
            Some(t @ Type::Sum(s)) if s.id == SumId::Result && s.args.len() == 2 => {
                let half = s.args[usize::from(!is_ok)].clone();
                self.check(arg, &half);
                t.clone()
            }
            Some(Type::Error) => {
                self.infer(arg);
                Type::Error
            }
            Some(other) => {
                let t = self.infer(arg);
                if t == Type::Error {
                    return Type::Error;
                }
                self.error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!("`{name} …` 需要 `Result T E`，得到 `{other}`"),
                );
                Type::Error
            }
            None => {
                let t = self.infer(arg);
                if t == Type::Error {
                    return Type::Error;
                }
                let diag = Diagnostic::error(
                    codes::NO_INFER,
                    span,
                    format!(
                        "推断不出 `{name} …` 的类型：`Result T E` 的{missing}要由上下文确定（{other_half}是 `{t}`）"
                    ),
                )
                .with_help(
                    "写类型注解（`x: Result Int IntErr = Ok 3`），或让类型来自参数 / 返回类型 / 另一边的操作数",
                );
                self.diagnostics.push(diag);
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
            BinaryOp::Concat => self.concat(span, lhs, rhs, None),
            BinaryOp::Eq | BinaryOp::Ne => {
                let (lt, rt) = self.operand_types(symbol, lhs, rhs, None);
                self.same_operands(span, symbol, &lt, &rt);
                if lt == rt && lt != Type::Error && self.type_contains_fn(&lt) {
                    // 只有两边同型才报函数相等未支持；Fn == Int 只报类型不同，
                    // 避免同一位置同时产生 E3001 与 E4001。容器里的函数值同样不可比较，
                    // 不能按指针或捕获偷偷比较（M3b）。
                    if matches!(lt, Type::Fn { .. }) {
                        self.unsupported(span, "函数值的相等比较（设计未定义函数相等）");
                    } else {
                        self.unsupported(span, "含函数值的容器不能比较相等（函数值不可比较）");
                    }
                }
                Type::Bool
            }
            BinaryOp::Lt | BinaryOp::Gt | BinaryOp::Le | BinaryOp::Ge => {
                let lt = self.infer(lhs);
                let rt = self.infer(rhs);
                for (t, at, side) in [(&lt, lhs.span, "左"), (&rt, rhs.span, "右")] {
                    if *t != Type::Error && *t != Type::Int && *t != Type::Str && *t != Type::Char {
                        self.error(
                            codes::TYPE_MISMATCH,
                            at,
                            format!(
                                "`{symbol}` 的{side}操作数应为 Int、Char 或 String，得到 `{t}`"
                            ),
                        );
                    }
                }
                self.same_operands(span, symbol, &lt, &rt);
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

    /// `++` 的期望结果类型只在两个可检查表达式都缺少上下文时作为后备；其余情况仍由
    /// 已知操作数确定另一边，避免把 `==` 的 Bool 期望误当成操作数类型。
    fn concat(&mut self, span: Span, lhs: &Expr, rhs: &Expr, expected: Option<&Type>) -> Type {
        let (lt, rt) = self.operand_types("++", lhs, rhs, expected);
        if lt == rt && matches!(lt, Type::Str | Type::List(_)) {
            return lt;
        }
        if lt != Type::Error && rt != Type::Error {
            self.error(
                codes::TYPE_MISMATCH,
                span,
                format!("`++` 需要两个 String 或两个元素类型相同的 list，得到 `{lt}` 与 `{rt}`"),
            );
        }
        Type::Error
    }

    fn same_operands(&mut self, span: Span, symbol: &str, lt: &Type, rt: &Type) {
        if *lt != Type::Error && *rt != Type::Error && lt != rt {
            self.error(
                codes::TYPE_MISMATCH,
                span,
                format!("`{symbol}` 两边类型不同：`{lt}` 与 `{rt}`"),
            );
        }
    }

    /// 推断二元操作数的类型。已知一侧的类型后，另一侧可检查表达式按它检查，
    /// 因而嵌套的容器、lambda、if / 块与 `++` 也能取得类型。两侧都缺少上下文时，
    /// 只有 `++` 可以使用结果期望类型；否则仍报 E3007。
    fn operand_types(
        &mut self,
        symbol: &str,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&Type>,
    ) -> (Type, Type) {
        let lhs_checkable = is_checkable(lhs);
        let rhs_checkable = is_checkable(rhs);
        let lhs_needs = needs_context(lhs);
        let rhs_needs = needs_context(rhs);

        if lhs_checkable && rhs_checkable && lhs_needs && rhs_needs {
            if let Some(expected) = expected {
                let lt = self.checkable_against(lhs, expected);
                if lt == Type::Error {
                    return (Type::Error, Type::Error);
                }
                let rt = self.checkable_against(rhs, expected);
                return (lt, rt);
            }
            if is_empty_list(lhs) && is_empty_list(rhs) {
                let diag = Diagnostic::error(
                    codes::NO_INFER,
                    lhs.span.to(rhs.span),
                    format!("推断不出空 list 的元素类型：`{symbol}` 两边都是 `[]`"),
                )
                .with_help("给一边写类型注解，或让类型来自参数 / 返回类型");
                self.diagnostics.push(diag);
                return (Type::Error, Type::Error);
            }
        }

        if lhs_checkable && (!rhs_checkable || (lhs_needs && !rhs_needs)) {
            let rt = self.infer(rhs);
            let lt = self.checkable_against(lhs, &rt);
            (lt, rt)
        } else if rhs_checkable {
            let lt = self.infer(lhs);
            let rt = self.checkable_against(rhs, &lt);
            (lt, rt)
        } else {
            (self.infer(lhs), self.infer(rhs))
        }
    }

    /// 可检查表达式按另一边的已知类型检查。若表达式本身已经报错，返回 Error，
    /// 让二元运算符不再级联一次类型不同或函数比较诊断。
    fn checkable_against(&mut self, expr: &Expr, other: &Type) -> Type {
        if is_empty_list(expr) {
            return self.empty_list_against(expr, other);
        }
        if *other == Type::Error {
            return Type::Error;
        }
        let diagnostics = self.diagnostics.len();
        self.check(expr, other);
        if self.diagnostics.len() == diagnostics {
            other.clone()
        } else {
            Type::Error
        }
    }

    /// 空 list 字面量的另一边必须是 list，空 list 按它的元素类型检查。
    fn empty_list_against(&mut self, empty: &Expr, other: &Type) -> Type {
        match other {
            Type::List(_) => {
                self.check(empty, other);
                other.clone()
            }
            Type::Error => Type::Error,
            _ => {
                self.error(
                    codes::TYPE_MISMATCH,
                    empty.span,
                    format!("空 list 只能与另一个 list 比较 / 连接，另一边是 `{other}`"),
                );
                Type::Error
            }
        }
    }

    /// 调用：顶层函数的直接调用与函数值的间接调用用同一套参数检查；区别只在 lower
    /// 发 `Call` 还是 `CallIndirect`。被调函数的效应并进当前函数体。
    fn call(&mut self, span: Span, callee: &Expr, args: &[Expr]) -> Type {
        // `r.f(...)`：f 是记录的函数字段时按字段类型调用（字段访问是 UFCS 三级解析的
        // 第 1 级）；字段不存在或非记录时是方法调用（UFCS / `with` 等内建方法），M6 才支持。
        if let ExprKind::Member { obj, name } = &callee.kind {
            let obj_ty = self.infer(obj);
            return match &obj_ty {
                Type::Record(fields) => match fields.iter().find(|(n, _)| n == &name.name) {
                    Some((_, t)) => {
                        let field_ty = t.clone();
                        self.apply_fn(callee.span, None, field_ty, args, span)
                    }
                    None => {
                        self.unsupported(
                            name.span,
                            format!(
                                "方法调用 `{}.{}`（UFCS 与 `with` 等内建方法尚未支持）",
                                obj_ty, name.name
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
        let Type::Fn {
            params,
            ret,
            effect,
        } = callee_ty
        else {
            if callee_ty != Type::Error {
                self.error(
                    codes::NOT_CALLABLE,
                    callee_span,
                    format!("`{callee_ty}` 不是函数，不能调用"),
                );
            }
            return Type::Error;
        };
        if args.len() != params.len() {
            let args_span = args
                .first()
                .map_or(span, |a| a.span)
                .to(args.last().map_or(span, |a| a.span));
            let what = match &direct_name {
                Some(name) => format!("函数 `{name}`"),
                None => "函数值".to_string(),
            };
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
            let what = match &direct_name {
                Some(name) => format!("调用了可能中止的 `~>` 函数 `{name}`"),
                None => "调用了可能中止的 `~>` 函数值".to_string(),
            };
            self.aborting(span, what);
        }
        if effect.world {
            self.effect.world = true;
        }
        *ret
    }

    /// 内建函数：类型按实参确定（没有类型变量机制，这里逐个写死）。
    /// `expected` 是结果期望类型，用于把 `[]` / `None` 这类需要上下文的实参补全。
    fn builtin_call(
        &mut self,
        builtin: Builtin,
        _name_span: Span,
        args: &[Expr],
        span: Span,
        expected: Option<&Type>,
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
                if let Some(t @ Type::List(_)) = expected {
                    if is_checkable(&args[0]) && needs_context(&args[0]) {
                        return self.checkable_against(&args[0], t);
                    }
                }
                let t = self.infer(&args[0]);
                match t {
                    Type::List(_) | Type::Error => t,
                    other => {
                        self.error(
                            codes::TYPE_MISMATCH,
                            args[0].span,
                            format!("`reverse` 需要 list，得到 `{other}`"),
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
                // 期望 `Option T` 且实参需要上下文（`[]`）时，实参按 `[T]` 检查。
                if let Some(Type::Sum(s)) = expected {
                    if s.id == SumId::Option
                        && s.args.len() == 1
                        && is_checkable(&args[0])
                        && needs_context(&args[0])
                    {
                        self.check(&args[0], &Type::List(Box::new(s.args[0].clone())));
                        return expected.unwrap().clone();
                    }
                }
                let t = if builtin == Builtin::Get {
                    self.container_arg(&args[0], name)
                } else {
                    let t = self.infer(&args[0]);
                    if !matches!(t, Type::List(_) | Type::Error) {
                        self.error(
                            codes::TYPE_MISMATCH,
                            args[0].span,
                            format!("`{name}` 需要 list，得到 `{t}`（String 请用 `get`）"),
                        );
                        return Type::Error;
                    }
                    t
                };
                match t {
                    Type::List(elem) => Type::sum(SumId::Option, "Option", vec![*elem]),
                    Type::Str => Type::sum(SumId::Option, "Option", vec![Type::Char]),
                    _ => Type::Error,
                }
            }
            Builtin::Sum | Builtin::Min | Builtin::Max => {
                let t = self.infer(&args[0]);
                self.expect_type(
                    &t,
                    &Type::List(Box::new(Type::Int)),
                    args[0].span,
                    format!("`{name}` 的参数").as_str(),
                );
                match t {
                    Type::List(_) if builtin == Builtin::Sum => Type::Int,
                    Type::List(_) => Type::sum(SumId::Option, "Option", vec![Type::Int]),
                    _ => Type::Error,
                }
            }
            Builtin::Contains => {
                let t = self.infer(&args[0]);
                let elem = match t {
                    Type::List(elem) => *elem,
                    Type::Error => {
                        self.infer(&args[1]);
                        return Type::Error;
                    }
                    other => {
                        self.error(
                            codes::TYPE_MISMATCH,
                            args[0].span,
                            format!(
                                "`contains` 需要 list，得到 `{other}`（String 的子串查找是 `has`）"
                            ),
                        );
                        self.infer(&args[1]);
                        return Type::Error;
                    }
                };
                self.check(&args[1], &elem);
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
        match t {
            Type::List(_) | Type::Str | Type::Error => t,
            other => {
                self.error(
                    codes::TYPE_MISMATCH,
                    arg.span,
                    format!("`{name}` 需要 list 或 String，得到 `{other}`"),
                );
                Type::Error
            }
        }
    }

    /// list 字面量的推断位：空 list 推不出元素类型（E3007），非空要求元素类型一致。
    fn infer_list(&mut self, span: Span, elems: &[Expr]) -> Type {
        let Some((first, rest)) = elems.split_first() else {
            let diag = Diagnostic::error(codes::NO_INFER, span, "推断不出空 list `[]` 的元素类型")
                .with_help("给绑定写类型注解（`xs: [Int] = []`），或让类型来自参数 / 返回类型");
            self.diagnostics.push(diag);
            return Type::Error;
        };
        let first_ty = self.infer(first);
        for e in rest {
            // 需要上下文的元素（空 list、`None`、lambda……）按第一个元素的类型检查
            //（`[[1], []]`、`[Some 1, None]` 与检查位同理）。
            if is_checkable(e)
                && needs_context(e)
                && matches!(first_ty, Type::List(_) | Type::Sum(_))
            {
                self.check(e, &first_ty);
                continue;
            }
            let t = self.infer(e);
            if t != Type::Error && first_ty != Type::Error && t != first_ty {
                self.error(
                    codes::TYPE_MISMATCH,
                    e.span,
                    format!("list 元素类型不同：第一个是 `{first_ty}`，这个是 `{t}`"),
                );
            }
        }
        if first_ty == Type::Error {
            Type::Error
        } else {
            Type::List(Box::new(first_ty))
        }
    }

    /// list 字面量的检查位：期望是 list 时元素逐个按元素类型检查（嵌套空 list 由此确定）；
    /// 期望不是 list 时退回推断再比对。
    fn check_list(&mut self, span: Span, elems: &[Expr], expected: &Type) {
        match expected {
            Type::List(elem) => {
                for e in elems {
                    self.check(e, elem);
                }
            }
            Type::Error => {
                for e in elems {
                    self.infer(e);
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
                    self.error(
                        codes::TYPE_MISMATCH,
                        span,
                        format!(
                            "元组字面量有 {} 个元素，期望 `{expected}`（{} 个）",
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
            Type::Error => {
                for e in elems {
                    self.infer(e);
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
                for (name, _) in expected_fields {
                    if !fields.iter().any(|f| f.name.name == *name) {
                        self.error(
                            codes::TYPE_MISMATCH,
                            span,
                            format!("记录缺少字段 `{name}`（期望 `{expected}`）"),
                        );
                    }
                }
                for f in fields {
                    match expected_fields.iter().find(|(n, _)| n == &f.name.name) {
                        Some((_, t)) => self.check(&f.value, t),
                        None => self.error(
                            codes::TYPE_MISMATCH,
                            f.name.span,
                            format!("记录没有字段 `{}`（期望 `{expected}`）", f.name.name),
                        ),
                    }
                }
            }
            Type::Error => {
                for f in fields {
                    self.infer(&f.value);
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
    /// 检查位每个分支体按期望类型检查；推断位要求各分支类型一致。
    fn check_case(&mut self, span: Span, case: &CaseExpr, expected: Option<&Type>) -> Type {
        let scrutinee = case.scrutinee.as_ref().map(|s| self.infer(s));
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
        let mut branch_types = Vec::with_capacity(case.branches.len());
        let mut rows: Vec<(bool, &Pattern)> = Vec::with_capacity(case.branches.len());
        let mut patterns_ok = true;
        for branch in &case.branches {
            patterns_ok &= self.check_pattern(&branch.pattern, scrutinee.as_ref());
            if let Some(guard) = &branch.guard {
                let t = self.infer(guard);
                self.expect_type(&t, &Type::Bool, guard.span, "case 守卫");
            }
            let body_ty = match expected {
                Some(t) => {
                    self.block(&branch.body, Some(t));
                    t.clone()
                }
                None => self.block(&branch.body, None),
            };
            branch_types.push(body_ty);
            rows.push((branch.guard.is_some(), &branch.pattern));
        }
        // 穷尽性：没有守卫的分支必须覆盖被匹配值的全部构造器 / 字面量空间。
        // 模式本身有错时不再分析（已报的原因足够，避免级联出“不穷尽”）。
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
                if !self.unify(&prev, t) {
                    let prev = self.resolved(&prev);
                    let t = self.resolved(t);
                    let diag = Diagnostic::error(codes::BRANCH_MISMATCH, span, "case 分支类型不同")
                        .with_label(case.branches[j].body.span, format!("这个分支是 `{prev}`"))
                        .with_label(case.branches[i].body.span, format!("这个分支是 `{t}`"));
                    self.diagnostics.push(diag);
                    return Type::Error;
                }
            } else {
                agreed = Some((i, t.clone()));
            }
        }
        match agreed {
            Some((_, t)) => t,
            // 全部分支都是 abort（或没有分支）：不返回。
            None if !branch_types.is_empty() => Type::Abort,
            None => Type::Error,
        }
    }

    /// 模式的类型规则：字面量对被匹配值的类型、构造器属于被匹配值的和类型、字段名与
    /// 字段数、元组元数；绑定拿到对应的类型。返回 `false` 表示模式本身有错（穷尽性分析
    /// 把它当通配，避免级联）。
    fn check_pattern(&mut self, pattern: &Pattern, ty: Option<&Type>) -> bool {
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
                    if *t != want && *t != Type::Error {
                        self.error(
                            codes::TYPE_MISMATCH,
                            pattern.span,
                            format!(
                                "字面量模式 `{}` 需要 `{want}`，被匹配值是 `{t}`",
                                lit_text(lit)
                            ),
                        );
                    }
                }
                true
            }
            PatternKind::Tuple(elems) => match ty {
                Some(Type::Tuple(types)) => {
                    if elems.len() != types.len() {
                        self.error(
                            codes::TYPE_MISMATCH,
                            pattern.span,
                            format!(
                                "元组模式有 {} 个元素，被匹配值是 `{}`（{} 个）",
                                elems.len(),
                                Type::Tuple(types.clone()),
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
                    self.error(
                        codes::TYPE_MISMATCH,
                        pattern.span,
                        format!("元组模式要匹配元组，被匹配值是 `{other}`"),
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
            },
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
        let Type::Sum(sum) = ty else {
            if *ty != Type::Error {
                self.error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!("构造器 `{name}` 属于类型 `{owner}`，但被匹配值是 `{ty}`，不是和类型"),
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
            self.error(
                codes::TYPE_MISMATCH,
                span,
                format!("构造器 `{name}` 属于类型 `{owner}`，但被匹配值是 `{ty}`"),
            );
            return false;
        }
        let arg_types = self.ctor_arg_types(ctor, sum);
        let fields = self.ctor_fields(ctor);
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
                self.error(
                    codes::ARITY,
                    span,
                    format!(
                        "构造器 `{name}` 带一个载荷（类型 `{}`），模式要写 `{name} _`（`_` 丢弃载荷）",
                        arg_types[0]
                    ),
                );
                return false;
            }
            if let Some(declared) = &fields {
                self.error(
                    codes::ARITY,
                    span,
                    format!(
                        "构造器 `{name}` 带记录载荷 `{}`，模式要写字段 `{name} {{…}}，或用 `{name} _` 整体丢弃",
                        Type::Record(declared.clone())
                    ),
                );
                return false;
            }
            return true;
        }
        let Some(declared) = fields else {
            self.error(
                codes::TYPE_MISMATCH,
                span,
                format!(
                    "构造器 `{name}` 的载荷是一个位置参数（类型 `{}`），不是记录：模式写 `{name} r`，不能用 `{{…}}` 记录模式",
                    arg_types.first().cloned().unwrap_or(Type::Error)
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
                        self.error(
                            codes::TYPE_MISMATCH,
                            name.span,
                            format!(
                                "构造器 `{}` 没有字段 `{}`（未知字段；它的字段是 {}）",
                                name.name,
                                name.name,
                                declared
                                    .iter()
                                    .map(|(n, _)| format!("`{n}`"))
                                    .collect::<Vec<_>>()
                                    .join("、")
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

    fn ctor_owner_name(&self, ctor: CtorId) -> String {
        match self.ctor(ctor).owner {
            TypeOwner::Option => "Option a".to_string(),
            TypeOwner::Result => "Result a e".to_string(),
            TypeOwner::IntErr => "IntErr".to_string(),
            TypeOwner::User(def) => self.decls[def.0].name.name.clone(),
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
        let mut diag = Diagnostic::error(
            codes::NON_EXHAUSTIVE,
            span,
            format!("`case` 分支不穷尽：没有覆盖 `{shown}`"),
        );
        if infinite {
            diag = diag.with_help(format!(
                "`{ty}` 的值无限多，字面量分支之后要有 `_` 或绑定模式收尾"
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
            None => match self.type_heads(ty0) {
                Some(heads) if heads.is_empty() => Some(v.iter().map(|p| p.to_pattern()).collect()),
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
                None => {
                    // 无限类型：字面量分支覆盖不了全部，只有首列是通配 / 绑定的行才继续往下比。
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
            },
        }
    }

    /// 一个类型的全部“构造器”与它们的载荷类型：和类型的变体、Bool 的 True / False、
    /// `()`、元组。无限类型（Int / String / Char / list / record / 函数）返回 `None`。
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
                let Some(declared) = self.ctor_fields(ctor) else {
                    let subs = c.args.iter().map(Pat::Ast).collect();
                    return Some((head, subs));
                };
                let mut subs: Vec<Pat> = vec![Pat::Wild; declared.len()];
                if let Some(arg) = c.args.first() {
                    subs[0] = Pat::Ast(arg);
                }
                for (i, field) in c.fields.iter().enumerate() {
                    let position = match &field.name {
                        Some(name) => declared.iter().position(|(n, _)| n == &name.name)?,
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
                match self.ctor_fields(*ctor) {
                    Some(declared) => {
                        pattern.fields = declared
                            .iter()
                            .zip(subs)
                            .filter(|(_, p)| !matches!(p.kind, PatternKind::Wild))
                            .map(|((name, _), p)| PatternField {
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

    fn expect_type(&mut self, actual: &Type, expected: &Type, span: Span, what: impl AsRef<str>) {
        if *actual == Type::Error || *expected == Type::Error || actual == expected {
            return;
        }
        // `abort(…)` 不返回：可以出现在任何类型的位置。
        if *actual == Type::Abort {
            return;
        }
        // 函数类型的效应是子类型（types.eko）：纯函数值可以给 `~>` 的参数位，反过来不行。
        if let (
            Type::Fn {
                params: ap,
                ret: ar,
                effect: ae,
            },
            Type::Fn {
                params: ep,
                ret: er,
                effect: ee,
            },
        ) = (actual, expected)
        {
            if ap == ep && ar == er && ee.allows(*ae) {
                return;
            }
        }
        self.error(
            codes::TYPE_MISMATCH,
            span,
            format!("{}需要 `{expected}`，得到 `{actual}`", what.as_ref()),
        );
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

/// 空 list 字面量 `[]`（括号不形成节点，`( [])` 也是它）。
fn is_empty_list(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::List(elems) if elems.is_empty())
}

/// 可按已知类型检查的表达式。其它二元运算不在这里改变推断 / 检查方向。
fn is_checkable(e: &Expr) -> bool {
    matches!(
        &e.kind,
        ExprKind::List(_)
            | ExprKind::Tuple(_)
            | ExprKind::Record(_)
            | ExprKind::Lambda { .. }
            | ExprKind::If { .. }
            | ExprKind::Block(_)
            | ExprKind::Case(_)
            | ExprKind::Binary {
                op: BinaryOp::Concat,
                ..
            }
            | ExprKind::Var(Var::Ctor(_))
    ) || matches!(&e.kind, ExprKind::Call { callee, .. } if matches!(callee.kind, ExprKind::Var(Var::Ctor(_))))
}

/// 仅做保守的语法判断：推断位需要外部类型的表达式，以及结果类型依赖这些表达式的
/// 容器、`++`、if / 块。块只有最后一个表达式决定结果类型，let 的注解已提供上下文。
fn needs_context(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::List(elems) => elems.is_empty() || elems.iter().any(needs_context),
        ExprKind::Tuple(elems) => elems.iter().any(needs_context),
        ExprKind::Record(fields) => fields.iter().any(|f| needs_context(&f.value)),
        ExprKind::Lambda { .. } => true,
        ExprKind::Binary {
            op: BinaryOp::Concat,
            lhs,
            rhs,
        } => needs_context(lhs) || needs_context(rhs),
        ExprKind::If { then, else_, .. } => {
            block_needs_context(then) || else_.as_ref().is_some_and(block_needs_context)
        }
        ExprKind::Block(block) => block_needs_context(block),
        ExprKind::Case(case) => case.branches.iter().any(|b| block_needs_context(&b.body)),
        // `None` 的 `Option T`、`Ok` / `Err` 的另一半类型参数要由期望类型给出。
        ExprKind::Var(Var::Ctor(ctor)) => *ctor == builtin_ctor::NONE,
        ExprKind::Call { callee, args } => {
            matches!(callee.kind, ExprKind::Var(Var::Ctor(ctor)) if ctor == builtin_ctor::OK || ctor == builtin_ctor::ERR)
                && args.iter().all(|a| !needs_context(a))
        }
        _ => false,
    }
}

fn block_needs_context(block: &Block) -> bool {
    match block.items.last() {
        Some(BlockItem::Expr(expr)) => needs_context(expr),
        _ => false,
    }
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
            ("f: (o: Option a) -> Int = 1\n", "E3002"),
            ("f: (o: Tree Int) -> Int = 1\n", "泛型"),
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
            // lambda 缺乏期望类型：推断位明确拒绝（E3006），不猜类型
            ("f: () -> Int = if True: (x): x else: 1\n", "E3006"),
            ("f: () -> Int = ((x): x)(1)\n", "E3006"),
            ("f: () -> Int = if ((x): x)(1) > 0: 1 else: 2\n", "E3006"),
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
            // `(x)` 是类型位：x 未绑定（types.eko：`f: (x) -> Int = x + 1` 是错误）
            ("f: (x) -> Int = x\n", "E3002"),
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

        // `f: (x) -> Int = x`：x 同时是未定义名字（E2002）与未知类型（E3002）
        let diags = full_check("f: (x) -> Int = x\n");
        assert!(
            diags.iter().any(|d| d.code == "E2002") && diags.iter().any(|d| d.code == "E3002"),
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
}
