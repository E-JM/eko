//! 调用与 UFCS 解析：记录字段优先，其次方法（沿上行图 BFS），再是局部 / 顶层自由函数与内建。

mod builtins;

pub(in crate::check) use builtins::builtin_name;
use builtins::type_has_error;

use super::*;
use crate::resolve::{builtin_fn, MethodOwner};

impl Checker<'_> {
    /// 调用：顶层函数的直接调用与函数值的间接调用用同一套参数检查；区别只在 lower
    /// 发 `Call` 还是 `CallIndirect`。被调函数的效应并进当前函数体。被调方的类型还是
    /// 推断变量时，按实参个数把它定成函数类型。
    pub(super) fn call(
        &mut self,
        span: Span,
        callee: &Expr,
        args: &[Expr],
        expected: Option<&Type>,
    ) -> Type {
        // UFCS 第 1 级：记录（含 record newtype）的函数字段优先。
        if let ExprKind::Member { obj, name } = &callee.kind {
            let obj_ty = self.infer(obj);
            let obj_ty = self.infer.resolve(&obj_ty);
            let record_ty = self.erase_newtypes(&obj_ty);
            if let Type::Record(fields) = &record_ty {
                if let Some((_, field_ty)) = fields.iter().find(|(n, _)| n == &name.name) {
                    let field_ty = field_ty.clone();
                    return self.apply_fn(callee.span, None, field_ty, args, span, expected, None);
                }
            }
            return self.ufcs_call(obj, name, &obj_ty, args, callee.span, span, expected);
        }
        let direct_name = match callee.kind {
            ExprKind::Var(Var::Top(def)) if matches!(self.decls[def.0].kind, DeclKind::Func(_)) => {
                Some(self.decls[def.0].name.name.clone())
            }
            _ => None,
        };
        let callee_ty = self.infer(callee);
        self.apply_fn(
            callee.span,
            direct_name,
            callee_ty,
            args,
            span,
            expected,
            None,
        )
    }

    fn receiver_method_owner(ty: &Type) -> Option<MethodOwner> {
        match ty {
            Type::Int => Some(MethodOwner::Int),
            Type::Bool => Some(MethodOwner::Bool),
            Type::Str => Some(MethodOwner::String),
            Type::Char => Some(MethodOwner::Char),
            Type::Capability(capability) => Some(MethodOwner::Capability(*capability)),
            Type::Sum(sum) => Some(MethodOwner::Type(match sum.id {
                SumId::Option => TypeOwner::Option,
                SumId::Result => TypeOwner::Result,
                SumId::IntErr => TypeOwner::IntErr,
                SumId::FsErr => TypeOwner::FsErr,
                SumId::User(def) => TypeOwner::User(def),
            })),
            Type::Newtype(newtype) => Some(MethodOwner::Type(TypeOwner::User(newtype.id))),
            _ => None,
        }
    }

    /// UFCS 专用的直接上行：普通图边之外，类型变量还能沿已收集的上界找 owner。
    fn ufcs_supertypes(&self, ty: &Type) -> Vec<Type> {
        let mut out = self.direct_supertypes(ty);
        match ty {
            Type::Rigid(r) => out.extend(
                self.rigid_bounds
                    .get(&r.id)
                    .into_iter()
                    .flatten()
                    .filter(|b| b.kind == BoundKind::Upper)
                    .map(|b| b.ty.clone()),
            ),
            Type::Var(v) => out.extend(
                self.infer
                    .info(*v)
                    .bounds
                    .iter()
                    .filter(|b| b.kind == BoundKind::Upper)
                    .map(|b| b.ty.clone()),
            ),
            _ => {}
        }
        out
    }

    /// 按 BFS 深度找 `Type.name`；只在第一个有命中的深度返回候选。
    fn method_candidates(&self, receiver: &Type, name: &str) -> Vec<DefId> {
        let mut level = vec![self.infer.resolve(receiver)];
        let mut seen = Vec::new();
        loop {
            let mut candidates = Vec::new();
            let mut next = Vec::new();
            for ty in level {
                if seen.contains(&ty) {
                    continue;
                }
                seen.push(ty.clone());
                if let Some(owner) = Self::receiver_method_owner(&ty) {
                    if let Some(def) = self.resolution.methods.get(&(owner, name.to_string())) {
                        candidates.push(*def);
                    }
                }
                next.extend(
                    self.ufcs_supertypes(&ty)
                        .into_iter()
                        .map(|t| self.infer.resolve(&t)),
                );
            }
            candidates.sort_by_key(|def| def.0);
            candidates.dedup();
            if !candidates.is_empty() {
                return candidates;
            }
            next.retain(|ty| !seen.contains(ty));
            next.dedup();
            if next.is_empty() {
                return Vec::new();
            }
            level = next;
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn ufcs_call(
        &mut self,
        obj: &Expr,
        name: &Ident,
        obj_ty: &Type,
        args: &[Expr],
        callee_span: Span,
        span: Span,
        expected: Option<&Type>,
    ) -> Type {
        if obj_ty == &Type::Error {
            for arg in args {
                self.infer(arg);
            }
            return Type::Error;
        }
        let candidates = self.method_candidates(obj_ty, &name.name);
        if candidates.len() > 1 {
            let candidate_names = candidates
                .iter()
                .map(|def| {
                    let DeclKind::Func(f) = &self.decls[def.0].kind else {
                        return String::new();
                    };
                    format!(
                        "{}.{}",
                        f.owner.as_ref().map_or("", |o| o.name.as_str()),
                        self.decls[def.0].name.name
                    )
                })
                .collect::<Vec<_>>();
            let names = candidate_names.join("、");
            self.diagnostics.push(
                Diagnostic::error(
                    codes::TYPE_MISMATCH,
                    name.span,
                    format!("方法 `{}` 在同一上行深度有多个候选：{names}", name.name),
                )
                .with_help(format!(
                    "写显式限定调用，例如 `{}(接收者, …)`",
                    candidate_names.first().cloned().unwrap_or_default()
                )),
            );
            for arg in args {
                self.infer(arg);
            }
            return Type::Error;
        }
        if let Some(def) = candidates.first().copied() {
            let owner = match &self.decls[def.0].kind {
                DeclKind::Func(f) => f
                    .owner
                    .as_ref()
                    .map(|owner| owner.name.clone())
                    .unwrap_or_default(),
                _ => String::new(),
            };
            let method_name = format!("方法 `{owner}.{}`", name.name);
            // 若同作用域自由函数能直接吃原接收者，方法候选会遮蔽它；警告但不阻止。
            if let Some(free) = match self.resolution.top_for(self.current, &name.name) {
                NameLookup::Found(free) => Some(free),
                _ => None,
            } {
                let free_ty = self.infer.resolve(&self.sigs[free.0]);
                let accepts = free_ty
                    .as_fn()
                    .and_then(|(params, _, _)| params.first())
                    .is_some_and(|param| self.is_subtype(obj_ty, param));
                if accepts {
                    self.warning(
                        codes::UFCS_SHADOW,
                        name.span,
                        format!(
                            "`{}()` 走了方法候选，作用域里的自由函数 `{}` 被遮蔽",
                            name.name, name.name
                        ),
                    );
                }
            }
            self.hints
                .targets
                .insert(callee_span, CallTarget::Method(def));
            let callee_ty = self.top_ref(def, callee_span);
            let all_args = std::iter::once(obj.clone())
                .chain(args.iter().cloned())
                .collect::<Vec<_>>();
            return self.apply_fn(
                callee_span,
                Some(method_name),
                callee_ty,
                &all_args,
                span,
                expected,
                Some(obj_ty),
            );
        }

        // 第 3 级：局部函数值 > 顶层自由函数 > 内建，接收者成为第一个实参。
        if let Some(local) = self.resolution.ufcs_locals.get(&callee_span).copied() {
            self.hints
                .targets
                .insert(callee_span, CallTarget::Local(local));
            let callee_ty = self.local_ref(local, callee_span);
            let all_args = std::iter::once(obj.clone())
                .chain(args.iter().cloned())
                .collect::<Vec<_>>();
            return self.apply_fn(
                callee_span,
                Some(format!("局部函数 `{}`", name.name)),
                callee_ty,
                &all_args,
                span,
                expected,
                Some(obj_ty),
            );
        }
        match self.resolution.top_for(self.current, &name.name) {
            NameLookup::Found(def) => {
                if matches!(self.decls[def.0].kind, DeclKind::Func(_)) {
                    self.hints
                        .targets
                        .insert(callee_span, CallTarget::Free(def));
                    let callee_ty = self.top_ref(def, callee_span);
                    let all_args = std::iter::once(obj.clone())
                        .chain(args.iter().cloned())
                        .collect::<Vec<_>>();
                    return self.apply_fn(
                        callee_span,
                        Some(format!("函数 `{}`", name.name)),
                        callee_ty,
                        &all_args,
                        span,
                        expected,
                        Some(obj_ty),
                    );
                }
            }
            NameLookup::Ambiguous(candidates) => {
                let candidates = candidates
                    .into_iter()
                    .map(|(module, _)| (module, self.resolution.module_name(module).to_string()))
                    .collect::<Vec<_>>();
                let diagnostic =
                    self.resolution
                        .ambiguous_diagnostic(name.span, &name.name, &candidates);
                self.diagnostics.push(diagnostic);
                return Type::Error;
            }
            NameLookup::Missing => {}
        }
        let builtin = if name.name == "or"
            && matches!(
                self.erase_newtypes(obj_ty),
                Type::Sum(SumType {
                    id: SumId::Result,
                    ..
                })
            ) {
            Some(Builtin::ResultOr)
        } else {
            builtin_fn(&name.name)
        };
        if let Some(builtin) = builtin {
            self.hints
                .targets
                .insert(callee_span, CallTarget::Builtin(builtin));
            let all_args = std::iter::once(obj.clone())
                .chain(args.iter().cloned())
                .collect::<Vec<_>>();
            return self.builtin_call(builtin, name.span, &all_args, span, expected, Some(obj_ty));
        }
        let shown = self.show(obj_ty);
        self.error(
            codes::UNDEFINED_NAME,
            name.span,
            format!(
                "类型 `{shown}` 的上行闭包里没有方法 `{0}`，作用域里也没有自由函数 `{0}`",
                name.name
            ),
        );
        for arg in args {
            self.infer(arg);
        }
        Type::Error
    }

    /// 被调值已求出类型后的统一实参检查。
    #[allow(clippy::too_many_arguments)]
    fn apply_fn(
        &mut self,
        callee_span: Span,
        direct_name: Option<String>,
        callee_ty: Type,
        args: &[Expr],
        span: Span,
        expected: Option<&Type>,
        known_first_arg: Option<&Type>,
    ) -> Type {
        let diagnostics_before = self.diagnostics.len();
        let callee_ty = self.infer.resolve(&callee_ty);
        let what = match &direct_name {
            Some(name) => format!("函数 `{name}`"),
            None => "函数值".to_string(),
        };
        let mut inferred_callee_effect = None;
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
                let effect_var = self.infer.fresh_effect(callee_span, false);
                inferred_callee_effect = Some(effect_var);
                let effect = Effect {
                    world: false,
                    abort: false,
                    variable: Some(effect_var),
                };
                let f = Type::fn_(params, ret, effect);
                self.quiet_unify(&Type::Var(*v), &f);
                f
            }
            _ => callee_ty,
        };
        let callee_ty = self.erase_newtypes(&callee_ty);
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
        let invalid_signature = params.iter().any(type_has_error) || type_has_error(&ret);
        // 实例化顺序：期望返回类型先定，再非 lambda 实参，最后 lambda。
        if let Some(expected) = expected {
            self.pin_expected_vars(&ret, expected);
        }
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
        for (index, (arg, param_ty)) in args.iter().zip(&params).enumerate() {
            if !matches!(arg.kind, ExprKind::Lambda { .. }) {
                if index == 0 {
                    if let Some(actual) = known_first_arg {
                        self.expect_type(actual, param_ty, arg.span, "UFCS 接收者");
                        continue;
                    }
                }
                self.check(arg, param_ty);
            }
        }
        for (index, (arg, param_ty)) in args.iter().zip(&params).enumerate() {
            if matches!(arg.kind, ExprKind::Lambda { .. }) {
                if index == 0 {
                    if let Some(actual) = known_first_arg {
                        self.expect_type(actual, param_ty, arg.span, "UFCS 接收者");
                        continue;
                    }
                }
                self.check(arg, param_ty);
            }
        }
        // 多出来的实参没有参数类型可对，但里面的错误（未定义、类型不符）仍要报。
        for (index, extra) in args.iter().enumerate().skip(params.len()) {
            if !(known_first_arg.is_some() && index == 0) {
                self.infer(extra);
            }
        }
        let arguments_failed = invalid_signature
            || self.diagnostics[diagnostics_before..]
                .iter()
                .any(Diagnostic::is_error);
        if !arguments_failed {
            // 所有实参都已检查。pure 下界在累积期间不关闭槽；到调用边界仍完全
            // 未受约束的 flexible 槽才规范化为 pure，且只处理当前调用的实例。
            for var in self.infer.free_effects(&callee_ty) {
                if Some(var) == inferred_callee_effect {
                    // 这个槽来自 Type::Var callee，已经合入环境里的函数参数类型，
                    // 不是当前调用的私有实例；关闭它会让推断 lambda 丢失效应。
                    continue;
                }
                let raw = Effect {
                    world: false,
                    abort: false,
                    variable: Some(var),
                };
                let resolved = self.infer.resolve_effect(raw);
                if resolved.variable == Some(var)
                    && self.infer.effect_is_flexible(var)
                    && !resolved.world
                    && !resolved.abort
                {
                    self.infer.unify_effects(raw, Effect::PURE);
                }
            }
        }
        // 实参检查已经把共享 `?` 的各实参效应取并；这里先替换，再传播调用效应。
        let effect = self.infer.resolve_effect(effect);
        let arrow = effect.arrow().unwrap_or(ArrowKind::WORLD_ABORT);
        if effect.abort {
            let site = match &direct_name {
                Some(name) => format!("调用了可能中止的 `{arrow}` 函数 `{name}`"),
                None => format!("调用了可能中止的 `{arrow}` 函数值"),
            };
            self.aborting(span, site);
        }
        if effect.world {
            let site = match &direct_name {
                Some(name) => format!("调用了碰世界的 `{arrow}` 函数 `{name}`"),
                None => format!("调用了碰世界的 `{arrow}` 函数值"),
            };
            self.worldly(span, site);
        }
        if effect.variable.is_some() && !arguments_failed {
            self.union_current_effect(effect, span);
        }
        if arguments_failed {
            Type::Error
        } else {
            self.infer.resolve(&ret)
        }
    }
}
