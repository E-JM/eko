//! 子类型与方差：用户类型方差推断、函数值内容判定、newtype 表示边擦除，以及检查位的上行比对。

use super::*;

impl Checker<'_> {
    /// 类型是否递归含函数，或是否含有无法证明不是函数的类型变量。用户和类型的载荷
    /// 在声明表而不只在 `SumType.args` 中，必须沿声明展开；递归和类型用 visiting 防止
    /// 无限展开，类型参数按 `args` 替换。
    pub(super) fn type_fn_content(&self, ty: &Type) -> FnContent {
        fn visit(checker: &Checker, ty: &Type, visiting: &mut Vec<DefId>) -> FnContent {
            match ty {
                Type::Fn { .. } => FnContent::Function,
                Type::Capability(_) => FnContent::Capability,
                Type::Var(_) => FnContent::Unknown,
                Type::Rigid(r) => {
                    let upper = checker
                        .rigid_bounds
                        .get(&r.id)
                        .into_iter()
                        .flatten()
                        .filter(|b| b.kind == BoundKind::Upper)
                        .cloned()
                        .collect::<Vec<_>>();
                    if upper.is_empty() {
                        FnContent::Unknown
                    } else {
                        upper.iter().fold(FnContent::Data, |out, bound| {
                            out.join(visit(checker, &bound.ty, visiting))
                        })
                    }
                }
                Type::List(elem) => visit(checker, elem, visiting),
                Type::Tuple(elems) => elems.iter().fold(FnContent::Data, |out, t| {
                    out.join(visit(checker, t, visiting))
                }),
                Type::Record(fields) => fields.iter().fold(FnContent::Data, |out, (_, t)| {
                    out.join(visit(checker, t, visiting))
                }),
                Type::Newtype(newtype) => {
                    let mut out = newtype.args.iter().fold(FnContent::Data, |out, t| {
                        out.join(visit(checker, t, visiting))
                    });
                    let def = newtype.id;
                    if visiting.contains(&def) {
                        return out;
                    }
                    visiting.push(def);
                    if let Some(repr) = checker.instantiate_newtype_repr(newtype) {
                        out = out.join(visit(checker, &repr, visiting));
                    }
                    visiting.pop();
                    out
                }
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
                    // 裸变体的值可以是子类型的任意构造器，函数载荷检查也要沿边展开。
                    if let DeclKind::Type(decl) = &checker.decls[def.0].kind {
                        for variant in &decl.variants {
                            if let Some(child) = checker.flatten_owner(def, variant) {
                                if let Some(child_ty) = checker.closed_owner_type(child) {
                                    out = out.join(visit(checker, &child_ty, visiting));
                                }
                            }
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

    /// 从用户类型的表示 / 变体载荷推断方差。普通数据位置协变，函数参数逆变；
    /// 嵌套用户类型按当前估计组合。正递归会收敛；负递归振荡时拒绝，而不是猜一个
    /// 可能绕过函数参数安全规则的答案。
    pub(super) fn infer_variances(&mut self) {
        fn occurrence(
            ty: &Type,
            target: &RigidVar,
            position: Variance,
            current: &[Vec<Variance>],
        ) -> Variance {
            match ty {
                Type::Rigid(r) if r == target => position,
                Type::Rigid(_) | Type::Var(_) => Variance::Bivariant,
                Type::List(elem) => occurrence(elem, target, position, current),
                Type::Tuple(elems) => elems.iter().fold(Variance::Bivariant, |out, ty| {
                    out.join(occurrence(ty, target, position, current))
                }),
                Type::Record(fields) => fields.iter().fold(Variance::Bivariant, |out, (_, ty)| {
                    out.join(occurrence(ty, target, position, current))
                }),
                Type::Fn { params, ret, .. } => {
                    let contra = position.compose(Variance::Contravariant);
                    let params = params.iter().fold(Variance::Bivariant, |out, ty| {
                        out.join(occurrence(ty, target, contra, current))
                    });
                    params.join(occurrence(ret, target, position, current))
                }
                Type::Sum(sum) => {
                    sum.args
                        .iter()
                        .enumerate()
                        .fold(Variance::Bivariant, |out, (i, arg)| {
                            let nested = match sum.id {
                                SumId::User(def) => current[def.0]
                                    .get(i)
                                    .copied()
                                    .unwrap_or(Variance::Invariant),
                                SumId::Option | SumId::Result => Variance::Covariant,
                                SumId::IntErr | SumId::FsErr => Variance::Invariant,
                            };
                            out.join(occurrence(arg, target, position.compose(nested), current))
                        })
                }
                Type::Newtype(newtype) => {
                    newtype
                        .args
                        .iter()
                        .enumerate()
                        .fold(Variance::Bivariant, |out, (i, arg)| {
                            let nested = current[newtype.id.0]
                                .get(i)
                                .copied()
                                .unwrap_or(Variance::Invariant);
                            out.join(occurrence(arg, target, position.compose(nested), current))
                        })
                }
                Type::Int
                | Type::Bool
                | Type::Str
                | Type::Char
                | Type::Unit
                | Type::Capability(_)
                | Type::Abort
                | Type::Error => Variance::Bivariant,
            }
        }

        let count = self.decls.len();
        let mut stable = false;
        let mut oscillating = HashSet::new();
        for round in 0..(count * 2 + 2) {
            let mut next = self.variances.clone();
            for (i, decl) in self.decls.iter().enumerate() {
                let DeclKind::Type(_) = &decl.kind else {
                    continue;
                };
                for (p, rigid) in self.type_param_rigids[i].iter().enumerate() {
                    let mut variance = Variance::Bivariant;
                    if let Some(repr) = &self.newtype_reprs[i] {
                        variance = variance.join(occurrence(
                            repr,
                            rigid,
                            Variance::Covariant,
                            &self.variances,
                        ));
                    }
                    if let Some(payloads) = &self.payload_types[i] {
                        for payload in payloads.iter().flatten() {
                            let types = payload_types(&Some(payload.clone()));
                            for ty in types {
                                variance = variance.join(occurrence(
                                    &ty,
                                    rigid,
                                    Variance::Covariant,
                                    &self.variances,
                                ));
                            }
                        }
                    }
                    next[i][p] = variance;
                }
            }
            if next == self.variances {
                stable = true;
                break;
            }
            if round > count {
                for (i, values) in next.iter().enumerate() {
                    for (p, value) in values.iter().enumerate() {
                        if Some(value) != self.variances[i].get(p) {
                            oscillating.insert((i, p));
                        }
                    }
                }
            }
            self.variances = next;
        }
        if stable {
            return;
        }
        for (i, decl) in self.decls.iter().enumerate() {
            let DeclKind::Type(ty) = &decl.kind else {
                continue;
            };
            for (p_index, p) in ty.params.iter().enumerate() {
                if !oscillating.contains(&(i, p_index)) {
                    continue;
                }
                self.begin(DefId(i));
                self.error(
                    codes::TYPE_MISMATCH,
                    p.span,
                    format!(
                        "类型 `{}` 的参数 `{}` 形成不稳定的逆变递归，无法确定安全方差；把它改到不变位置或拆开递归定义",
                        decl.name.name, p.name
                    ),
                );
                self.end();
                self.variances[i][p_index] = Variance::Invariant;
            }
        }
    }

    /// 沿 newtype 表示边擦除牌子。只展开顶层表示边，不把容器或函数内部改写掉；
    /// 循环定义由 `seen` 截断，不能让用户类型声明让检查器死循环。
    pub(super) fn erase_newtypes(&self, ty: &Type) -> Type {
        let mut current = self.infer.resolve(ty);
        let mut seen = HashSet::new();
        loop {
            let Type::Newtype(newtype) = &current else {
                return current;
            };
            if !seen.insert(newtype.id) {
                return current;
            }
            let Some(repr) = self.instantiate_newtype_repr(newtype) else {
                return current;
            };
            current = self.infer.resolve(&repr);
        }
    }

    /// 检查前先让期望类型里可确定的变量跟随实际形状；具体组件仍交给上行图，
    /// 因而 `Result<?a, IntErr>` 到 `Result<Int, AppErr>` 会先定 `?a := Int`，再查错误边。
    pub(super) fn pin_expected_vars(&mut self, actual: &Type, expected: &Type) {
        let actual = self.infer.resolve(actual);
        let expected = self.infer.resolve(expected);
        match (&actual, &expected) {
            (Type::Var(_), _) | (_, Type::Var(_)) => {
                self.quiet_unify(&actual, &expected);
            }
            (Type::List(a), Type::List(e)) => self.pin_expected_vars(a, e),
            (Type::Tuple(a), Type::Tuple(e)) => {
                for (a, e) in a.iter().zip(e) {
                    self.pin_expected_vars(a, e);
                }
            }
            (Type::Record(a), Type::Record(e)) => {
                for ((_, a), (_, e)) in a.iter().zip(e) {
                    self.pin_expected_vars(a, e);
                }
            }
            (Type::Sum(a), Type::Sum(e)) if a.id == e.id => {
                for (a, e) in a.args.iter().zip(&e.args) {
                    self.pin_expected_vars(a, e);
                }
            }
            (Type::Newtype(a), Type::Newtype(e)) if a.id == e.id => {
                for (a, e) in a.args.iter().zip(&e.args) {
                    self.pin_expected_vars(a, e);
                }
            }
            (
                Type::Fn {
                    params: ap,
                    ret: ar,
                    ..
                },
                Type::Fn {
                    params: ep,
                    ret: er,
                    ..
                },
            ) => {
                for (a, e) in ap.iter().zip(ep) {
                    self.pin_expected_vars(a, e);
                }
                self.pin_expected_vars(ar, er);
            }
            _ => {}
        }
    }

    /// 具体类型的上行：表示边取传递闭包，同一路径上再按结构应用方差。
    /// 不修改推断替换表；类型变量约束由检查位另行记录。
    pub(super) fn is_subtype(&self, actual: &Type, expected: &Type) -> bool {
        let expected = self.infer.resolve(expected);
        let mut pending = vec![self.infer.resolve(actual)];
        let mut seen = Vec::new();
        while let Some(current) = pending.pop() {
            if seen.contains(&current) {
                continue;
            }
            seen.push(current.clone());
            if self.subtype_shallow(&current, &expected) {
                return true;
            }
            pending.extend(
                self.direct_supertypes(&current)
                    .into_iter()
                    .map(|ty| self.infer.resolve(&ty)),
            );
        }
        false
    }

    /// 上行图的直接出边：newtype 的表示边，以及和类型 `| Child` 的裸变体边。
    pub(super) fn direct_supertypes(&self, ty: &Type) -> Vec<Type> {
        let mut out = Vec::new();
        if let Type::Newtype(newtype) = ty {
            if let Some(repr) = self.instantiate_newtype_repr(newtype) {
                out.push(repr);
            }
        }
        for (i, decl) in self.decls.iter().enumerate() {
            let DeclKind::Type(decl_ty) = &decl.kind else {
                continue;
            };
            if decl_ty.representation.is_some() || !decl_ty.params.is_empty() {
                continue;
            }
            let parent = self.sum_type(TypeOwner::User(DefId(i)), &decl.name.name, Vec::new());
            for variant in &decl_ty.variants {
                let Some(child) = self.flatten_owner(DefId(i), variant) else {
                    continue;
                };
                if self.closed_owner_type(child).as_ref() == Some(ty) {
                    out.push(parent.clone());
                }
            }
        }
        out
    }

    /// 不展开当前节点表示边的一层子类型判断；子组件递归调用 `is_subtype`。
    fn subtype_shallow(&self, actual: &Type, expected: &Type) -> bool {
        if actual == expected
            || matches!(actual, Type::Error | Type::Abort)
            || matches!(expected, Type::Error | Type::Abort)
        {
            return true;
        }
        match (actual, expected) {
            (Type::List(a), Type::List(b)) => self.is_subtype(a, b),
            (Type::Tuple(a), Type::Tuple(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| self.is_subtype(a, b))
            }
            (Type::Record(a), Type::Record(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .zip(b)
                        .all(|((an, a), (bn, b))| an == bn && self.is_subtype(a, b))
            }
            (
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
            ) => {
                ap.len() == ep.len()
                    && self
                        .infer
                        .resolve_effect(*ee)
                        .allows(self.infer.resolve_effect(*ae))
                    && ap.iter().zip(ep).all(|(a, e)| self.is_subtype(e, a))
                    && self.is_subtype(ar, er)
            }
            (Type::Sum(a), Type::Sum(b)) if a.id == b.id => {
                let variances: Vec<Variance> = match a.id {
                    SumId::Option | SumId::Result => {
                        vec![Variance::Covariant; a.args.len()]
                    }
                    SumId::IntErr | SumId::FsErr => Vec::new(),
                    SumId::User(def) => self.variances[def.0].clone(),
                };
                self.variant_args_subtype(&a.args, &b.args, &variances)
            }
            (Type::Newtype(a), Type::Newtype(b)) if a.id == b.id => {
                self.variant_args_subtype(&a.args, &b.args, &self.variances[a.id.0])
            }
            _ => false,
        }
    }

    fn variant_args_subtype(
        &self,
        actual: &[Type],
        expected: &[Type],
        variances: &[Variance],
    ) -> bool {
        actual.len() == expected.len()
            && actual.len() == variances.len()
            && actual
                .iter()
                .zip(expected)
                .zip(variances)
                .all(|((a, e), variance)| match variance {
                    Variance::Bivariant => true,
                    Variance::Covariant => self.is_subtype(a, e),
                    Variance::Contravariant => self.is_subtype(e, a),
                    Variance::Invariant => a == e,
                })
    }

    /// 检查位的最终比对：先查具体类型上行，再做 HM 等式合一；函数类型另允许效应子类型。
    pub(super) fn expect_type(
        &mut self,
        actual: &Type,
        expected: &Type,
        span: Span,
        what: impl AsRef<str>,
    ) {
        let expected = self.infer.resolve(expected);
        let actual = self.infer.resolve(actual);
        if matches!(expected, Type::Error | Type::Abort)
            || matches!(actual, Type::Error | Type::Abort)
            || self.mentions_poisoned(&actual)
            || self.mentions_poisoned(&expected)
        {
            return;
        }
        // `abort(…)` 不返回：可以出现在任何类型的位置。先固定期望变量，再查具体上行。
        self.pin_expected_vars(&actual, &expected);
        let actual = self.infer.resolve(&actual);
        let expected = self.infer.resolve(&expected);
        // 即使 pure 实参已经满足子类型，也必须先写入 flexible `?` 槽；否则命名函数
        // （非 lambda）会绕过累积，后续共享实参或最终调用效应就丢失了下界。
        let fn_effect_ok = match (actual.as_fn(), expected.as_fn()) {
            (Some((_, _, used)), Some((_, _, allowed))) => Some(self.effect_subtype(used, allowed)),
            _ => None,
        };
        if self.is_subtype(&actual, &expected) {
            return;
        }
        match (&actual, &expected) {
            (Type::Rigid(r), ty) if !matches!(ty, Type::Var(_) | Type::Rigid(_)) => {
                self.record_rigid_bound(r, BoundKind::Upper, ty, span);
                return;
            }
            (ty, Type::Rigid(r)) if !matches!(ty, Type::Var(_) | Type::Rigid(_)) => {
                self.record_rigid_bound(r, BoundKind::Lower, ty, span);
                return;
            }
            _ => {}
        }
        // 函数类型的效应是子类型；调用点 flexible `?` 另累积实参下界，多个回调取并。
        if let (Some((ap, ar, ae)), Some((ep, er, ee))) = (actual.as_fn(), expected.as_fn()) {
            if ap.len() == ep.len() {
                let mut ok = fn_effect_ok.unwrap_or_else(|| self.effect_subtype(ae, ee));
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
}
