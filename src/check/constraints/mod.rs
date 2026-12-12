//! 类型变量约束：定义体内收集 rigid 上 / 下界，SCC 内实例传播，并在定义处与调用点校验。

use super::*;

impl Checker<'_> {
    /// 记录一条 rigid 类型变量的上行 / 下行约束（去重后保存，供定义处与调用点校验）。
    pub(super) fn record_rigid_bound(
        &mut self,
        rigid: &RigidVar,
        kind: BoundKind,
        ty: &Type,
        span: Span,
    ) {
        let bounds = self.rigid_bounds.entry(rigid.id).or_default();
        let ty = self.infer.resolve(ty);
        if !bounds
            .iter()
            .any(|b| b.kind == kind && self.infer.resolve(&b.ty) == ty)
        {
            bounds.push(TypeBound { kind, ty, span });
        }
    }

    /// 定义处拒绝明显矛盾的 rigid 约束。单个上界不在定义处猜具体类型；
    /// 真正的实例化检查发生在调用点。
    pub(super) fn validate_rigid_bounds(&mut self, def: DefId) {
        for rigid in self.decl_rigids[def.0].clone() {
            let bounds = self
                .rigid_bounds
                .get(&rigid.id)
                .cloned()
                .unwrap_or_default();
            let upper: Vec<&TypeBound> = bounds
                .iter()
                .filter(|b| b.kind == BoundKind::Upper)
                .collect();
            let lower: Vec<&TypeBound> = bounds
                .iter()
                .filter(|b| b.kind == BoundKind::Lower)
                .collect();
            for (i, a) in upper.iter().enumerate() {
                for b in upper.iter().skip(i + 1) {
                    let at = self.infer.resolve(&a.ty);
                    let bt = self.infer.resolve(&b.ty);
                    if !self.is_subtype(&at, &bt) && !self.is_subtype(&bt, &at) {
                        let (a_show, b_show) = self.show2(&at, &bt);
                        self.error(
                            codes::TYPE_MISMATCH,
                            b.span,
                            format!(
                                "类型变量 `{}` 的上界约束矛盾：同时要求 `{a_show}` 与 `{b_show}`",
                                rigid.name
                            ),
                        );
                    }
                }
            }
            for low in &lower {
                let free = self.infer.free_vars(&low.ty);
                if !free.is_empty() {
                    let shown = self.show(&low.ty);
                    self.error(
                        codes::TYPE_MISMATCH,
                        low.span,
                        format!(
                            "类型变量 `{}` 的下界 `{shown}` 仍含未确定的类型变量；写明确返回类型或拆开多态递归",
                            rigid.name
                        ),
                    );
                    continue;
                }
                for high in &upper {
                    let lt = self.infer.resolve(&low.ty);
                    let ht = self.infer.resolve(&high.ty);
                    if !self.is_subtype(&lt, &ht) {
                        let (l, h) = self.show2(&lt, &ht);
                        self.error(
                            codes::TYPE_MISMATCH,
                            high.span,
                            format!(
                                "类型变量 `{}` 的约束矛盾：需要 `{l} <: {h}`，但这条上行不成立",
                                rigid.name
                            ),
                        );
                    }
                }
            }
        }
    }

    pub(super) fn propagate_rigid_instances(&mut self) {
        for _ in 0..=self.rigid_instances.len() {
            let before: usize = self.rigid_bounds.values().map(Vec::len).sum::<usize>()
                + self
                    .infer
                    .vars
                    .iter()
                    .map(|v| v.bounds.len())
                    .sum::<usize>();
            let instances = self.rigid_instances.clone();
            for (source, fresh) in instances {
                let bounds = self
                    .rigid_bounds
                    .get(&source.id)
                    .cloned()
                    .unwrap_or_default();
                for bound in bounds {
                    let exists = self.infer.vars[fresh.0 as usize].bounds.iter().any(|b| {
                        b.kind == bound.kind
                            && self.infer.resolve(&b.ty) == self.infer.resolve(&bound.ty)
                    });
                    if !exists {
                        self.infer.vars[fresh.0 as usize].bounds.push(bound.clone());
                    }
                    let actual = self.infer.resolve(&Type::Var(fresh));
                    if let Type::Rigid(target) = actual {
                        self.record_rigid_bound(&target, bound.kind, &bound.ty, bound.span);
                    }
                }
            }
            let after: usize = self.rigid_bounds.values().map(Vec::len).sum::<usize>()
                + self
                    .infer
                    .vars
                    .iter()
                    .map(|v| v.bounds.len())
                    .sum::<usize>();
            if after == before {
                break;
            }
        }
    }

    /// 调用点：fresh 变量合一成具体类型后，检查从方案实例化来的全部边界。
    pub(super) fn validate_instantiated_bounds(&mut self) {
        for i in 0..self.infer.vars.len() {
            let v = TVar(i as u32);
            let actual = self.infer.resolve(&Type::Var(v));
            if let Type::Rigid(rigid) = &actual {
                let bounds = self.infer.info(v).bounds.clone();
                for bound in bounds {
                    self.record_rigid_bound(rigid, bound.kind, &bound.ty, bound.span);
                }
                continue;
            }
            if matches!(actual, Type::Var(_) | Type::Error | Type::Abort) {
                continue;
            }
            let info = self.infer.info(v).clone();
            for bound in info.bounds {
                let bound_ty = self.infer.resolve(&bound.ty);
                if matches!(
                    bound_ty,
                    Type::Var(_) | Type::Rigid(_) | Type::Error | Type::Abort
                ) {
                    continue;
                }
                let (from, to, relation) = match bound.kind {
                    BoundKind::Upper => (&actual, &bound_ty, "<:"),
                    BoundKind::Lower => (&bound_ty, &actual, "<:"),
                };
                if self.is_subtype(from, to) {
                    continue;
                }
                let (from_show, to_show) = self.show2(from, to);
                let key = format!(
                    "{}:{:?}:{from_show}:{to_show}:{}",
                    info.span.start, bound.kind, bound.span.start
                );
                if !self.bound_errors.insert(key) {
                    continue;
                }
                let diag = Diagnostic::error(
                    codes::TYPE_MISMATCH,
                    info.span,
                    format!("泛型实例化不满足约束：需要 `{from_show} {relation} {to_show}`"),
                )
                .with_label(bound.span, "这个约束来自泛型定义体")
                .with_help("更换实参类型，或给函数写明确的具体类型签名");
                self.diagnostics.push(diag);
            }
        }
    }

    pub(super) fn validate_scheme_bound_cycles(&mut self, scheme: &Scheme) {
        fn reaches(
            current: TVar,
            target: TVar,
            edges: &HashMap<TVar, Vec<TVar>>,
            visiting: &mut HashSet<TVar>,
        ) -> bool {
            if current == target {
                return true;
            }
            if !visiting.insert(current) {
                return false;
            }
            let found = edges
                .get(&current)
                .into_iter()
                .flatten()
                .any(|next| reaches(*next, target, edges, visiting));
            visiting.remove(&current);
            found
        }

        let mut edges: HashMap<TVar, Vec<TVar>> = HashMap::new();
        for (var, bound) in &scheme.bounds {
            edges.insert(*var, self.infer.free_vars(&bound.ty));
        }
        let mut reported = HashSet::new();
        for (var, bound) in &scheme.bounds {
            if reported.contains(var) {
                continue;
            }
            let cyclic = edges
                .get(var)
                .into_iter()
                .flatten()
                .any(|next| reaches(*next, *var, &edges, &mut HashSet::new()));
            if cyclic {
                self.error(
                    codes::TYPE_MISMATCH,
                    bound.span,
                    format!(
                        "类型变量 `{}` 的上行约束形成循环，没有可实例化的有限答案",
                        self.show(&Type::Var(*var))
                    ),
                );
                reported.insert(*var);
            }
        }
    }
}
