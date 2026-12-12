//! 效应检查：固定箭头与 `?` 效应变量的解析、调用效应累积，以及函数体效应与声明箭头的核对。

use super::*;

impl Checker<'_> {
    /// 记一处中止效应。
    pub(super) fn aborting(&mut self, span: Span, what: impl Into<String>) {
        self.effect = self.effect.union(ArrowKind::ABORT.effect());
        self.abort_sites.push((span, what.into()));
    }

    /// 记一处世界效应。
    pub(super) fn worldly(&mut self, span: Span, what: impl Into<String>) {
        self.effect = self.effect.union(ArrowKind::WORLD.effect());
        self.world_sites.push((span, what.into()));
    }

    /// 把调用实例化后的效应并入当前体。不同变量先经 flexible 替换连接；合法的
    /// 单签名程序最终只剩当前签名的 rigid 变量，或完全没有变量。
    pub(super) fn union_current_effect(&mut self, other: Effect, span: Span) {
        let mut current = self.infer.resolve_effect(self.effect);
        let mut other = self.infer.resolve_effect(other);
        if let (Some(a), Some(b)) = (current.variable, other.variable) {
            if a != b {
                if self.infer.effect_is_flexible(b) {
                    self.infer.accumulate_effect(b, current);
                    other = self.infer.resolve_effect(other);
                } else if self.infer.effect_is_flexible(a) {
                    self.infer.accumulate_effect(a, other);
                    current = self.infer.resolve_effect(current);
                } else {
                    self.internal(span, "顺序组合留下了两个不同的 rigid 效应变量");
                    return;
                }
            }
        }
        self.effect = self.infer.resolve_effect(current.union(other));
    }

    /// 函数值的效应子类型。期望是调用点 flexible `?` 时累积实际下界，而不是
    /// 要求所有回调箭头相等；定义体内的 rigid `?` 只能覆盖同一个变量。
    pub(super) fn effect_subtype(&mut self, used: Effect, allowed: Effect) -> bool {
        let used_slot = used.variable.filter(|v| self.infer.effect_is_flexible(*v));
        let slot = allowed
            .variable
            .filter(|v| self.infer.effect_is_flexible(*v));
        let resolved_used = self.infer.resolve_effect(used);
        if let Some(var) = slot {
            // 即使 pure 已经能装进 `?`，也要写下这个下界：另一个共享该变量的
            // 实参可能不纯。保留解析前的槽身份，不能让前一个 pure 替换抹掉它。
            return self.infer.accumulate_effect(var, resolved_used);
        }
        if used_slot.is_some() && self.infer.unify_effects(used, allowed) {
            // 把泛型函数值放入固定 / 另一个 rigid 签名时，used 侧的实例化槽
            // 也可以求解；参数逆变要求它与目标效应精确一致，而非只取 pure。
            return true;
        }
        self.infer.resolve_effect(allowed).allows(resolved_used)
    }

    pub(super) fn ast_has_question(ty: &crate::ast::Type) -> bool {
        match &ty.kind {
            TypeKind::Fn { params, ret, arrow } => {
                arrow.is_some_and(|a| a.variable)
                    || params.iter().any(|p| Self::ast_has_question(&p.ty))
                    || ret.as_deref().is_some_and(Self::ast_has_question)
            }
            TypeKind::List(elem) => Self::ast_has_question(elem),
            TypeKind::Tuple(elems) => elems.iter().any(Self::ast_has_question),
            TypeKind::Record(fields) => fields.iter().any(|f| Self::ast_has_question(&f.ty)),
            TypeKind::App { args, .. } | TypeKind::Qualified { args, .. } => {
                args.iter().any(Self::ast_has_question)
            }
            TypeKind::Name(_) | TypeKind::Unit | TypeKind::Error => false,
        }
    }

    pub(super) fn resolve_arrow(&mut self, arrow: ArrowKind, span: Span) -> Result<Effect, ()> {
        if arrow == ArrowKind::VARIABLE_WORLD_ABORT {
            self.error(
                codes::UNSUPPORTED,
                span,
                "非规范箭头 `!?~>`：它等价于 `!~>`；若中止只来自回调 `?`，请写 `!?->`",
            );
            return Err(());
        }
        if !arrow.variable {
            return Ok(arrow.effect());
        }
        if self.data_type_depth > 0 {
            self.error(
                codes::UNSUPPORTED,
                span,
                "数据类型里的 `?`：存进 list / tuple / record / 用户类型的函数必须使用固定箭头",
            );
            return Err(());
        }
        let scope = self.ty_vars.last();
        if let Some(var) = scope.and_then(|s| s.effect) {
            return Ok(Effect {
                world: arrow.world,
                abort: arrow.abort,
                variable: Some(var),
            });
        }
        if scope.is_some_and(|s| s.what.starts_with("类型")) {
            self.error(
                codes::UNSUPPORTED,
                span,
                "`type` 声明里的 `?`：存进数据的函数必须使用固定箭头 `->` `~>` `!->` `!~>`",
            );
        } else {
            self.error(
                codes::TYPE_MISMATCH,
                span,
                "未绑定的效应变量 `?`：签名里没有带 `?` 的参数；同一签名的所有 `?` 由参数位绑定",
            );
        }
        Err(())
    }

    pub(super) fn in_data_type<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.data_type_depth += 1;
        let out = f(self);
        self.data_type_depth -= 1;
        out
    }

    /// 检查一个函数体 / lambda 体：按返回类型检查（`expected` 为 `None` 时推断），把累计
    /// 效应与声明的箭头对照（`declared` 为 `None` 时只收集、不对照：推断位的 lambda）。
    /// 装不下是 E3010 错误；装得下但声明更宽是 E3012 警告，建议收窄到实际效应的箭头。
    /// 返回（体的类型，体的效应）。
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_body(
        &mut self,
        body: &Block,
        expected: Option<&Type>,
        current_ret: Option<Type>,
        declared: Option<Effect>,
        initial: Effect,
        arrow: ArrowKind,
        decl_span: Span,
        warn_wide: bool,
    ) -> (Type, Effect) {
        let saved = (
            self.effect,
            std::mem::take(&mut self.abort_sites),
            std::mem::take(&mut self.world_sites),
            self.current_ret.take(),
        );
        self.effect = initial;
        if initial.world {
            self.world_sites.push((
                decl_span,
                "闭包读取或写入外层 `var` cell，调用会观察共享可变状态".to_string(),
            ));
        }
        self.current_ret = current_ret;
        let ty = self.block(body, expected);
        let effect = self.effect;
        let sites = (
            std::mem::take(&mut self.abort_sites),
            std::mem::take(&mut self.world_sites),
        );
        self.effect = saved.0;
        self.abort_sites = saved.1;
        self.world_sites = saved.2;
        self.current_ret = saved.3;
        if let Some(declared) = declared {
            let declared = self.infer.resolve_effect(declared);
            let effect = self.infer.resolve_effect(effect);
            if !declared.allows(effect) {
                let world_over = effect.world && !declared.world;
                let abort_over = effect.abort && !declared.abort;
                let variable_over = effect.variable.is_some()
                    && declared.variable != effect.variable
                    && !(declared.world && declared.abort);
                let message = match (world_over, abort_over, variable_over) {
                    (true, true, _) => format!("声明为 `{arrow}`，但函数体碰了世界且可能中止"),
                    (true, false, _) => format!("声明为 `{arrow}`，但函数体碰了世界"),
                    (false, true, _) if arrow == ArrowKind::PURE => {
                        "声明为纯函数（`->`），但函数体可能中止".to_string()
                    }
                    (false, true, _) => format!("声明 `{arrow}`（不中止），但函数体可能中止"),
                    (false, false, true) => format!(
                        "声明为 `{arrow}`，但函数体还包含回调参数带来的 `?` 效应；声明必须覆盖它可能包含的世界 / 中止"
                    ),
                    _ => format!("声明为 `{arrow}`，但函数体的效应装不下"),
                };
                let mut diag = Diagnostic::error(codes::EFFECT_MISMATCH, decl_span, message);
                // 相关位置只标超出的那种效应的来源（另一个效应可能装得下）。
                let mut labels: Vec<&(Span, String)> = Vec::new();
                if world_over {
                    labels.extend(sites.1.iter());
                }
                if abort_over {
                    labels.extend(sites.0.iter());
                }
                for (span, site) in labels.into_iter().take(3) {
                    diag = diag.with_label(*span, site.clone());
                }
                diag = if abort_over {
                    let needed = effect.arrow().unwrap_or(ArrowKind::WORLD_ABORT);
                    diag.with_help(format!(
                        "改用不中止的孪生（`Int.div` / `Int.rem`、`get` / `first`、切片），或把箭头改成 `{needed}`"
                    ))
                } else if world_over || variable_over {
                    let needed = effect.arrow().unwrap_or(ArrowKind::WORLD);
                    diag.with_help(format!("把箭头改成 `{needed}`，或改用不碰世界的函数"))
                } else {
                    diag
                };
                self.diagnostics.push(diag);
            } else if warn_wide
                && effect != declared
                && !self.diagnostics.iter().any(Diagnostic::is_error)
                && !self.out[self.current.0].iter().any(Diagnostic::is_error)
            {
                // 显式声明比实际效应宽（`->` `~>` `!->` `!~>` 的任意过宽组合）：警告并建议收窄。
                // lambda 的箭头来自被调方期望类型，不是作者写出的声明；纯回调传给
                // `File.with` 这类 `!->` HOF 是正常子类型使用，不发过宽警告。
                if let Some(narrowed) = effect.arrow() {
                    let diag = Diagnostic::warning(
                        codes::WIDE_ARROW,
                        decl_span,
                        format!("声明为 `{arrow}`，但函数体只需要 `{narrowed}` 的效应"),
                    )
                    .with_help(format!("箭头可以是 `{narrowed}`"));
                    self.diagnostics.push(diag);
                }
            }
        }
        (ty, self.infer.resolve_effect(effect))
    }
}
