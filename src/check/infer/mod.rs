//! HM 推断侧：合一失败诊断、rigids 防级联标记、let 泛化与字面量歧义（E3007），以及推断位表达式。

use super::ufcs::builtin_name;
use super::*;

/// 访问类型里出现的全部显式类型变量。
fn for_each_rigid(t: &Type, f: &mut dyn FnMut(&RigidVar)) {
    match t {
        Type::Rigid(r) => f(r),
        Type::List(elem) => for_each_rigid(elem, f),
        Type::Tuple(elems) => elems.iter().for_each(|t| for_each_rigid(t, f)),
        Type::Record(fields) => fields.iter().for_each(|(_, t)| for_each_rigid(t, f)),
        Type::Sum(sum) => sum.args.iter().for_each(|t| for_each_rigid(t, f)),
        Type::Newtype(newtype) => newtype.args.iter().for_each(|t| for_each_rigid(t, f)),
        Type::Fn { params, ret, .. } => {
            params.iter().for_each(|t| for_each_rigid(t, f));
            for_each_rigid(ret, f);
        }
        _ => {}
    }
}

impl Checker<'_> {
    /// 类型里是否有已经报过 rigid 不匹配的显式类型变量（它的错误已经指到过声明处）。
    pub(super) fn mentions_poisoned(&self, t: &Type) -> bool {
        let mut found = false;
        for_each_rigid(t, &mut |r| found |= self.poisoned.contains(&r.id));
        found
    }

    fn poison_rigids(&mut self, t: &Type) {
        let mut ids = Vec::new();
        for_each_rigid(t, &mut |r| ids.push(r.id));
        self.poisoned.extend(ids);
    }

    /// 字面量来源的推断变量：登记为 E3007 候选。
    pub(super) fn literal_var(&mut self, span: Span, origin: VarOrigin) -> TVar {
        let v = self.infer.fresh_here(span, origin);
        self.literals.push(v);
        v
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
        let (ty, effect) = self.check_body(
            body,
            None,
            Some(Type::Var(ret)),
            None,
            initial,
            ArrowKind::PURE,
            span,
            false,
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

    /// 推断位：推导表达式的类型。
    pub(super) fn infer(&mut self, expr: &Expr) -> Type {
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
                                FnContent::Capability => {
                                    self.unsupported(
                                        inner.span,
                                        "不透明能力值插值（能力没有显示形式）",
                                    );
                                }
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
                self.builtin_call(builtin, callee.span, builtin_args, expr.span, None, None)
            }
            ExprKind::Call { callee, args } => self.call(expr.span, callee, args, None),
            ExprKind::If { cond, then, else_ } => {
                self.check_if(expr.span, cond, then, else_.as_ref(), &Type::Error)
            }
            ExprKind::Case(case) => self.check_case(expr.span, case, None),
            ExprKind::Block(b) => self.block(b, None),
            ExprKind::With { obj, fields } => {
                let original = self.infer(obj);
                let original = self.infer.resolve(&original);
                let record = self.erase_newtypes(&original);
                self.check_record_fields(fields);
                match record {
                    Type::Record(declared) => {
                        for field in fields {
                            match declared.iter().find(|(name, _)| name == &field.name.name) {
                                Some((_, expected)) => {
                                    let expected = expected.clone();
                                    self.check(&field.value, &expected);
                                }
                                None => self.error(
                                    codes::TYPE_MISMATCH,
                                    field.name.span,
                                    format!(
                                        "`with` 的接收者 `{}` 没有字段 `{}`",
                                        self.show(&original),
                                        field.name.name
                                    ),
                                ),
                            }
                        }
                        original
                    }
                    Type::Error => {
                        for field in fields {
                            self.infer(&field.value);
                        }
                        Type::Error
                    }
                    other => {
                        self.error(
                            codes::TYPE_MISMATCH,
                            obj.span,
                            format!(
                                "`with` 需要记录或记录 newtype，得到 `{}`",
                                self.show(&other)
                            ),
                        );
                        for field in fields {
                            self.infer(&field.value);
                        }
                        Type::Error
                    }
                }
            }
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
                                "无法确定索引对象的类型 `{}`：list 与 Str 都可以索引，写类型注解",
                                self.show(&obj_ty)
                            ),
                        );
                        Type::Error
                    }
                    other => {
                        self.error(
                            codes::TYPE_MISMATCH,
                            obj.span,
                            format!("只有 list 与 Str 可以索引，得到 `{}`", self.show(other)),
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
                                "无法确定切片对象的类型 `{}`：list 与 Str 都可以切片，写类型注解",
                                self.show(&obj_ty)
                            ),
                        );
                        Type::Error
                    }
                    other => {
                        self.error(
                            codes::TYPE_MISMATCH,
                            obj.span,
                            format!("只有 list 与 Str 可以切片，得到 `{}`", self.show(other)),
                        );
                        Type::Error
                    }
                }
            }
            // 字段访问只对记录开放（UFCS 三级解析的第 1 级）；其余 `.` 是 M6 的方法调用。
            ExprKind::Member { obj, name } => {
                let obj_ty = self.infer(obj);
                let obj_ty = self.infer.resolve(&obj_ty);
                let obj_ty = self.erase_newtypes(&obj_ty);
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

    /// `++`：两个 Str 或两个元素类型相同的 list；两边都无法确定时拒绝（VM 只会拼接
    /// 这两种）。
    pub(super) fn concat(&mut self, span: Span, lhs: &Expr, rhs: &Expr) -> Type {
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
                        format!("`++` 需要两个 Str 或两个元素类型相同的 list，得到 `{a}` 与 `{b}`"),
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
                        "`++` 需要两个 Str 或两个元素类型相同的 list，但两边的类型 `{shown}` 无法确定：写类型注解"
                    ),
                );
                Type::Error
            }
            other => {
                let shown = self.show(&other);
                self.error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!(
                        "`++` 需要两个 Str 或两个元素类型相同的 list，得到 `{shown}` 与 `{shown}`"
                    ),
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
                            FnContent::Capability => {
                                let shown = self.show(&t);
                                self.unsupported(
                                    span,
                                    format!(
                                        "不透明能力值（含容器里的能力）不能比较相等：`{shown}`"
                                    ),
                                );
                            }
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
                    let t = self.erase_newtypes(&t);
                    if !matches!(
                        t,
                        Type::Error | Type::Int | Type::Str | Type::Char | Type::Var(_)
                    ) {
                        let shown = self.show(&t);
                        self.error(
                            codes::TYPE_MISMATCH,
                            at,
                            format!(
                                "`{symbol}` 的{side}操作数应为 Int、Char 或 Str，得到 `{shown}`"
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
                            "`{symbol}` 两边的类型 `{shown}` 无法确定：只有 Int、Char 或 Str 可以比较大小，写类型注解"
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

    /// `==` `!=` `<` … 两边类型相同，或一边能沿 newtype 表示边上行为另一边。
    /// 这里不做双向宽松合一：`Meters` 与 `Feet` 即使表示相同也不能比较。
    fn same_operands(&mut self, span: Span, symbol: &str, lt: &Type, rt: &Type) -> bool {
        if *lt == Type::Error || *rt == Type::Error {
            return false;
        }
        self.pin_expected_vars(lt, rt);
        self.pin_expected_vars(rt, lt);
        if self.is_subtype(lt, rt) || self.is_subtype(rt, lt) {
            return true;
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

    /// list 字面量的推断位：空 list 的元素类型是一个字面量来源的变量（由合一确定，到
    /// 声明结束仍没定就 E3007）；非空要求元素类型合一。
    pub(super) fn infer_list(&mut self, span: Span, elems: &[Expr]) -> Type {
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

    /// 记录字面量的推断位：字段重复报 E3001；类型按字段名排序，与书写顺序无关。
    pub(super) fn infer_record(&mut self, fields: &[RecordField]) -> Type {
        self.check_record_fields(fields);
        let mut out: Vec<(String, Type)> = fields
            .iter()
            .map(|f| (f.name.name.clone(), self.infer(&f.value)))
            .collect();
        out.sort_by(|a, b| a.0.cmp(&b.0));
        Type::Record(out)
    }

    /// 不会失败的合一（变量 ↔ 具体形状）；失败时也只静默处理，避免级联。
    pub(super) fn quiet_unify(&mut self, a: &Type, b: &Type) {
        let _ = self.infer.unify(a, b);
    }

    /// 把合一失败变成指向约束源码的诊断：主位置是需要它的表达式；rigid 变量不匹配时标签
    /// 指到签名里声明它的位置，无限类型标签指到变量引入处。
    pub(super) fn report_unify(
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
                    "递归的数据要经过和类型 / list / 记录声明（`Tree<a>: type = …`、`[a]`），不能让一个值的类型直接包含它自己",
                );
            }
        }
        self.diagnostics.push(diag);
    }

    /// 泛化并检查：跟着值一起被量化的字面量来源变量（`[]` / `None` / `Ok` / `Err` / 裸构造器），
    /// 如果没有任何 lambda 参数 / 返回类型 / 模式撑着，就是在盲目生成无意义的多态值
    ///（`xs := []` 会成为 `∀a. [a]`）。报 E3007 并把方案换成 `Error`，后面的使用不级联。
    pub(super) fn generalize(&mut self, t: &Type, level: u32) -> Scheme {
        let scheme = self.infer.generalize(t, level);
        if self.report_ambiguous_in(&scheme.ty) {
            return Scheme {
                vars: Vec::new(),
                effect_vars: Vec::new(),
                ty: Type::Error,
                bounds: Vec::new(),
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
    pub(super) fn has_pending_ambiguous_literal(&self, t: &Type) -> bool {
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
                "推断不出 `None` 的类型：`Option<T>` 的 `T` 要由上下文确定".to_string(),
                "写类型注解（`x: Option<Int> = None`），或让类型来自参数 / 返回类型 / 另一边的操作数".to_string(),
            ),
            VarOrigin::Ok(t) => (
                format!(
                    "推断不出 `Ok …` 的类型：`Result<T, E>` 的错误类型 `E` 要由上下文确定（成功类型是 `{}`）",
                    self.show(t)
                ),
                "写类型注解（`x: Result<Int, IntErr> = Ok 3`），或让类型来自参数 / 返回类型 / 另一边的操作数".to_string(),
            ),
            VarOrigin::Err(t) => (
                format!(
                    "推断不出 `Err …` 的类型：`Result<T, E>` 的成功类型 `T` 要由上下文确定（错误类型是 `{}`）",
                    self.show(t)
                ),
                "写类型注解（`x: Result<Int, IntErr> = Err DivByZero`），或让类型来自参数 / 返回类型 / 另一边的操作数".to_string(),
            ),
            VarOrigin::CtorParam {
                ctor,
                owner,
                param,
            } => (
                format!(
                    "推断不出构造器 `{ctor}` 的类型参数：`{owner}<{param}>` 的 `{param}` 要由上下文确定"
                ),
                format!(
                    "写类型注解（`t: {owner}<Int> = {ctor}`），或让类型来自参数 / 返回类型 / 另一边的操作数"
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
    pub(super) fn ambiguous_literals(&mut self) {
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
}
