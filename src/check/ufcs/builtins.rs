//! 内建函数的类型规则（逐个内建检查实参与返回类型，无字典机制）。

use super::*;

/// 内建函数的诊断显示名。
pub(in crate::check) fn builtin_name(builtin: Builtin) -> &'static str {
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
        Builtin::IntAbs => "Int.abs",
        Builtin::BoolNot => "not",
        Builtin::ListMap => "map",
        Builtin::ListFilter => "filter",
        Builtin::ListFold => "fold",
        Builtin::OptionOr | Builtin::ResultOr => "or",
        Builtin::OptionOkOr => "ok_or",
        Builtin::ResultMapErr => "map_err",
        Builtin::Abort => "abort",
        Builtin::Assert => "assert",
        Builtin::OutPrintln => "Out.println",
        Builtin::InReadline => "In.readline",
        Builtin::FsOpen => "Fs.open",
        Builtin::FsWithOpen => "Fs.with_open",
        Builtin::FileRead => "File.read",
        Builtin::FileWrite => "File.write",
        Builtin::FileWith => "File.with",
    }
}

/// 类型树中是否含有已报错的 `Type::Error`（用于避免在错误签名上继续级联）。
pub(super) fn type_has_error(t: &Type) -> bool {
    match t {
        Type::Error => true,
        Type::List(elem) => type_has_error(elem),
        Type::Tuple(elems) => elems.iter().any(type_has_error),
        Type::Record(fields) => fields.iter().any(|(_, t)| type_has_error(t)),
        Type::Sum(sum) => sum.args.iter().any(type_has_error),
        Type::Newtype(newtype) => newtype.args.iter().any(type_has_error),
        Type::Fn { params, ret, .. } => params.iter().any(type_has_error) || type_has_error(ret),
        _ => false,
    }
}

impl Checker<'_> {
    /// 内建函数：类型按实参确定（没有字典，逐个写死）。元素类型不被约束的 `length` /
    /// `reverse` 直接看实参的结构，`[]` 的元素变量留给上下文（E3007 候选）。
    pub(in crate::check) fn builtin_call(
        &mut self,
        builtin: Builtin,
        _name_span: Span,
        args: &[Expr],
        span: Span,
        expected: Option<&Type>,
        known_receiver: Option<&Type>,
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
            | Builtin::IntAbs
            | Builtin::BoolNot
            | Builtin::Abort
            | Builtin::Assert
            | Builtin::InReadline
            | Builtin::FileRead => 1,
            Builtin::Get
            | Builtin::Contains
            | Builtin::IntDiv
            | Builtin::IntRem
            | Builtin::ListMap
            | Builtin::ListFilter
            | Builtin::OptionOr
            | Builtin::ResultOr
            | Builtin::OptionOkOr
            | Builtin::ResultMapErr
            | Builtin::OutPrintln
            | Builtin::FileWrite
            | Builtin::FileWith => 2,
            Builtin::ListFold | Builtin::FsOpen => 3,
            Builtin::FsWithOpen => 4,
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
                self.check_builtin_receiver(&args[0], &Type::Str, known_receiver);
                self.aborting(span, "`abort` 不返回");
                Type::Abort
            }
            Builtin::Assert => {
                self.check_builtin_receiver(&args[0], &Type::Bool, known_receiver);
                self.aborting(span, "`assert` 可能失败");
                Type::Unit
            }
            Builtin::OutPrintln => {
                self.check_builtin_receiver(
                    &args[0],
                    &Type::Capability(CapabilityKind::Out),
                    known_receiver,
                );
                self.check(&args[1], &Type::Str);
                self.worldly(span, "`Out.println` 写标准输出");
                Type::Unit
            }
            Builtin::InReadline => {
                self.check_builtin_receiver(
                    &args[0],
                    &Type::Capability(CapabilityKind::In),
                    known_receiver,
                );
                self.worldly(span, "`In.readline` 读标准输入");
                Type::sum(SumId::Option, "Option", vec![Type::Str])
            }
            Builtin::FsOpen => {
                self.check_builtin_receiver(
                    &args[0],
                    &Type::Capability(CapabilityKind::Fs),
                    known_receiver,
                );
                self.check(&args[1], &Type::Str);
                self.check(&args[2], &Type::Str);
                self.worldly(span, "`Fs.open` 打开文件");
                Type::sum(
                    SumId::Result,
                    "Result",
                    vec![
                        Type::Capability(CapabilityKind::File),
                        self.sum_type(TypeOwner::FsErr, "FsErr", Vec::new()),
                    ],
                )
            }
            Builtin::FileRead => {
                self.check_builtin_receiver(
                    &args[0],
                    &Type::Capability(CapabilityKind::File),
                    known_receiver,
                );
                self.worldly(span, "`File.read` 读文件");
                Type::sum(
                    SumId::Result,
                    "Result",
                    vec![
                        Type::Str,
                        self.sum_type(TypeOwner::FsErr, "FsErr", Vec::new()),
                    ],
                )
            }
            Builtin::FileWrite => {
                self.check_builtin_receiver(
                    &args[0],
                    &Type::Capability(CapabilityKind::File),
                    known_receiver,
                );
                self.check(&args[1], &Type::Str);
                self.worldly(span, "`File.write` 写文件");
                Type::sum(
                    SumId::Result,
                    "Result",
                    vec![
                        Type::Unit,
                        self.sum_type(TypeOwner::FsErr, "FsErr", Vec::new()),
                    ],
                )
            }
            Builtin::FsWithOpen | Builtin::FileWith => self.file_with_call(
                builtin == Builtin::FsWithOpen,
                args,
                span,
                expected,
                known_receiver,
            ),
            Builtin::Length => {
                let t = self.container_arg(&args[0], name, known_receiver);
                if matches!(t, Type::Error) {
                    Type::Error
                } else {
                    Type::Int
                }
            }
            Builtin::Reverse => {
                // Str 不是 [Char]：reverse 只属于 list（tour.eko 容器函数节）。
                let t = self.builtin_receiver(&args[0], known_receiver);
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
                    self.container_arg(&args[0], name, known_receiver)
                } else {
                    let t = self.builtin_receiver(&args[0], known_receiver);
                    match self.infer.resolve(&t) {
                        Type::List(_) | Type::Error => t,
                        Type::Var(_) => {
                            let shown = self.show(&t);
                            self.error(
                                codes::TYPE_MISMATCH,
                                args[0].span,
                                format!(
                                    "`{name}` 需要 list，得到 `{shown}`（Str 请用 `get`）：写类型注解"
                                ),
                            );
                            return Type::Error;
                        }
                        other => {
                            let shown = self.show(&other);
                            self.error(
                                codes::TYPE_MISMATCH,
                                args[0].span,
                                format!("`{name}` 需要 list，得到 `{shown}`（Str 请用 `get`）"),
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
                let t = self.builtin_receiver(&args[0], known_receiver);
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
                let t = self.builtin_receiver(&args[0], known_receiver);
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
                                "`contains` 需要 list，得到 `{shown}`：写类型注解（Str 的子串查找是 `has`）"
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
                                "`contains` 需要 list，得到 `{shown}`（Str 的子串查找是 `has`）"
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
                    FnContent::Capability => {
                        self.unsupported(span, "`contains` 比较含不透明能力的 list");
                    }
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
            Builtin::IntAbs => {
                let t = self.builtin_receiver(&args[0], known_receiver);
                self.expect_type(&t, &Type::Int, args[0].span, "`abs` 的实参");
                // 一元 `(a) -> a`：owner Int 是上界，调用点的牌子保留。
                self.infer.resolve(&t)
            }
            Builtin::BoolNot => {
                self.check_builtin_receiver(&args[0], &Type::Bool, known_receiver);
                Type::Bool
            }
            Builtin::OptionOr | Builtin::ResultOr => {
                let receiver = self.builtin_receiver(&args[0], known_receiver);
                let receiver = self.infer.resolve(&receiver);
                let wanted = if builtin == Builtin::OptionOr {
                    SumId::Option
                } else {
                    SumId::Result
                };
                let Type::Sum(sum) = &receiver else {
                    self.error(
                        codes::TYPE_MISMATCH,
                        args[0].span,
                        format!(
                            "`or` 的接收者需要 Option / Result，得到 `{}`",
                            self.show(&receiver)
                        ),
                    );
                    return Type::Error;
                };
                if sum.id != wanted || sum.args.is_empty() {
                    self.error(
                        codes::TYPE_MISMATCH,
                        args[0].span,
                        format!("`or` 的接收者类型不对：`{}`", self.show(&receiver)),
                    );
                    return Type::Error;
                }
                let elem = sum.args[0].clone();
                if let Some(expected) = expected {
                    // 接收者的成功通道也必须能进入结果类型；不能只检查 fallback。
                    self.expect_type(&elem, expected, args[0].span, "`or` 的接收者载荷");
                    // 检查位由结果期望类型引导 fallback；协变允许 Option<Meters> 出 Int。
                    self.check(&args[1], expected);
                    self.infer.resolve(expected)
                } else {
                    // 推断位不搜索元素的上行：`Option<Meters>.or(0)` 仍是等式错误。
                    let fallback = self.infer(&args[1]);
                    if let Err(err) = self.infer.unify(&elem, &fallback) {
                        self.report_unify(err, &fallback, &elem, args[1].span, "`or` 的 fallback");
                    }
                    self.infer.resolve(&elem)
                }
            }
            Builtin::OptionOkOr => {
                let receiver = self.builtin_receiver(&args[0], known_receiver);
                let receiver = self.infer.resolve(&receiver);
                let Type::Sum(sum) = &receiver else {
                    self.error(codes::TYPE_MISMATCH, args[0].span, "`ok_or` 需要 Option");
                    return Type::Error;
                };
                if sum.id != SumId::Option || sum.args.len() != 1 {
                    self.error(codes::TYPE_MISMATCH, args[0].span, "`ok_or` 需要 Option");
                    return Type::Error;
                }
                if let Some(Type::Sum(expected_sum)) = expected.map(|t| self.infer.resolve(t)) {
                    if expected_sum.id == SumId::Result && expected_sum.args.len() == 2 {
                        self.expect_type(
                            &sum.args[0],
                            &expected_sum.args[0],
                            args[0].span,
                            "`ok_or` 的成功类型",
                        );
                        self.check(&args[1], &expected_sum.args[1]);
                        return Type::Sum(expected_sum);
                    }
                }
                let err = self.infer(&args[1]);
                Type::sum(SumId::Result, "Result", vec![sum.args[0].clone(), err])
            }
            Builtin::ResultMapErr => {
                let receiver = known_receiver
                    .cloned()
                    .unwrap_or_else(|| self.infer(&args[0]));
                if let Some(expected) = expected {
                    // map_err 保留成功通道，期望 Result 可以先确定 `Err …` 的成功变量。
                    self.pin_expected_vars(&receiver, expected);
                }
                let receiver = self.infer.resolve(&receiver);
                let Type::Sum(sum) = &receiver else {
                    self.error(codes::TYPE_MISMATCH, args[0].span, "`map_err` 需要 Result");
                    return Type::Error;
                };
                if sum.id != SumId::Result || sum.args.len() != 2 {
                    self.error(codes::TYPE_MISMATCH, args[0].span, "`map_err` 需要 Result");
                    return Type::Error;
                }
                let expected_result = match expected.map(|t| self.infer.resolve(t)) {
                    Some(Type::Sum(s)) if s.id == SumId::Result && s.args.len() == 2 => Some(s),
                    _ => None,
                };
                if let Some(expected_sum) = &expected_result {
                    self.expect_type(
                        &sum.args[0],
                        &expected_sum.args[0],
                        args[0].span,
                        "`map_err` 保留的成功类型",
                    );
                }
                let new_err = expected_result
                    .as_ref()
                    .map(|s| s.args[1].clone())
                    .unwrap_or_else(|| {
                        Type::Var(
                            self.infer
                                .fresh_here(span, VarOrigin::Call("map_err".into())),
                        )
                    });
                let callback = Type::fn_(vec![sum.args[1].clone()], new_err, Effect::PURE);
                self.check(&args[1], &callback);
                expected_result.map(Type::Sum).unwrap_or_else(|| {
                    let new_err = callback
                        .as_fn()
                        .map(|(_, r, _)| r.clone())
                        .unwrap_or(Type::Error);
                    Type::sum(SumId::Result, "Result", vec![sum.args[0].clone(), new_err])
                })
            }
            Builtin::ListMap | Builtin::ListFilter => {
                let receiver = self.builtin_receiver(&args[0], known_receiver);
                let receiver = self.infer.resolve(&receiver);
                let Type::List(elem) = &receiver else {
                    self.error(
                        codes::TYPE_MISMATCH,
                        args[0].span,
                        format!("`{name}` 需要 list，得到 `{}`", self.show(&receiver)),
                    );
                    return Type::Error;
                };
                let expected_list = match expected.map(|t| self.infer.resolve(t)) {
                    Some(Type::List(t)) => Some(t),
                    _ => None,
                };
                if builtin == Builtin::ListFilter {
                    let callback = Type::fn_(vec![*elem.clone()], Type::Bool, Effect::PURE);
                    self.check(&args[1], &callback);
                    if let Some(expected_elem) = &expected_list {
                        self.expect_type(elem, expected_elem, args[0].span, "`filter` 的结果元素");
                    }
                    expected_list.map(Type::List).unwrap_or(receiver)
                } else {
                    let out = expected_list.clone().map(|t| *t).unwrap_or_else(|| {
                        Type::Var(self.infer.fresh_here(span, VarOrigin::Call("map".into())))
                    });
                    let callback = Type::fn_(vec![*elem.clone()], out, Effect::PURE);
                    self.check(&args[1], &callback);
                    let out = callback
                        .as_fn()
                        .map(|(_, r, _)| r.clone())
                        .unwrap_or(Type::Error);
                    Type::list(out)
                }
            }
            Builtin::ListFold => {
                let receiver = self.builtin_receiver(&args[0], known_receiver);
                let receiver = self.infer.resolve(&receiver);
                let Type::List(elem) = &receiver else {
                    self.error(codes::TYPE_MISMATCH, args[0].span, "`fold` 需要 list");
                    return Type::Error;
                };
                let acc = if let Some(expected) = expected {
                    self.check(&args[1], expected);
                    self.infer.resolve(expected)
                } else {
                    self.infer(&args[1])
                };
                let callback = Type::fn_(vec![acc.clone(), *elem.clone()], acc, Effect::PURE);
                self.check(&args[2], &callback);
                callback
                    .as_fn()
                    .map(|(_, r, _)| r.clone())
                    .unwrap_or(Type::Error)
            }
            Builtin::IntDiv | Builtin::IntRem => {
                self.check_builtin_receiver(&args[0], &Type::Int, known_receiver);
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

    /// `Fs.with_open` / `File.with` 共用的回调检查。回调必须返回 `Result<a, e>` 且是
    /// `!->`；`with_open` 还要求打开文件的 `FsErr` 能上行到 `e`，与 stdlib 里
    /// `f <- fs.open(…)` 的错误下界完全一致。
    fn file_with_call(
        &mut self,
        with_open: bool,
        args: &[Expr],
        span: Span,
        expected: Option<&Type>,
        known_receiver: Option<&Type>,
    ) -> Type {
        let callback_index = if with_open {
            self.check_builtin_receiver(
                &args[0],
                &Type::Capability(CapabilityKind::Fs),
                known_receiver,
            );
            self.check(&args[1], &Type::Str);
            self.check(&args[2], &Type::Str);
            3
        } else {
            self.check_builtin_receiver(
                &args[0],
                &Type::Capability(CapabilityKind::File),
                known_receiver,
            );
            1
        };
        let expected_result = match expected.map(|ty| self.infer.resolve(ty)) {
            Some(Type::Sum(sum)) if sum.id == SumId::Result && sum.args.len() == 2 => Some(sum),
            _ => None,
        };
        let result = expected_result.clone().map(Type::Sum).unwrap_or_else(|| {
            let success = Type::Var(
                self.infer
                    .fresh_here(span, VarOrigin::Call("File.with 的成功类型".into())),
            );
            let error = Type::Var(
                self.infer
                    .fresh_here(span, VarOrigin::Call("File.with 的错误类型".into())),
            );
            Type::sum(SumId::Result, "Result", vec![success, error])
        });
        let callback = Type::fn_(
            vec![Type::Capability(CapabilityKind::File)],
            result,
            ArrowKind::WORLD.effect(),
        );
        self.check(&args[callback_index], &callback);
        let result = callback
            .as_fn()
            .map(|(_, ret, _)| self.infer.resolve(ret))
            .unwrap_or(Type::Error);
        if with_open {
            if let Type::Sum(sum) = &result {
                if sum.id == SumId::Result && sum.args.len() == 2 {
                    let fs_err = self.sum_type(TypeOwner::FsErr, "FsErr", Vec::new());
                    self.expect_type(
                        &fs_err,
                        &sum.args[1],
                        args[0].span,
                        "`Fs.with_open` 打开文件的错误通道",
                    );
                }
            }
            self.worldly(span, "`Fs.with_open` 打开并使用文件");
        } else {
            self.worldly(span, "`File.with` 使用并关闭文件");
        }
        result
    }

    fn builtin_receiver(&mut self, expr: &Expr, known_receiver: Option<&Type>) -> Type {
        known_receiver.cloned().unwrap_or_else(|| self.infer(expr))
    }

    fn check_builtin_receiver(
        &mut self,
        expr: &Expr,
        expected: &Type,
        known_receiver: Option<&Type>,
    ) {
        if let Some(actual) = known_receiver {
            self.expect_type(&actual.clone(), expected, expr.span, "UFCS 接收者");
        } else {
            self.check(expr, expected);
        }
    }

    /// 内建函数的第一个参数必须是 list 或 Str；返回它的类型（list 带元素类型）。
    fn container_arg(&mut self, arg: &Expr, name: &str, known_receiver: Option<&Type>) -> Type {
        let t = self.builtin_receiver(arg, known_receiver);
        let t = self.infer.resolve(&t);
        match t {
            Type::List(_) | Type::Str | Type::Error => t,
            Type::Var(_) => {
                let shown = self.show(&t);
                self.error(
                    codes::TYPE_MISMATCH,
                    arg.span,
                    format!("`{name}` 需要 list 或 Str，得到 `{shown}`：写类型注解"),
                );
                Type::Error
            }
            other => {
                let shown = self.show(&other);
                self.error(
                    codes::TYPE_MISMATCH,
                    arg.span,
                    format!("`{name}` 需要 list 或 Str，得到 `{shown}`"),
                );
                Type::Error
            }
        }
    }
}
