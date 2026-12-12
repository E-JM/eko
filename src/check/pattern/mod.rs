//! 模式类型检查：字面量、元组、构造器与记录载荷模式对被匹配值类型的约束。

mod matrix;

use super::*;

impl Checker<'_> {
    /// 模式的类型规则：字面量对被匹配值的类型、构造器属于被匹配值的和类型、字段名与
    /// 字段数、元组元数；绑定拿到对应的类型。被匹配值还是推断变量时由模式把它定成
    /// 相应的形状。返回 `false` 表示模式本身有错（穷尽性分析把它当通配，避免级联）。
    pub(super) fn check_pattern(&mut self, pattern: &Pattern, ty: Option<&Type>) -> bool {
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
            PatternKind::Typed {
                name: _,
                ty: annotation,
                local,
            } => {
                let narrowed = self.resolve_type(annotation);
                if let Some(local) = local {
                    self.local_types[local.0] = narrowed.clone();
                }
                let Some(scrutinee) = ty else {
                    self.error(
                        codes::TYPE_MISMATCH,
                        pattern.span,
                        "`case:` 没有被匹配值，类型分组模式只能用于 `case 值:`",
                    );
                    return false;
                };
                if narrowed == Type::Error || *scrutinee == Type::Error {
                    return false;
                }
                if !matches!(narrowed, Type::Sum(_)) {
                    self.error(
                        codes::TYPE_MISMATCH,
                        annotation.span,
                        format!("类型分组模式需要和类型，得到 `{}`", self.show(&narrowed)),
                    );
                    return false;
                }
                if matches!(scrutinee, Type::Var(_)) {
                    self.quiet_unify(scrutinee, &narrowed);
                } else if !self.is_subtype(&narrowed, scrutinee) {
                    let (narrowed, scrutinee) = self.show2(&narrowed, scrutinee);
                    self.error(
                        codes::TYPE_MISMATCH,
                        pattern.span,
                        format!("分组类型 `{narrowed}` 不是被匹配类型 `{scrutinee}` 的子类型"),
                    );
                    return false;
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
        if decl.transparent {
            self.unsupported(span, "newtype 构造器模式");
            self.bindings_error(&c.args);
            for f in &c.fields {
                self.bindings_error(std::slice::from_ref(&f.pattern));
            }
            return false;
        }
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
                }
                | PatternKind::Typed {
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

    /// 构造器所属类型的显示名：泛型带上参数（`Tree<a>`、`Result<a, e>`）。
    fn ctor_owner_name(&self, ctor: CtorId) -> String {
        match self.ctor(ctor).owner {
            TypeOwner::Option => "Option<a>".to_string(),
            TypeOwner::Result => "Result<a, e>".to_string(),
            TypeOwner::IntErr => "IntErr".to_string(),
            TypeOwner::FsErr => "FsErr".to_string(),
            TypeOwner::User(def) => {
                let params = self.type_param_rigids[def.0]
                    .iter()
                    .map(|r| r.name.to_string())
                    .collect::<Vec<_>>()
                    .join(", ");
                let name = &self.decls[def.0].name.name;
                if params.is_empty() {
                    name.clone()
                } else {
                    format!("{name}<{params}>")
                }
            }
        }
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
