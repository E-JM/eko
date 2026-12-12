//! 模式矩阵的 usefulness 算法：穷尽性见证与不可达分支判定。

use super::*;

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
    /// 类型分组在不可达分析里展开成单个构造器。
    Ctor(CtorId),
    Ast(&'a Pattern),
}

impl Pat<'_> {
    fn to_pattern(self) -> Pattern {
        match self {
            Pat::Wild => Pattern {
                kind: PatternKind::Wild,
                span: Span::default(),
            },
            Pat::Ctor(ctor) => Pattern {
                kind: PatternKind::Ctor(Box::new(CtorPattern {
                    module: None,
                    name: Ident {
                        name: String::new(),
                        span: Span::default(),
                    },
                    ctor: Some(ctor),
                    args: Vec::new(),
                    fields: Vec::new(),
                    rest: false,
                })),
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

impl Checker<'_> {
    /// 穷尽性：不带守卫的分支必须覆盖被匹配值的全部取值空间。有限类型（和类型、Bool、
    /// `()`、元组）按构造器逐个检查，把全部没覆盖到的形状列出来；无限类型（Int、Str、
    /// Char……）要求有 `_` / 绑定分支收尾。
    pub(in crate::check) fn check_exhaustive(
        &mut self,
        span: Span,
        ty: &Type,
        rows: &[(bool, &Pattern)],
    ) {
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
    pub(in crate::check) fn check_reachable(
        &mut self,
        ty: Option<&Type>,
        rows: &[(bool, &Pattern)],
    ) {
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
            let reachable = if let Some(ctors) = self.typed_pattern_ctors(pattern) {
                // 一个分组只要还有一个实际构造器没被前面覆盖，就仍然可达。
                ctors.into_iter().any(|ctor| {
                    self.witness(
                        &types,
                        &before,
                        if ty.is_some() {
                            vec![Pat::Ctor(ctor)]
                        } else {
                            Vec::new()
                        },
                    )
                    .is_some()
                })
            } else {
                self.witness(
                    &types,
                    &before,
                    if ty.is_some() {
                        vec![Pat::Ast(pattern)]
                    } else {
                        Vec::new()
                    },
                )
                .is_some()
            };
            if reachable {
                continue;
            }
            // 找出单独就能覆盖它的那个分支，给相关位置。
            let cover = rows[..i].iter().rev().find(|(guarded, p)| {
                !guarded
                    && !matches!(pattern.kind, PatternKind::Typed { .. })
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
                //（`Node {left: Tree<a>, …}`）无限展开：`Leaf` 已覆盖后还要问“`Node` 的 `left`
                // 位有没有没覆盖的 `Tree`”，又是同一个问题。
                if matrix.iter().all(|row| self.is_default_pat(row[0])) {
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
                            .filter(|row| self.is_default_pat(row[0]))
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
    /// `()`、元组。无限类型（Int / Str / Char / list / record / 函数 / 变量）返回 `None`。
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

    fn is_default_pat(&self, pat: Pat) -> bool {
        matches!(
            pat,
            Pat::Wild
                | Pat::Ast(Pattern {
                    kind: PatternKind::Wild | PatternKind::Binding { .. } | PatternKind::Error,
                    ..
                })
        )
    }

    fn typed_pattern_ctors(&self, pattern: &Pattern) -> Option<Vec<CtorId>> {
        let PatternKind::Typed {
            local: Some(local), ..
        } = &pattern.kind
        else {
            return None;
        };
        match &self.local_types[local.0] {
            Type::Sum(sum) => Some(self.sum_ctors(sum)),
            _ => Some(Vec::new()),
        }
    }

    /// 模式头与它的子模式（按声明位置）。通配 / 绑定 / 已报错的模式返回 `None`。
    /// 记录载荷按**声明顺序**展开成字段数个位置：具名字段按名字落位，`_` 按书写位置，
    /// `..` 与没列出的字段是通配；`Rect _` / `Rect r` 这种整体位置模式展开成
    /// `字段数` 个位置，第一个是该模式，其余通配。
    fn head_of<'a>(&self, pat: Pat<'a>) -> Option<(Head, Vec<Pat<'a>>)> {
        if let Pat::Ctor(ctor) = pat {
            return Some((Head::Ctor(ctor), Vec::new()));
        }
        let Pat::Ast(pattern) = pat else {
            return None;
        };
        match &pattern.kind {
            PatternKind::Wild
            | PatternKind::Binding { .. }
            | PatternKind::Typed { .. }
            | PatternKind::Error => None,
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
            if let Pat::Ast(
                pattern @ Pattern {
                    kind: PatternKind::Typed { .. },
                    ..
                },
            ) = row[0]
            {
                let matches = match head {
                    Head::Ctor(ctor) => self
                        .typed_pattern_ctors(pattern)
                        .is_some_and(|ctors| ctors.contains(ctor)),
                    _ => false,
                };
                if matches {
                    let mut new_row = vec![Pat::Wild; arity];
                    new_row.extend_from_slice(&row[1..]);
                    out.push(new_row);
                }
                continue;
            }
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
                    module: None,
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
            PatternKind::Typed { name, ty, .. } => format!("{}: {:?}", name.name, ty.kind),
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
