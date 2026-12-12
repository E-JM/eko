//! 文件模块的加载与依赖图。
//!
//! 文件 stem 是模块名；`import foo` 相对于当前文件解析为 sibling `foo.eko`。
//! 本阶段不做嵌套模块、重命名、选择性导入或再导出。加载器只建立图并诊断 I/O、
//! 语法和导入环；名字可见性与类型检查由后续阶段处理。

use std::collections::{BTreeSet, HashMap, HashSet};
use std::ops::Range;
use std::path::{Path, PathBuf};

use crate::ast::*;
use crate::diagnostic::{codes, Diagnostic};
use crate::lexer;
use crate::parser;
use crate::source::{LoadError, SourceFile};
use crate::span::Span;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ModuleId(pub usize);

#[derive(Clone, Debug)]
pub struct ModuleImport {
    pub name: Ident,
    pub target: Option<ModuleId>,
}

#[derive(Debug)]
pub struct Module {
    pub id: ModuleId,
    pub name: String,
    pub source: SourceFile,
    pub program: Program,
    pub imports: Vec<ModuleImport>,
    /// 合并 AST 后，本模块所有 Span 加上的全局偏移。
    pub span_base: usize,
    /// 本模块声明在合并 `Program.decls` 里的范围。
    pub decl_range: Range<usize>,
}

impl Module {
    pub fn imported_modules(&self) -> impl Iterator<Item = ModuleId> + '_ {
        self.imports.iter().filter_map(|import| import.target)
    }
}

#[derive(Clone, Debug)]
pub struct ModuleDiagnostic {
    pub module: ModuleId,
    pub diagnostic: Diagnostic,
    /// labels 默认属于主模块；需要跨文件 label 时按 label 下标覆盖。
    pub related_modules: Vec<ModuleId>,
}

#[derive(Debug)]
pub struct ModuleGraph {
    pub root: ModuleId,
    pub modules: Vec<Module>,
    pub diagnostics: Vec<ModuleDiagnostic>,
}

impl ModuleGraph {
    /// 从入口文件加载全部可达模块。入口文件本身的读取错误没有源码 Span，单独返回；
    /// 被导入文件的读取错误定位到对应的 import 名字。
    pub fn load(root: &Path) -> Result<ModuleGraph, LoadError> {
        let root_path = std::fs::canonicalize(root).map_err(|error| {
            if error.kind() == std::io::ErrorKind::NotFound {
                LoadError::NotFound
            } else {
                LoadError::Io(error)
            }
        })?;
        let mut loader = Loader::default();
        let root = loader.push(&root_path)?;
        loader.load_imports();
        let mut graph = ModuleGraph {
            root,
            modules: loader.modules,
            diagnostics: loader.diagnostics,
        };
        graph.reject_import_cycles();
        Ok(graph)
    }

    pub fn module(&self, id: ModuleId) -> &Module {
        &self.modules[id.0]
    }

    #[cfg(test)]
    pub fn source(&self, id: ModuleId) -> &SourceFile {
        &self.module(id).source
    }

    /// 把全局重基后的 Span 映射回原文件和文件内 Span。
    pub fn localize(&self, span: Span) -> Option<(&SourceFile, Span)> {
        let module = self
            .modules
            .iter()
            .filter(|module| module.span_base <= span.start)
            .max_by_key(|module| module.span_base)?;
        let start = span.start.checked_sub(module.span_base)?;
        let end = span.end.saturating_sub(module.span_base).max(start);
        if start > module.source.text.len() {
            return None;
        }
        Some((&module.source, Span::new(start, end)))
    }

    #[cfg(test)]
    pub fn decl_module(&self, def: DefId) -> Option<ModuleId> {
        self.modules
            .iter()
            .find(|module| module.decl_range.contains(&def.0))
            .map(|module| module.id)
    }

    /// 依赖先于使用者合并为一个 Program；DefId / CtorId / Span 因而天然全局唯一。
    /// 有加载错误或有环时也合并并分配全部坐标，但 driver 不会再进入 resolver / codegen。
    pub fn merge_program(&mut self) -> (Program, Vec<Diagnostic>) {
        let order = self.compilation_order();
        let mut next_base = 0usize;
        for id in &order {
            let module = self.module_mut(*id);
            module.span_base = next_base;
            next_base = next_base.saturating_add(module.source.text.len() + 1);
        }
        let mut diagnostics = Vec::new();
        for found in std::mem::take(&mut self.diagnostics) {
            let base = self.module(found.module).span_base;
            let mut diagnostic = found.diagnostic;
            if let Some(span) = &mut diagnostic.span {
                rebase_span(span, base);
            }
            for (index, label) in diagnostic.labels.iter_mut().enumerate() {
                let module = found
                    .related_modules
                    .get(index)
                    .copied()
                    .unwrap_or(found.module);
                rebase_span(&mut label.span, self.module(module).span_base);
            }
            diagnostics.push(diagnostic);
        }
        let mut decls = Vec::new();
        for id in order {
            let base = self.module(id).span_base;
            let module = self.module_mut(id);
            let mut program = std::mem::replace(
                &mut module.program,
                Program {
                    imports: Vec::new(),
                    decls: Vec::new(),
                },
            );
            rebase_program(&mut program, base);
            let start = decls.len();
            decls.append(&mut program.decls);
            module.decl_range = start..decls.len();
        }
        (
            Program {
                imports: Vec::new(),
                decls,
            },
            diagnostics,
        )
    }

    fn module_mut(&mut self, id: ModuleId) -> &mut Module {
        &mut self.modules[id.0]
    }

    /// Kahn 拓扑序：被 import 的模块先编译，同层按 ModuleId 保证确定性。
    fn compilation_order(&self) -> Vec<ModuleId> {
        let mut dependents = vec![Vec::new(); self.modules.len()];
        let mut indegree = vec![0usize; self.modules.len()];
        for module in &self.modules {
            let imports: BTreeSet<_> = module.imported_modules().collect();
            indegree[module.id.0] = imports.len();
            for target in imports {
                dependents[target.0].push(module.id);
            }
        }
        let mut ready: BTreeSet<_> = self
            .modules
            .iter()
            .filter(|module| indegree[module.id.0] == 0)
            .map(|module| module.id)
            .collect();
        let mut out = Vec::with_capacity(self.modules.len());
        while let Some(id) = ready.pop_first() {
            out.push(id);
            for dependent in &dependents[id.0] {
                indegree[dependent.0] -= 1;
                if indegree[dependent.0] == 0 {
                    ready.insert(*dependent);
                }
            }
        }
        // 有环时不会进入 resolver，但仍给所有文件分配坐标，保证加载诊断可渲染。
        let remaining: Vec<_> = self
            .modules
            .iter()
            .map(|module| module.id)
            .filter(|id| !out.contains(id))
            .collect();
        out.extend(remaining);
        out
    }

    /// 按确定顺序返回从入口可达的模块。图加载本身已经只保留可达模块；
    /// 这里按模块名再按路径排序，避免文件系统或 HashMap 顺序影响测试收集。
    pub fn reachable(&self) -> Vec<ModuleId> {
        let mut ids: Vec<_> = self.modules.iter().map(|module| module.id).collect();
        ids.sort_by(|a, b| {
            let a = self.module(*a);
            let b = self.module(*b);
            a.name
                .cmp(&b.name)
                .then_with(|| a.source.path.cmp(&b.source.path))
        });
        ids
    }

    fn reject_import_cycles(&mut self) {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Mark {
            Visiting,
            Done,
        }

        let mut marks = HashMap::new();
        let mut reported = HashSet::new();
        let mut diagnostics = Vec::new();
        // 用迭代 DFS，恶意深模块链不能耗尽 Rust 原生栈。
        let mut starts = vec![self.root];
        starts.extend(self.reachable().into_iter().filter(|id| *id != self.root));
        for start in starts {
            if marks.contains_key(&start) {
                continue;
            }
            let mut stack = vec![(start, 0usize)];
            let mut active = vec![start];
            marks.insert(start, Mark::Visiting);
            while let Some((module, next)) = stack.last_mut() {
                let imports = &self.module(*module).imports;
                if *next == imports.len() {
                    marks.insert(*module, Mark::Done);
                    stack.pop();
                    active.pop();
                    continue;
                }
                let import = &imports[*next];
                *next += 1;
                let Some(target) = import.target else {
                    continue;
                };
                match marks.get(&target) {
                    Some(Mark::Done) => {}
                    Some(Mark::Visiting) => {
                        let at = active.iter().position(|id| *id == target).unwrap_or(0);
                        let mut cycle = active[at..].to_vec();
                        cycle.push(target);
                        if reported.insert(cycle.clone()) {
                            let path = cycle
                                .iter()
                                .map(|id| self.module(*id).name.as_str())
                                .collect::<Vec<_>>()
                                .join(" → ");
                            let mut diagnostic = Diagnostic::error(
                                codes::IMPORT_CYCLE,
                                import.name.span,
                                format!("模块导入形成环：{path}"),
                            )
                            .with_help("拆开共享声明，消除模块之间的循环依赖");
                            let mut related_modules = Vec::new();
                            // 主位置是闭合环的最后一跳；其余跳转作跨文件相关位置。
                            for pair in cycle.windows(2).take(cycle.len() - 2) {
                                let (source, target) = (pair[0], pair[1]);
                                if let Some(edge) = self
                                    .module(source)
                                    .imports
                                    .iter()
                                    .find(|edge| edge.target == Some(target))
                                {
                                    diagnostic = diagnostic.with_label(
                                        edge.name.span,
                                        format!(
                                            "{} 在这里导入 {}",
                                            self.module(source).name,
                                            self.module(target).name
                                        ),
                                    );
                                    related_modules.push(source);
                                }
                            }
                            diagnostics.push(ModuleDiagnostic {
                                module: *module,
                                diagnostic,
                                related_modules,
                            });
                        }
                    }
                    None => {
                        marks.insert(target, Mark::Visiting);
                        active.push(target);
                        stack.push((target, 0));
                    }
                }
            }
        }
        self.diagnostics.extend(diagnostics);
    }
}

#[derive(Default)]
struct Loader {
    modules: Vec<Module>,
    by_path: HashMap<PathBuf, ModuleId>,
    diagnostics: Vec<ModuleDiagnostic>,
}

impl Loader {
    fn push(&mut self, path: &Path) -> Result<ModuleId, LoadError> {
        if let Some(id) = self.by_path.get(path) {
            return Ok(*id);
        }
        let source = SourceFile::load(path)?;
        let name = path
            .file_stem()
            .and_then(|stem| stem.to_str())
            .unwrap_or("")
            .to_string();
        let (tokens, lex_diagnostics) = lexer::lex(&source.text);
        let (program, parse_diagnostics) = parser::parse(tokens);
        let id = ModuleId(self.modules.len());
        self.by_path.insert(path.to_path_buf(), id);
        self.diagnostics
            .extend(
                lex_diagnostics
                    .into_iter()
                    .chain(parse_diagnostics)
                    .map(|diagnostic| ModuleDiagnostic {
                        module: id,
                        diagnostic,
                        related_modules: Vec::new(),
                    }),
            );
        self.modules.push(Module {
            id,
            name,
            source,
            program,
            imports: Vec::new(),
            span_base: 0,
            decl_range: 0..0,
        });
        Ok(id)
    }

    fn load_imports(&mut self) {
        let mut next = 0;
        while next < self.modules.len() {
            let id = ModuleId(next);
            let declarations = self.modules[next].program.imports.clone();
            let mut seen = HashSet::new();
            for declaration in declarations {
                for name in declaration.names {
                    // 重复 import 是幂等的；保留第一次出现的位置供诊断使用。
                    if !seen.insert(name.name.clone()) {
                        continue;
                    }
                    let (parent, module_name) = {
                        let module = &self.modules[next];
                        (
                            module.source.path.parent().unwrap_or(Path::new(".")),
                            module.name.clone(),
                        )
                    };
                    if name.name == module_name {
                        // self-import 仍指向本模块，由统一的环检测报告。
                        self.modules[next].imports.push(ModuleImport {
                            name,
                            target: Some(id),
                        });
                        continue;
                    }
                    let path = parent.join(format!("{}.eko", name.name));
                    let canonical = match std::fs::canonicalize(&path) {
                        Ok(path) => path,
                        Err(error) => {
                            self.import_load_error(id, &name, &path, error);
                            self.modules[next]
                                .imports
                                .push(ModuleImport { name, target: None });
                            continue;
                        }
                    };
                    let target = if let Some(target) = self.by_path.get(&canonical).copied() {
                        Some(target)
                    } else {
                        match self.push(&canonical) {
                            Ok(target) => Some(target),
                            Err(error) => {
                                self.import_source_error(id, &name, &canonical, error);
                                None
                            }
                        }
                    };
                    self.modules[next]
                        .imports
                        .push(ModuleImport { name, target });
                }
            }
            next += 1;
        }
    }

    fn import_load_error(
        &mut self,
        module: ModuleId,
        name: &Ident,
        path: &Path,
        error: std::io::Error,
    ) {
        let source_error = if error.kind() == std::io::ErrorKind::NotFound {
            LoadError::NotFound
        } else {
            LoadError::Io(error)
        };
        self.import_source_error(module, name, path, source_error);
    }

    fn import_source_error(
        &mut self,
        module: ModuleId,
        name: &Ident,
        path: &Path,
        error: LoadError,
    ) {
        let (code, reason) = match error {
            LoadError::NotFound => (codes::IO, "文件不存在".to_string()),
            LoadError::Io(error) => (codes::IO, error.to_string()),
            LoadError::InvalidUtf8 => (codes::INVALID_UTF8, "不是合法的 UTF-8 文本".to_string()),
        };
        self.diagnostics.push(ModuleDiagnostic {
            module,
            related_modules: Vec::new(),
            diagnostic: Diagnostic::error(
                code,
                name.span,
                format!(
                    "无法加载模块 `{}`：{reason}（`{}`）",
                    name.name,
                    path.display()
                ),
            ),
        });
    }
}

fn rebase_span(span: &mut Span, base: usize) {
    span.start = span.start.saturating_add(base);
    span.end = span.end.saturating_add(base);
}

fn rebase_ident(ident: &mut Ident, base: usize) {
    rebase_span(&mut ident.span, base);
}

/// AST 在 resolver 之前重基，因此后续所有以 Span 为 key 的表都不会跨文件碰撞。
fn rebase_program(program: &mut Program, base: usize) {
    for import in &mut program.imports {
        rebase_span(&mut import.span, base);
        for name in &mut import.names {
            rebase_ident(name, base);
        }
    }
    for decl in &mut program.decls {
        rebase_ident(&mut decl.name, base);
        rebase_span(&mut decl.span, base);
        match &mut decl.kind {
            DeclKind::Func(func) => {
                if let Some(owner) = &mut func.owner {
                    rebase_ident(owner, base);
                }
                for param in &mut func.static_params {
                    rebase_ident(param, base);
                }
                for bound in &mut func.bounds {
                    rebase_ident(&mut bound.var, base);
                    rebase_type(&mut bound.upper, base);
                    rebase_span(&mut bound.span, base);
                }
                for param in &mut func.params {
                    rebase_ident(&mut param.name, base);
                    rebase_type(&mut param.ty, base);
                    rebase_span(&mut param.span, base);
                }
                if let Some(ret) = &mut func.ret {
                    rebase_type(ret, base);
                }
                rebase_block(&mut func.body, base);
            }
            DeclKind::Binding(binding) => {
                for param in &mut binding.static_params {
                    rebase_ident(param, base);
                }
                for bound in &mut binding.bounds {
                    rebase_ident(&mut bound.var, base);
                    rebase_type(&mut bound.upper, base);
                    rebase_span(&mut bound.span, base);
                }
                if let Some(ty) = &mut binding.ty {
                    rebase_type(ty, base);
                }
                rebase_block(&mut binding.init, base);
            }
            DeclKind::Type(ty) | DeclKind::Opaque(ty) => {
                for param in &mut ty.params {
                    rebase_ident(param, base);
                }
                for variant in &mut ty.variants {
                    rebase_ident(&mut variant.name, base);
                    rebase_span(&mut variant.span, base);
                    match &mut variant.payload {
                        Some(VariantPayload::Positional(ty)) => rebase_type(ty, base),
                        Some(VariantPayload::Record(fields)) => rebase_type_fields(fields, base),
                        None => {}
                    }
                }
                if let Some(repr) = &mut ty.representation {
                    rebase_type(repr, base);
                }
            }
            DeclKind::Alias(alias) => {
                for param in &mut alias.params {
                    rebase_ident(param, base);
                }
                rebase_type(&mut alias.target, base);
            }
            DeclKind::Error => {}
        }
    }
}

fn rebase_type_fields(fields: &mut [TypeRecordField], base: usize) {
    for field in fields {
        rebase_ident(&mut field.name, base);
        rebase_type(&mut field.ty, base);
    }
}

fn rebase_type(ty: &mut Type, base: usize) {
    rebase_span(&mut ty.span, base);
    match &mut ty.kind {
        TypeKind::Name(name) => rebase_ident(name, base),
        TypeKind::Fn { params, ret, .. } => {
            for param in params {
                if let Some(name) = &mut param.name {
                    rebase_ident(name, base);
                }
                rebase_type(&mut param.ty, base);
                rebase_span(&mut param.span, base);
            }
            if let Some(ret) = ret {
                rebase_type(ret, base);
            }
        }
        TypeKind::List(elem) => rebase_type(elem, base),
        TypeKind::Tuple(elems) => {
            for elem in elems {
                rebase_type(elem, base);
            }
        }
        TypeKind::Record(fields) => rebase_type_fields(fields, base),
        TypeKind::App { head, args } => {
            rebase_ident(head, base);
            for arg in args {
                rebase_type(arg, base);
            }
        }
        TypeKind::Qualified { module, name, args } => {
            rebase_ident(module, base);
            rebase_ident(name, base);
            for arg in args {
                rebase_type(arg, base);
            }
        }
        TypeKind::Unit | TypeKind::Error => {}
    }
}

fn rebase_block(block: &mut Block, base: usize) {
    rebase_span(&mut block.span, base);
    for item in &mut block.items {
        match item {
            BlockItem::Let(let_) => {
                rebase_ident(&mut let_.name, base);
                if let Some(ty) = &mut let_.ty {
                    rebase_type(ty, base);
                }
                rebase_expr(&mut let_.init, base);
                rebase_span(&mut let_.span, base);
            }
            BlockItem::Assign(assign) => {
                rebase_ident(&mut assign.name, base);
                rebase_expr(&mut assign.value, base);
                rebase_span(&mut assign.span, base);
            }
            BlockItem::EarlyReturn(early) => {
                if let Some(name) = &mut early.name {
                    rebase_ident(name, base);
                }
                if let Some(ty) = &mut early.ty {
                    rebase_type(ty, base);
                }
                rebase_expr(&mut early.init, base);
                rebase_span(&mut early.span, base);
            }
            BlockItem::Expr(expr) => rebase_expr(expr, base),
        }
    }
}

fn rebase_expr(expr: &mut Expr, base: usize) {
    rebase_span(&mut expr.span, base);
    match &mut expr.kind {
        ExprKind::Lit(Lit::Str(parts)) => {
            for part in parts {
                if let StrPart::Interp(inner) = part {
                    rebase_expr(inner, base);
                }
            }
        }
        ExprKind::Name(name) => rebase_ident(name, base),
        ExprKind::Unary { operand, .. } => rebase_expr(operand, base),
        ExprKind::Binary { lhs, rhs, .. } => {
            rebase_expr(lhs, base);
            rebase_expr(rhs, base);
        }
        ExprKind::Call { callee, args } => {
            rebase_expr(callee, base);
            for arg in args {
                rebase_expr(arg, base);
            }
        }
        ExprKind::Tuple(elems) | ExprKind::List(elems) => {
            for elem in elems {
                rebase_expr(elem, base);
            }
        }
        ExprKind::Record(fields) => {
            for field in fields {
                rebase_ident(&mut field.name, base);
                rebase_expr(&mut field.value, base);
            }
        }
        ExprKind::With { obj, fields } => {
            rebase_expr(obj, base);
            for field in fields {
                rebase_ident(&mut field.name, base);
                rebase_expr(&mut field.value, base);
            }
        }
        ExprKind::Lambda { params, body } => {
            for param in params {
                rebase_ident(&mut param.name, base);
            }
            rebase_block(body, base);
        }
        ExprKind::If { cond, then, else_ } => {
            rebase_expr(cond, base);
            rebase_block(then, base);
            if let Some(else_) = else_ {
                rebase_block(else_, base);
            }
        }
        ExprKind::Block(block) => rebase_block(block, base),
        ExprKind::Index { obj, index } => {
            rebase_expr(obj, base);
            rebase_expr(index, base);
        }
        ExprKind::Slice {
            obj, start, end, ..
        } => {
            rebase_expr(obj, base);
            for bound in start.iter_mut().chain(end.iter_mut()) {
                rebase_expr(bound, base);
            }
        }
        ExprKind::Case(case) => {
            if let Some(scrutinee) = &mut case.scrutinee {
                rebase_expr(scrutinee, base);
            }
            for branch in &mut case.branches {
                rebase_pattern(&mut branch.pattern, base);
                if let Some(guard) = &mut branch.guard {
                    rebase_expr(guard, base);
                }
                rebase_block(&mut branch.body, base);
                rebase_span(&mut branch.span, base);
            }
        }
        ExprKind::Member { obj, name } => {
            rebase_expr(obj, base);
            rebase_ident(name, base);
        }
        ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Error => {}
    }
}

fn rebase_pattern(pattern: &mut Pattern, base: usize) {
    rebase_span(&mut pattern.span, base);
    match &mut pattern.kind {
        PatternKind::Binding { name, .. } => rebase_ident(name, base),
        PatternKind::Typed { name, ty, .. } => {
            rebase_ident(name, base);
            rebase_type(ty, base);
        }
        PatternKind::Ctor(ctor) => {
            if let Some(module) = &mut ctor.module {
                rebase_ident(module, base);
            }
            rebase_ident(&mut ctor.name, base);
            for arg in &mut ctor.args {
                rebase_pattern(arg, base);
            }
            for field in &mut ctor.fields {
                if let Some(name) = &mut field.name {
                    rebase_ident(name, base);
                }
                rebase_pattern(&mut field.pattern, base);
            }
        }
        PatternKind::Tuple(elems) => {
            for elem in elems {
                rebase_pattern(elem, base);
            }
        }
        PatternKind::Wild | PatternKind::Lit(_) | PatternKind::Error => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU32, Ordering};

    static SEQ: AtomicU32 = AtomicU32::new(0);

    fn fixture(files: &[(&str, &str)]) -> (PathBuf, PathBuf) {
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("eko-module-loader-{}-{n}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for (name, source) in files {
            std::fs::write(dir.join(name), source).unwrap();
        }
        let root = dir.join("main.eko");
        (dir, root)
    }

    #[test]
    fn loads_diamond_dependencies_once() {
        let (_dir, root) = fixture(&[
            ("main.eko", "import left, right\nmain: () -> Int = 0\n"),
            ("left.eko", "import shared\nleft: Int = 1\n"),
            ("right.eko", "import shared\nright: Int = 2\n"),
            ("shared.eko", "shared: Int = 3\n"),
        ]);
        let graph = ModuleGraph::load(&root).unwrap();
        assert_eq!(graph.modules.len(), 4, "{:#?}", graph.diagnostics);
        assert!(graph.diagnostics.is_empty(), "{:#?}", graph.diagnostics);
        assert_eq!(
            graph
                .modules
                .iter()
                .filter(|module| module.name == "shared")
                .count(),
            1
        );
    }

    #[test]
    fn reports_missing_import_at_its_name() {
        let (_dir, root) = fixture(&[("main.eko", "import absent\n")]);
        let graph = ModuleGraph::load(&root).unwrap();
        assert_eq!(graph.diagnostics.len(), 1);
        let found = &graph.diagnostics[0];
        assert_eq!(found.module, graph.root);
        assert_eq!(found.diagnostic.code, codes::IO);
        let text = crate::diagnostic::render(&found.diagnostic, Some(graph.source(found.module)));
        assert!(text.contains("main.eko:1:8"), "{text}");
        assert!(text.contains("absent.eko"), "{text}");
    }

    #[test]
    fn rejects_self_and_indirect_import_cycles() {
        let (_dir, root) = fixture(&[("main.eko", "import main\n")]);
        let graph = ModuleGraph::load(&root).unwrap();
        assert!(graph
            .diagnostics
            .iter()
            .any(|d| d.diagnostic.code == codes::IMPORT_CYCLE));

        let (_dir, root) = fixture(&[
            ("main.eko", "import a\n"),
            ("a.eko", "import b\n"),
            ("b.eko", "import main\n"),
        ]);
        let graph = ModuleGraph::load(&root).unwrap();
        let diagnostic = graph
            .diagnostics
            .iter()
            .find(|d| d.diagnostic.code == codes::IMPORT_CYCLE)
            .expect("cycle diagnostic");
        assert!(diagnostic
            .diagnostic
            .message
            .contains("main → a → b → main"));
    }

    #[test]
    fn merge_rebases_spans_and_uses_dependency_order() {
        let (_dir, root) = fixture(&[
            ("main.eko", "import math\nmain: () -> Int = answer\n"),
            ("math.eko", "answer: Int = 42\n"),
        ]);
        let mut graph = ModuleGraph::load(&root).unwrap();
        let (program, diagnostics) = graph.merge_program();
        assert!(diagnostics.is_empty(), "{diagnostics:#?}");
        assert_eq!(program.decls.len(), 2);
        assert_eq!(program.decls[0].name.name, "answer");
        assert_eq!(program.decls[1].name.name, "main");
        assert_eq!(
            graph
                .decl_module(DefId(0))
                .map(|id| graph.module(id).name.as_str()),
            Some("math")
        );
        assert_eq!(graph.decl_module(DefId(1)), Some(graph.root));

        let main_name = program.decls[1].name.span;
        assert!(main_name.start >= graph.module(graph.root).span_base);
        let (source, local) = graph.localize(main_name).unwrap();
        assert_eq!(source.path, root.canonicalize().unwrap());
        assert_eq!(local, Span::new(12, 16));
    }

    #[test]
    fn duplicate_import_is_idempotent() {
        let (_dir, root) = fixture(&[
            (
                "main.eko",
                "import math, math\nimport math\nmain: () -> Int = 0\n",
            ),
            ("math.eko", "answer: Int = 42\n"),
        ]);
        let graph = ModuleGraph::load(&root).unwrap();
        assert!(graph.diagnostics.is_empty(), "{:#?}", graph.diagnostics);
        assert_eq!(graph.module(graph.root).imports.len(), 1);
    }
}
