//! 把各阶段串起来，供 CLI 与测试共用：
//!
//! ```text
//! Source → Lexer → Parser → AST → Name Resolution → Type Checker → Bytecode → VM
//! ```
//!
//! 词法或语法有错就停在前面（AST 不可靠，继续只会产生噪声）；名称解析与类型检查
//! 总是一起跑完，一次报出尽量多的问题。

use std::path::Path;

use crate::ast::{CapabilityKind, Decl, DeclKind, Program, TypeKind};
use crate::bytecode::BytecodeProgram;
use crate::check::{self, CallHints};
use crate::diagnostic::{self, codes, Diagnostic};
#[cfg(test)]
use crate::lexer;
use crate::lower;
use crate::module::ModuleGraph;
#[cfg(test)]
use crate::parser;
use crate::resolve::{self, Resolution};
use crate::source::{LoadError, SourceFile};
use crate::span::Span;
use crate::value::Value;

#[derive(Debug)]
pub struct LoadDiagnostic {
    pub code: &'static str,
    pub message: String,
}

fn load_error(path: &Path, error: LoadError) -> LoadDiagnostic {
    match error {
        LoadError::NotFound => LoadDiagnostic {
            code: codes::IO,
            message: format!("文件不存在：`{}`", path.display()),
        },
        LoadError::Io(e) => LoadDiagnostic {
            code: codes::IO,
            message: format!("无法读取 `{}`：{e}", path.display()),
        },
        LoadError::InvalidUtf8 => LoadDiagnostic {
            code: codes::INVALID_UTF8,
            message: format!("不是合法的 UTF-8 文本：`{}`", path.display()),
        },
    }
}

pub fn load(path: &Path) -> Result<SourceFile, LoadDiagnostic> {
    SourceFile::load(path).map_err(|error| load_error(path, error))
}

#[cfg(test)]
pub struct FrontEnd {
    pub source: SourceFile,
    pub program: Program,
    pub resolution: Resolution,
    pub hints: CallHints,
    pub diagnostics: Vec<Diagnostic>,
}

pub struct ModuleFrontEnd {
    pub graph: ModuleGraph,
    pub program: Program,
    pub resolution: Resolution,
    pub hints: CallHints,
    pub diagnostics: Vec<Diagnostic>,
}

/// 从入口路径加载、合并并检查全部可达模块。
pub fn front_end_file(path: &Path) -> Result<ModuleFrontEnd, LoadDiagnostic> {
    let graph = ModuleGraph::load(path).map_err(|error| load_error(path, error))?;
    Ok(front_end_modules(graph))
}

pub fn front_end_modules(mut graph: ModuleGraph) -> ModuleFrontEnd {
    let (program, mut diagnostics) = graph.merge_program();
    let mut resolution = Resolution::default();
    let mut hints = CallHints::default();
    let mut program = program;
    if !diagnostic::has_errors(&diagnostics) {
        resolution = resolve::resolve_modules(&mut program, &graph);
        diagnostics.extend(resolution.diagnostics.iter().cloned());
        let (checked, call_hints) = check::check_with_hints(&program, &resolution);
        diagnostics.extend(checked);
        hints = call_hints;
    }
    ModuleFrontEnd {
        graph,
        program,
        resolution,
        hints,
        diagnostics,
    }
}

fn entry_capabilities(decl: &Decl) -> Result<Vec<CapabilityKind>, Diagnostic> {
    let DeclKind::Func(func) = &decl.kind else {
        return Err(Diagnostic::error(
            codes::NO_ENTRY,
            decl.span,
            "入口 `main` 必须是函数：`main: () -> T = ...`",
        ));
    };
    let mut capabilities = Vec::new();
    for param in &func.params {
        let capability = match &param.ty.kind {
            TypeKind::Name(name) => match CapabilityKind::from_root_name(&name.name) {
                Some(capability) => capability,
                None => {
                    return Err(Diagnostic::error(
                        codes::NO_ENTRY,
                        param.ty.span,
                        "入口参数必须是运行时根能力（`Out` / `In` / `Fs`）；`File` 只能由 `Fs.open` 创建",
                    ))
                }
            },
            _ => {
                return Err(Diagnostic::error(
                    codes::NO_ENTRY,
                    param.ty.span,
                    "入口参数必须是运行时根能力（`Out` / `In` / `Fs`）；按类型匹配，参数名任意",
                ))
            }
        };
        if capabilities.contains(&capability) {
            return Err(Diagnostic::error(
                codes::NO_ENTRY,
                param.ty.span,
                format!(
                    "根能力 `{}` 重复声明；每种能力最多一个入口参数",
                    capability.name()
                ),
            ));
        }
        capabilities.push(capability);
    }
    Ok(capabilities)
}

impl ModuleFrontEnd {
    pub fn entry(&self) -> Result<u32, Diagnostic> {
        let Some(def) = self.resolution.own_top(self.graph.root, "main") else {
            return Err(Diagnostic::error(
                codes::NO_ENTRY,
                Span::at(self.graph.module(self.graph.root).span_base),
                "`eko run` 需要入口模块的 `main`，参数只能是运行时根能力",
            ));
        };
        let decl = &self.program.decls[def.0];
        entry_capabilities(decl)?;
        Ok(def.0 as u32)
    }

    pub fn entry_args(&self) -> Result<Vec<Value>, Diagnostic> {
        let def = self.entry()?;
        Ok(entry_capabilities(&self.program.decls[def as usize])?
            .into_iter()
            .map(Value::Capability)
            .collect())
    }

    pub fn bytecode(&self) -> Result<(BytecodeProgram, u32), Diagnostic> {
        let entry = self.entry()?;
        let (mut program, internal) =
            lower::lower_with_hints(&self.program, &self.resolution, &self.hints);
        if let Some(d) = internal.into_iter().next() {
            return Err(d);
        }
        program.entry = Some(entry);
        Ok((program, entry))
    }

    /// M7a 只负责收集和归属；Test 能力与隔离执行留给后续里程碑。
    #[allow(dead_code)] // eko test 在 Test 能力就绪后消费这个稳定收集入口。
    pub fn test_functions(&self) -> Vec<u32> {
        let mut tests = Vec::new();
        for module in self.graph.reachable() {
            for index in self.graph.module(module).decl_range.clone() {
                let decl = &self.program.decls[index];
                if decl.name.name.starts_with("test_") && matches!(decl.kind, DeclKind::Func(_)) {
                    tests.push(index as u32);
                }
            }
        }
        tests
    }
}

#[cfg(test)]
pub fn front_end(source: SourceFile) -> FrontEnd {
    let (tokens, mut diagnostics) = lexer::lex(&source.text);
    let (mut program, parse_diags) = parser::parse(tokens);
    diagnostics.extend(parse_diags);
    let mut resolution = Resolution::default();
    let mut hints = CallHints::default();
    if !diagnostic::has_errors(&diagnostics) {
        resolution = resolve::resolve(&mut program);
        diagnostics.extend(resolution.diagnostics.iter().cloned());
        let (checked, call_hints) = check::check_with_hints(&program, &resolution);
        diagnostics.extend(checked);
        hints = call_hints;
    }
    FrontEnd {
        source,
        program,
        resolution,
        hints,
        diagnostics,
    }
}

#[cfg(test)]
impl FrontEnd {
    /// `eko run` 的入口：无参数的 `main` 函数，返回它的 `DefId`。
    pub fn entry(&self) -> Result<u32, Diagnostic> {
        let Some(&def) = self.resolution.top.get("main") else {
            return Err(Diagnostic::error(
                codes::NO_ENTRY,
                Span::default(),
                "`eko run` 需要入口函数 `main: () -> T = ...`",
            ));
        };
        let decl = &self.program.decls[def.0];
        entry_capabilities(decl)?;
        Ok(def.0 as u32)
    }

    #[cfg(test)]
    fn entry_args(&self) -> Result<Vec<Value>, Diagnostic> {
        let def = self.entry()?;
        Ok(entry_capabilities(&self.program.decls[def as usize])?
            .into_iter()
            .map(Value::Capability)
            .collect())
    }

    /// 字节码 + 入口下标。调用前应确认 `diagnostics` 没有错误。
    /// 代码生成内部的断言失败也走 `Diagnostic`，级别 `Internal`（编译器 bug）。
    pub fn bytecode(&self) -> Result<(BytecodeProgram, u32), Diagnostic> {
        let entry = self.entry()?;
        let (mut program, internal) =
            lower::lower_with_hints(&self.program, &self.resolution, &self.hints);
        if let Some(d) = internal.into_iter().next() {
            return Err(d);
        }
        program.entry = Some(entry);
        Ok((program, entry))
    }
}

/// 源码文本 → 字节码（文件名固定为 `test.eko`）。有任何错误诊断都返回它们。
#[cfg(test)]
pub fn compile_source(src: &str) -> Result<(BytecodeProgram, u32), Vec<Diagnostic>> {
    let fe = front_end(SourceFile::new(
        std::path::PathBuf::from("test.eko"),
        src.to_string(),
    ));
    if diagnostic::has_errors(&fe.diagnostics) {
        return Err(fe.diagnostics);
    }
    fe.bytecode().map_err(|d| vec![d])
}

/// 源码文本 → 执行 `main` 的结果。诊断渲染成文本，方便断言。
#[cfg(test)]
pub fn run_source(src: &str) -> Result<crate::value::Value, String> {
    use crate::vm::{self, RunError};
    let source = SourceFile::new(std::path::PathBuf::from("test.eko"), src.to_string());
    let fe = front_end(source);
    if diagnostic::has_errors(&fe.diagnostics) {
        return Err(render_all(&fe.diagnostics, &fe.source));
    }
    match fe.bytecode() {
        Err(d) => Err(render_all(&[d], &fe.source)),
        Ok((program, entry)) => {
            let args = match fe.entry_args() {
                Ok(args) => args,
                Err(d) => return Err(render_all(&[d], &fe.source)),
            };
            match vm::run_with_args(&program, entry, args) {
                Ok(value) => Ok(value),
                Err(RunError::Runtime { message, span }) => Err(render_all(
                    &[Diagnostic::error(
                        codes::RUNTIME,
                        span.unwrap_or_default(),
                        message,
                    )],
                    &fe.source,
                )),
                Err(RunError::Panic { message, span }) => Err(render_all(
                    &[Diagnostic::panic(
                        codes::PANIC,
                        span.unwrap_or_default(),
                        message,
                    )],
                    &fe.source,
                )),
                Err(RunError::Internal { message, span }) => Err(render_all(
                    &[Diagnostic::internal(codes::INTERNAL, span, message)],
                    &fe.source,
                )),
            }
        }
    }
}

#[cfg(test)]
fn render_all(diagnostics: &[Diagnostic], source: &SourceFile) -> String {
    diagnostics
        .iter()
        .map(|d| diagnostic::render(d, Some(source)))
        .collect()
}

pub fn print_diagnostics(diagnostics: &[Diagnostic], source: &SourceFile) {
    for d in diagnostics {
        eprint!("{}", diagnostic::render(d, Some(source)));
    }
}

pub fn print_module_diagnostics(diagnostics: &[Diagnostic], graph: &ModuleGraph) {
    for diagnostic in diagnostics {
        eprint!(
            "{}",
            diagnostic::render_with(diagnostic, |span| graph.localize(span))
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    #[test]
    fn stops_after_parse_errors_without_cascade() {
        let fe = front_end(SourceFile::new(
            PathBuf::from("t.eko"),
            "f: () -> Int =\n    x +\n".to_string(),
        ));
        assert_eq!(fe.diagnostics.len(), 1);
        assert_eq!(fe.diagnostics[0].code, codes::SYNTAX);
    }

    #[test]
    fn module_test_collection_uses_only_reachable_modules() {
        let dir =
            std::env::temp_dir().join(format!("eko-driver-module-tests-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("main.eko"),
            "import lib\nmain: () -> Int = 0\ntest_root: () -> Int = 0\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("lib.eko"),
            "main: () -> Int = 99\ntest_lib: () -> Int = 0\n",
        )
        .unwrap();
        std::fs::write(dir.join("other.eko"), "test_other: () -> Int = 0\n").unwrap();
        let fe = front_end_file(&dir.join("main.eko")).unwrap();
        assert!(fe.diagnostics.is_empty(), "{:#?}", fe.diagnostics);
        let mut names: Vec<_> = fe
            .test_functions()
            .into_iter()
            .map(|def| fe.program.decls[def as usize].name.name.as_str())
            .collect();
        names.sort_unstable();
        assert_eq!(names, ["test_lib", "test_root"]);
    }

    #[test]
    fn run_source_reports_errors_and_results() {
        assert_eq!(
            run_source("main: () -> Int = 6 * 7\n").unwrap().to_string(),
            "42"
        );
        let err = run_source("main: () -> Int = nope\n").unwrap_err();
        assert!(err.contains("error[E2002]: 未定义的名字 `nope`"), "{err}");
        assert!(err.contains("  --> test.eko:1:19\n"), "{err}");
        let err = run_source("f: () -> Int = 1\n").unwrap_err();
        assert!(
            err.contains("error[E0003]: `eko run` 需要入口函数"),
            "{err}"
        );
        let err = run_source("main: (x: Int) -> Int = x\n").unwrap_err();
        assert!(err.contains("入口参数必须是运行时根能力"), "{err}");
        let err = run_source("main: Int = 1\n").unwrap_err();
        assert!(err.contains("入口 `main` 必须是函数"), "{err}");
    }
}
