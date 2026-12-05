//! 把各阶段串起来，供 CLI 与测试共用：
//!
//! ```text
//! Source → Lexer → Parser → AST → Name Resolution → Type Checker → Bytecode → VM
//! ```
//!
//! 词法或语法有错就停在前面（AST 不可靠，继续只会产生噪声）；名称解析与类型检查
//! 总是一起跑完，一次报出尽量多的问题。

use std::path::Path;

use crate::ast::{DeclKind, Program};
use crate::bytecode::BytecodeProgram;
use crate::check::{self, CallHints};
use crate::diagnostic::{self, codes, Diagnostic};
use crate::lexer;
use crate::lower;
use crate::parser;
use crate::resolve::{self, Resolution};
use crate::source::{LoadError, SourceFile};
use crate::span::Span;

pub struct LoadDiagnostic {
    pub code: &'static str,
    pub message: String,
}

pub fn load(path: &Path) -> Result<SourceFile, LoadDiagnostic> {
    SourceFile::load(path).map_err(|e| match e {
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
    })
}

pub struct FrontEnd {
    pub source: SourceFile,
    pub program: Program,
    pub resolution: Resolution,
    pub hints: CallHints,
    pub diagnostics: Vec<Diagnostic>,
}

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
        match &decl.kind {
            DeclKind::Func(f) if f.params.is_empty() => Ok(def.0 as u32),
            DeclKind::Func(_) => Err(Diagnostic::error(
                codes::NO_ENTRY,
                decl.span,
                "入口 `main` 不能有参数",
            )),
            _ => Err(Diagnostic::error(
                codes::NO_ENTRY,
                decl.span,
                "入口 `main` 必须是函数：`main: () -> T = ...`",
            )),
        }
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
        Ok((program, entry)) => match vm::run(&program, entry) {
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
        },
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
        assert!(err.contains("入口 `main` 不能有参数"), "{err}");
        let err = run_source("main: Int = 1\n").unwrap_err();
        assert!(err.contains("入口 `main` 必须是函数"), "{err}");
    }
}
