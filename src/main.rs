//! `eko` 命令行：`check` / `run`，外加开发期调试子命令 `dump-tokens` / `dump-ast` / `dump-bytecode`
//! （它们不是语言规范的一部分）。
//!
//! 退出码：0 成功；1 用户源码错误（含运行时错误）；101 编译器内部错误。
//! 任何路径都不 `panic!`；即使有漏网的内部断言，panic hook 也只打印一行而不打印 backtrace。

#![forbid(unsafe_code)]

mod ast;
mod bytecode;
mod check;
mod diagnostic;
mod driver;
mod lexer;
mod lower;
mod parser;
mod resolve;
mod source;
mod span;
mod token;
mod types;
mod value;
mod vm;

use std::fmt::Write as FmtWrite;
use std::io::Write as IoWrite;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand};

use diagnostic::{codes, Diagnostic, Level};
use driver::FrontEnd;
use source::SourceFile;
use value::Value;
use vm::RunError;

#[derive(Parser)]
#[command(name = "eko", version, about = "eko 编译器：MVP 子集（PLAN.md M0–M4）")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    /// 检查源码并输出诊断，不执行
    Check { path: PathBuf },
    /// 编译到字节码并执行入口 main；返回值不是 () 时打印它（开发期工具行为）
    Run { path: PathBuf },
    /// 调试：输出 token 流
    DumpTokens { path: PathBuf },
    /// 调试：输出 AST
    DumpAst { path: PathBuf },
    /// 调试：输出字节码
    DumpBytecode { path: PathBuf },
}

impl Command {
    fn path(&self) -> &Path {
        match self {
            Command::Check { path }
            | Command::Run { path }
            | Command::DumpTokens { path }
            | Command::DumpAst { path }
            | Command::DumpBytecode { path } => path,
        }
    }
}

fn main() -> ExitCode {
    std::panic::set_hook(Box::new(|info| {
        eprintln!(
            "internal error[{}]: 编译器内部断言失败（这是编译器 bug，不是源码错误）：{info}",
            codes::INTERNAL
        );
    }));
    let cli = Cli::parse();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| dispatch(&cli.command)));
    result.unwrap_or(ExitCode::from(101))
}

fn dispatch(command: &Command) -> ExitCode {
    let path = command.path();
    let source = match driver::load(path) {
        Ok(source) => source,
        Err(d) => {
            eprintln!("error[{}]: {}", d.code, d.message);
            return ExitCode::from(1);
        }
    };
    match command {
        Command::Check { .. } => {
            let fe = driver::front_end(source);
            driver::print_diagnostics(&fe.diagnostics, &fe.source);
            exit(diagnostic::has_errors(&fe.diagnostics))
        }
        Command::Run { .. } => run(source),
        Command::DumpTokens { .. } => {
            let (tokens, diags) = lexer::lex(&source.text);
            let mut out = String::new();
            for t in &tokens {
                let (line, col) = source.line_col(t.span.start);
                let _ = writeln!(
                    out,
                    "{:>4}..{:<4} {:>3}:{:<3} {:?}",
                    t.span.start, t.span.end, line, col, t.kind
                );
            }
            print_stdout(&out);
            driver::print_diagnostics(&diags, &source);
            exit(diagnostic::has_errors(&diags))
        }
        Command::DumpAst { .. } => {
            let fe = driver::front_end(source);
            print_stdout(&format!("{:#?}\n", fe.program));
            driver::print_diagnostics(&fe.diagnostics, &fe.source);
            exit(diagnostic::has_errors(&fe.diagnostics))
        }
        Command::DumpBytecode { .. } => {
            let fe = driver::front_end(source);
            driver::print_diagnostics(&fe.diagnostics, &fe.source);
            if diagnostic::has_errors(&fe.diagnostics) {
                return ExitCode::from(1);
            }
            match fe.bytecode() {
                Ok((program, _)) => dump_bytecode(&program),
                Err(d) => return report(d, &fe.source),
            }
            ExitCode::SUCCESS
        }
    }
}

fn exit(has_errors: bool) -> ExitCode {
    if has_errors {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn run(source: SourceFile) -> ExitCode {
    let fe: FrontEnd = driver::front_end(source);
    driver::print_diagnostics(&fe.diagnostics, &fe.source);
    if diagnostic::has_errors(&fe.diagnostics) {
        return ExitCode::from(1);
    }
    let (program, entry) = match fe.bytecode() {
        Ok(it) => it,
        Err(d) => return report(d, &fe.source),
    };
    match vm::run(&program, entry) {
        Ok(value) => {
            if value != Value::Unit {
                print_stdout(&format!("{value}\n"));
            }
            ExitCode::SUCCESS
        }
        Err(RunError::Runtime { message, span }) => report(
            Diagnostic::error(codes::RUNTIME, span.unwrap_or_default(), message),
            &fe.source,
        ),
        // VM 中止（`/ 0`、越界、assert 失败、abort）：独立的用户诊断，退出码 1。
        Err(RunError::Panic { message, span }) => report(
            Diagnostic::panic(codes::PANIC, span.unwrap_or_default(), message),
            &fe.source,
        ),
        Err(RunError::Internal { message, span }) => report(
            Diagnostic::internal(codes::INTERNAL, span, message),
            &fe.source,
        ),
    }
}

/// 程序输出与调试转储。管道提前关闭（`| head`）不是错误，不 panic。
fn print_stdout(text: &str) {
    let _ = std::io::stdout().write_all(text.as_bytes());
}

/// 打印一条诊断：用户错误退出码 1，内部错误 101。
fn report(d: Diagnostic, source: &SourceFile) -> ExitCode {
    eprint!("{}", diagnostic::render(&d, Some(source)));
    if d.level == Level::Internal {
        ExitCode::from(101)
    } else {
        ExitCode::from(1)
    }
}

fn dump_bytecode(program: &bytecode::BytecodeProgram) {
    let mut out = String::new();
    for (i, chunk) in program.functions.iter().enumerate() {
        let _ = writeln!(
            out,
            "== fn{i} {} (params {}, locals {})",
            chunk.name, chunk.params, chunk.n_locals
        );
        for (pc, (instr, span)) in chunk.code.iter().zip(&chunk.spans).enumerate() {
            let _ = writeln!(out, "  {pc:>4} {}..{} {instr}", span.start, span.end);
        }
        if !chunk.constants.is_empty() {
            let _ = writeln!(out, "  constants: {:?}", chunk.constants);
        }
    }
    print_stdout(&out);
}
