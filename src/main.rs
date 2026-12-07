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
mod module;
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
use driver::ModuleFrontEnd;
use span::Span;
use value::Value;
use vm::RunError;

#[derive(Parser)]
#[command(
    name = "eko",
    version,
    about = "eko 编译器：PLAN.md M0–M7 子集（模块、能力、共享 var 与效应多态）"
)]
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
    if matches!(command, Command::DumpTokens { .. }) {
        let source = match driver::load(path) {
            Ok(source) => source,
            Err(d) => {
                eprintln!("error[{}]: {}", d.code, d.message);
                return ExitCode::from(1);
            }
        };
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
        return exit(diagnostic::has_errors(&diags));
    }
    let fe = match driver::front_end_file(path) {
        Ok(fe) => fe,
        Err(d) => {
            eprintln!("error[{}]: {}", d.code, d.message);
            return ExitCode::from(1);
        }
    };
    driver::print_module_diagnostics(&fe.diagnostics, &fe.graph);
    let has_errors = diagnostic::has_errors(&fe.diagnostics);
    if matches!(command, Command::DumpAst { .. }) {
        print_stdout(&format!("{:#?}\n", fe.program));
        return exit(has_errors);
    }
    if has_errors {
        return ExitCode::from(1);
    }
    match command {
        Command::Check { .. } => ExitCode::SUCCESS,
        Command::Run { .. } => run(fe),
        Command::DumpAst { .. } => unreachable!(),
        Command::DumpBytecode { .. } => match fe.bytecode() {
            Ok((program, _)) => {
                dump_bytecode(&program);
                ExitCode::SUCCESS
            }
            Err(d) => report_module(d, &fe.graph),
        },
        Command::DumpTokens { .. } => unreachable!(),
    }
}

fn exit(has_errors: bool) -> ExitCode {
    if has_errors {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn runtime_span(fe: &ModuleFrontEnd, span: Option<Span>) -> Span {
    span.unwrap_or_else(|| Span::at(fe.graph.module(fe.graph.root).span_base))
}

fn run(fe: ModuleFrontEnd) -> ExitCode {
    let (program, entry) = match fe.bytecode() {
        Ok(it) => it,
        Err(d) => return report_module(d, &fe.graph),
    };
    let args = match fe.entry_args() {
        Ok(args) => args,
        Err(d) => return report_module(d, &fe.graph),
    };
    match vm::run_with_args(&program, entry, args) {
        Ok(value) => {
            if value != Value::Unit {
                print_stdout(&format!("{value}\n"));
            }
            ExitCode::SUCCESS
        }
        Err(RunError::Runtime { message, span }) => report_module(
            Diagnostic::error(codes::RUNTIME, runtime_span(&fe, span), message),
            &fe.graph,
        ),
        // VM 中止（`/ 0`、越界、assert 失败、abort）：独立的用户诊断，退出码 1。
        Err(RunError::Panic { message, span }) => report_module(
            Diagnostic::panic(codes::PANIC, runtime_span(&fe, span), message),
            &fe.graph,
        ),
        Err(RunError::Internal { message, span }) => report_module(
            Diagnostic::internal(codes::INTERNAL, Some(runtime_span(&fe, span)), message),
            &fe.graph,
        ),
    }
}

/// 程序输出与调试转储。管道提前关闭（`| head`）不是错误，不 panic。
fn print_stdout(text: &str) {
    let _ = std::io::stdout().write_all(text.as_bytes());
}

/// 打印一条多模块诊断：用户错误退出码 1，内部错误 101。
fn report_module(d: Diagnostic, graph: &module::ModuleGraph) -> ExitCode {
    eprint!(
        "{}",
        diagnostic::render_with(&d, |span| graph.localize(span))
    );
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
