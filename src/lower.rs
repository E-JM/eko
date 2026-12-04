//! 已检查的 AST → 字节码。只有在没有任何错误诊断时才会运行；这里若遇到不该出现的节点，
//! 记一条 `Level::Internal` 诊断（编译器 bug），不 panic。
//!
//! 顶层值绑定编译成零参数的 thunk：引用处发 `CallValue`。VM 在一次执行中缓存结果，
//! 避免共享的纯值依赖被指数级重复求值。

use std::rc::Rc;

use num_bigint::BigInt;

use crate::ast::*;
use crate::bytecode::{BytecodeProgram, Chunk, Instr};
use crate::diagnostic::{codes, Diagnostic};
use crate::resolve::Resolution;
use crate::span::Span;
use crate::value::Value;

pub fn lower(program: &Program, resolution: &Resolution) -> (BytecodeProgram, Vec<Diagnostic>) {
    let mut diagnostics = Vec::new();
    let mut functions = Vec::with_capacity(program.decls.len());
    for decl in &program.decls {
        let mut b = FuncBuilder::new(
            &decl.name.name,
            &program.decls,
            resolution,
            &mut diagnostics,
        );
        match &decl.kind {
            DeclKind::Func(f) => {
                b.n_params = f.params.len() as u32;
                for p in &f.params {
                    if let Some(local) = p.local {
                        b.slot(local);
                    }
                }
                b.block(&f.body);
            }
            DeclKind::Binding(binding) => b.block(&binding.init),
            DeclKind::Error => b.const_(Value::Unit, decl.span),
        }
        b.emit(Instr::Return, decl.span);
        functions.push(b.finish());
    }
    (
        BytecodeProgram {
            functions,
            entry: None,
        },
        diagnostics,
    )
}

struct FuncBuilder<'a> {
    name: String,
    n_params: u32,
    code: Vec<Instr>,
    spans: Vec<Span>,
    constants: Vec<Value>,
    /// `LocalId` → 本函数内的槽号；按首次出现顺序分配（参数最先）。
    slots: Vec<Option<u32>>,
    next_slot: u32,
    decls: &'a [Decl],
    resolution: &'a Resolution,
    diagnostics: &'a mut Vec<Diagnostic>,
}

impl<'a> FuncBuilder<'a> {
    fn new(
        name: &str,
        decls: &'a [Decl],
        resolution: &'a Resolution,
        diagnostics: &'a mut Vec<Diagnostic>,
    ) -> FuncBuilder<'a> {
        FuncBuilder {
            name: name.to_string(),
            n_params: 0,
            code: Vec::new(),
            spans: Vec::new(),
            constants: Vec::new(),
            slots: vec![None; resolution.locals.len()],
            next_slot: 0,
            decls,
            resolution,
            diagnostics,
        }
    }

    fn finish(self) -> Chunk {
        Chunk {
            name: self.name,
            params: self.n_params,
            n_locals: self.next_slot,
            code: self.code,
            spans: self.spans,
            constants: self.constants,
        }
    }

    fn internal(&mut self, span: Span, message: impl Into<String>) {
        self.diagnostics
            .push(Diagnostic::internal(codes::INTERNAL, Some(span), message));
    }

    fn emit(&mut self, instr: Instr, span: Span) {
        self.code.push(instr);
        self.spans.push(span);
    }

    /// 发一条跳转占位，返回它在 `code` 里的下标以便回填。
    fn emit_jump(&mut self, instr: Instr, span: Span) -> usize {
        let at = self.code.len();
        self.emit(instr, span);
        at
    }

    fn patch(&mut self, at: usize) {
        let target = self.code.len() as u32;
        match &mut self.code[at] {
            Instr::Jump(t) | Instr::JumpIfFalse(t) => *t = target,
            other => {
                let message = format!("回填的位置不是跳转：{other}");
                self.internal(Span::default(), message)
            }
        }
    }

    fn const_(&mut self, value: Value, span: Span) {
        let idx = match self.constants.iter().position(|c| *c == value) {
            Some(i) => i as u32,
            None => {
                self.constants.push(value);
                (self.constants.len() - 1) as u32
            }
        };
        self.emit(Instr::Const(idx), span);
    }

    /// 参数或绑定的槽号：首次出现时分配下一个槽。
    fn slot(&mut self, local: LocalId) -> u32 {
        match self.slots[local.0] {
            Some(s) => s,
            None => {
                let s = self.next_slot;
                self.next_slot += 1;
                self.slots[local.0] = Some(s);
                s
            }
        }
    }

    /// 局部变量引用：槽号必须已经由参数或更早的绑定分配。
    fn existing_slot(&mut self, local: LocalId, span: Span) -> u32 {
        match self.slots[local.0] {
            Some(s) => s,
            None => {
                let name = self.resolution.locals[local.0].name.clone();
                self.internal(span, format!("局部变量 `{name}` 还没有槽位"));
                u32::MAX
            }
        }
    }

    fn block(&mut self, block: &Block) {
        let last = block.items.len().checked_sub(1);
        for (i, item) in block.items.iter().enumerate() {
            match item {
                BlockItem::Let(l) => {
                    self.expr(&l.init);
                    match l.local {
                        Some(local) => {
                            let slot = self.slot(local);
                            self.emit(Instr::StoreLocal(slot), l.span);
                        }
                        None => self.internal(l.span, "绑定没有经过名称解析"),
                    }
                }
                BlockItem::Expr(e) => {
                    if Some(i) != last {
                        self.internal(e.span, "表达式语句不应进入代码生成");
                    }
                    self.expr(e);
                }
            }
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Lit(Lit::Int(text)) => match text.parse::<BigInt>() {
                Ok(n) => self.const_(Value::Int(n), e.span),
                Err(_) => self.internal(e.span, format!("非法整数字面量 `{text}`")),
            },
            ExprKind::Lit(Lit::Bool(b)) => self.const_(Value::Bool(*b), e.span),
            ExprKind::Lit(Lit::Unit) => self.const_(Value::Unit, e.span),
            ExprKind::Lit(Lit::Str(parts)) => {
                let mut text = String::new();
                for part in parts {
                    match part {
                        StrPart::Text(s) => text.push_str(s),
                        StrPart::Interp(_) => self.internal(e.span, "字符串插值不应进入代码生成"),
                    }
                }
                self.const_(Value::Str(Rc::from(text.as_str())), e.span)
            }
            ExprKind::Lit(Lit::Char(_)) => self.internal(e.span, "Char 字面量不应进入代码生成"),
            ExprKind::Name(_) => self.internal(e.span, "名字没有经过名称解析"),
            ExprKind::Var(Var::Local(local)) => {
                let slot = self.existing_slot(*local, e.span);
                self.emit(Instr::LoadLocal(slot), e.span);
            }
            ExprKind::Var(Var::Top(def)) => {
                if matches!(self.decls[def.0].kind, DeclKind::Binding(_)) {
                    self.emit(
                        Instr::CallValue {
                            target: def.0 as u32,
                        },
                        e.span,
                    );
                } else {
                    let name = self.decls[def.0].name.name.clone();
                    self.internal(e.span, format!("函数 `{name}` 作为值不应进入代码生成"));
                }
            }
            ExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            } => {
                self.expr(operand);
                self.emit(Instr::Neg, e.span);
            }
            ExprKind::Binary { op, lhs, rhs } => self.binary(e.span, *op, lhs, rhs),
            ExprKind::Call { callee, args } => match callee.kind {
                ExprKind::Var(Var::Top(def))
                    if matches!(self.decls[def.0].kind, DeclKind::Func(_)) =>
                {
                    for arg in args {
                        self.expr(arg);
                    }
                    self.emit(
                        Instr::Call {
                            target: def.0 as u32,
                            argc: args.len() as u32,
                        },
                        e.span,
                    );
                }
                _ => self.internal(e.span, "只支持直接调用顶层函数"),
            },
            ExprKind::If { cond, then, else_ } => {
                self.expr(cond);
                let to_else = self.emit_jump(Instr::JumpIfFalse(0), e.span);
                self.block(then);
                let to_end = self.emit_jump(Instr::Jump(0), e.span);
                self.patch(to_else);
                match else_ {
                    Some(block) => self.block(block),
                    None => self.const_(Value::Unit, e.span),
                }
                self.patch(to_end);
            }
            ExprKind::Block(inner) => self.block(inner),
            ExprKind::Member { .. } => self.internal(e.span, "字段访问不应进入代码生成"),
            ExprKind::Error => self.internal(e.span, "错误节点不应进入代码生成"),
        }
    }

    fn binary(&mut self, span: Span, op: BinaryOp, lhs: &Expr, rhs: &Expr) {
        let simple = match op {
            BinaryOp::Add => Instr::Add,
            BinaryOp::Sub => Instr::Sub,
            BinaryOp::Mul => Instr::Mul,
            BinaryOp::Eq => Instr::Eq,
            BinaryOp::Ne => Instr::Ne,
            BinaryOp::Lt => Instr::Lt,
            BinaryOp::Gt => Instr::Gt,
            BinaryOp::Le => Instr::Le,
            BinaryOp::Ge => Instr::Ge,
            BinaryOp::And => {
                // 短路：a && b ≡ if a: b else: False
                self.expr(lhs);
                let to_false = self.emit_jump(Instr::JumpIfFalse(0), span);
                self.expr(rhs);
                let to_end = self.emit_jump(Instr::Jump(0), span);
                self.patch(to_false);
                self.const_(Value::Bool(false), span);
                self.patch(to_end);
                return;
            }
            BinaryOp::Or => {
                // 短路：a || b ≡ if a: True else: b
                self.expr(lhs);
                let to_rhs = self.emit_jump(Instr::JumpIfFalse(0), span);
                self.const_(Value::Bool(true), span);
                let to_end = self.emit_jump(Instr::Jump(0), span);
                self.patch(to_rhs);
                self.expr(rhs);
                self.patch(to_end);
                return;
            }
            BinaryOp::Div | BinaryOp::Rem | BinaryOp::Pow => {
                self.internal(span, format!("运算符 `{}` 不应进入代码生成", op.symbol()));
                return;
            }
        };
        self.expr(lhs);
        self.expr(rhs);
        self.emit(simple, span);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::check;
    use crate::diagnostic::has_errors;
    use crate::lexer::lex;
    use crate::parser::parse;
    use crate::resolve::resolve;

    fn lower_ok(src: &str) -> BytecodeProgram {
        let (tokens, mut diags) = lex(src);
        let (mut program, parse_diags) = parse(tokens);
        diags.extend(parse_diags);
        let resolution = resolve(&mut program);
        diags.extend(resolution.diagnostics.iter().cloned());
        diags.extend(check(&program, &resolution));
        assert!(!has_errors(&diags), "{diags:#?}");
        let (bytecode, internal) = lower(&program, &resolution);
        assert!(internal.is_empty(), "{internal:#?}");
        bytecode
    }

    #[test]
    fn double_compiles_to_load_mul() {
        let bc = lower_ok("double: (x: Int) -> Int = x * 2\n");
        assert_eq!(bc.functions.len(), 1);
        let chunk = &bc.functions[0];
        assert_eq!(
            (chunk.name.as_str(), chunk.params, chunk.n_locals),
            ("double", 1, 1)
        );
        assert_eq!(
            chunk.code,
            vec![
                Instr::LoadLocal(0),
                Instr::Const(0),
                Instr::Mul,
                Instr::Return
            ]
        );
        assert_eq!(chunk.constants, vec![Value::Int(2.into())]);
    }

    #[test]
    fn value_bindings_are_thunks_and_short_circuit_uses_jumps() {
        let bc = lower_ok("big: Int = 10\nf: (a: Bool, b: Bool) -> Bool = a && b || a\n");
        let big = &bc.functions[0];
        assert_eq!((big.params, big.n_locals), (0, 0));
        assert_eq!(big.code, vec![Instr::Const(0), Instr::Return]);
        let f = &bc.functions[1];
        assert_eq!(f.n_locals, 2);
        // a && b || a，按 pc：
        //   0 load a; 1 jump_if_false 4; 2 load b; 3 jump 5; 4 false     ← a && b，值落在 5 之前
        //   5 jump_if_false 8; 6 true; 7 jump 9; 8 load a                 ← (...) || a
        assert_eq!(
            f.code,
            vec![
                Instr::LoadLocal(0),
                Instr::JumpIfFalse(4),
                Instr::LoadLocal(1),
                Instr::Jump(5),
                Instr::Const(0),
                Instr::JumpIfFalse(8),
                Instr::Const(1),
                Instr::Jump(9),
                Instr::LoadLocal(0),
                Instr::Return,
            ]
        );
        assert_eq!(f.constants, vec![Value::Bool(false), Value::Bool(true)]);
    }

    #[test]
    fn top_level_value_references_use_the_memoized_instruction() {
        let bc = lower_ok("x: Int = 1\nf: () -> Int = x + x\n");
        assert_eq!(bc.functions[1].code[0], Instr::CallValue { target: 0 });
        assert_eq!(bc.functions[1].code[1], Instr::CallValue { target: 0 });
    }

    #[test]
    fn if_without_else_pushes_unit() {
        let bc = lower_ok("f: (a: Bool) -> () =\n    if a:\n        ()\n");
        assert_eq!(
            bc.functions[0].code,
            vec![
                Instr::LoadLocal(0),
                Instr::JumpIfFalse(4),
                Instr::Const(0),
                Instr::Jump(5),
                Instr::Const(0),
                Instr::Return
            ]
        );
    }
}
