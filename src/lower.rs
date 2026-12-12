//! 已检查的 AST → 字节码。只有在没有任何错误诊断时才会运行；这里若遇到不该出现的节点，
//! 记一条 `Level::Internal` 诊断（编译器 bug），不 panic。
//!
//! 顶层值绑定编译成零参数的 thunk：引用处发 `CallValue`。VM 在一次执行中缓存结果，
//! 避免共享的纯值依赖被指数级重复求值。
//!
//! lambda 编译成独立的 chunk（排在所有顶层声明之后），捕获按 `LocalId` 顺序住在参数
//! 之后的槽位；创建点发 `MakeClosure`。尾位置的直接 / 间接调用发 `TailCall` /
//! `TailCallIndirect`，VM 复用当前帧；值绑定的 thunk 不发尾调用（帧要写着值缓存）。

use std::collections::HashSet;
use std::rc::Rc;

use num_bigint::BigInt;

use crate::ast::*;
use crate::bytecode::{BytecodeProgram, Chunk, Instr};
use crate::check::{CallHints, CallTarget};
use crate::diagnostic::{codes, Diagnostic};
use crate::resolve::{LocalKind, Resolution, TypeOwner};
use crate::span::Span;
use crate::value::Value;

#[cfg(test)]
pub fn lower(program: &Program, resolution: &Resolution) -> (BytecodeProgram, Vec<Diagnostic>) {
    lower_with_hints(program, resolution, &CallHints::default())
}

pub fn lower_with_hints(
    program: &Program,
    resolution: &Resolution,
    hints: &CallHints,
) -> (BytecodeProgram, Vec<Diagnostic>) {
    let mut diagnostics = Vec::new();
    let mut lambdas: Vec<Chunk> = Vec::new();
    let mut functions = Vec::with_capacity(program.decls.len());
    for (index, decl) in program.decls.iter().enumerate() {
        let mut b = FuncBuilder::new(
            DefId(index),
            &decl.name.name,
            program.decls.len(),
            &program.decls,
            resolution,
            hints,
            &mut diagnostics,
            &mut lambdas,
        );
        match &decl.kind {
            DeclKind::Func(f) => {
                b.n_params = f.params.len() as u32;
                for p in &f.params {
                    if let Some(local) = p.local {
                        b.slot(local);
                    }
                }
                b.block(&f.body, true);
            }
            // 值 thunk 的帧返回时要写缓存，不用尾调用复用（见模块文档）。
            DeclKind::Binding(binding) => b.block(&binding.init, false),
            // 类型声明没有代码；错误声明不会被执行（有诊断时不进入运行）。
            DeclKind::Type(_) | DeclKind::Alias(_) | DeclKind::Opaque(_) | DeclKind::Error => {
                b.const_(Value::Unit, decl.span)
            }
        }
        b.emit(Instr::Return, decl.span);
        functions.push(b.finish());
    }
    functions.append(&mut lambdas);
    (
        BytecodeProgram {
            functions,
            entry: None,
        },
        diagnostics,
    )
}

struct FuncBuilder<'a> {
    current: DefId,
    name: String,
    n_params: u32,
    n_captures: u32,
    code: Vec<Instr>,
    spans: Vec<Span>,
    constants: Vec<Value>,
    /// `LocalId` → 本函数内的槽号；按首次出现顺序分配（参数最先，捕获其次）。
    slots: Vec<Option<u32>>,
    next_slot: u32,
    /// 顶层声明数：lambda chunk 排在它们之后，下标 = decl_count + lambdas 里的位置。
    decl_count: usize,
    decls: &'a [Decl],
    resolution: &'a Resolution,
    hints: &'a CallHints,
    diagnostics: &'a mut Vec<Diagnostic>,
    /// 编译过程中发现的 lambda chunk，按完成顺序追加（嵌套的先于外层的完成）。
    lambdas: &'a mut Vec<Chunk>,
}

impl<'a> FuncBuilder<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        current: DefId,
        name: &str,
        decl_count: usize,
        decls: &'a [Decl],
        resolution: &'a Resolution,
        hints: &'a CallHints,
        diagnostics: &'a mut Vec<Diagnostic>,
        lambdas: &'a mut Vec<Chunk>,
    ) -> FuncBuilder<'a> {
        FuncBuilder {
            current,
            name: name.to_string(),
            n_params: 0,
            n_captures: 0,
            code: Vec::new(),
            spans: Vec::new(),
            constants: Vec::new(),
            slots: vec![None; resolution.locals.len()],
            next_slot: 0,
            decl_count,
            decls,
            resolution,
            hints,
            diagnostics,
            lambdas,
        }
    }

    fn finish(self) -> Chunk {
        Chunk {
            name: self.name,
            params: self.n_params,
            captures: self.n_captures,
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

    /// 常量池下标（去重）；不生成指令。
    fn const_index(&mut self, value: Value) -> u32 {
        match self.constants.iter().position(|c| *c == value) {
            Some(i) => i as u32,
            None => {
                self.constants.push(value);
                (self.constants.len() - 1) as u32
            }
        }
    }

    fn const_(&mut self, value: Value, span: Span) {
        let idx = self.const_index(value);
        self.emit(Instr::Const(idx), span);
    }

    /// 模式匹配用的临时槽（被匹配值、载荷、字段）：每个临时各占一个槽，不回收。
    fn temp_slot(&mut self) -> u32 {
        let s = self.next_slot;
        self.next_slot += 1;
        s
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

    /// 读取普通局部值；`var` 槽保存共享 cell，源码读取得到 cell 当前的值。
    fn load_local(&mut self, local: LocalId, span: Span) {
        let slot = self.existing_slot(local, span);
        if matches!(self.resolution.locals[local.0].kind, LocalKind::Var) {
            self.emit(Instr::LoadCell(slot), span);
        } else {
            self.emit(Instr::LoadLocal(slot), span);
        }
    }

    /// 编译一个块。`tail` 表示块的值同时是整个函数的返回值：最后一个表达式在尾位置，
    /// 其中的调用可以复用当前帧。
    fn block(&mut self, block: &Block, tail: bool) {
        let last = block.items.len().checked_sub(1);
        for (i, item) in block.items.iter().enumerate() {
            match item {
                BlockItem::Let(l) => {
                    self.expr(&l.init);
                    if l.mutable {
                        self.emit(Instr::MakeCell, l.span);
                    }
                    match l.local {
                        Some(local) => {
                            let slot = self.slot(local);
                            self.emit(Instr::StoreLocal(slot), l.span);
                        }
                        None => self.internal(l.span, "绑定没有经过名称解析"),
                    }
                }
                BlockItem::Assign(a) => match a.local {
                    Some(local) => {
                        let slot = self.existing_slot(local, a.name.span);
                        if a.op == AssignOp::Add {
                            self.emit(Instr::LoadCell(slot), a.name.span);
                        }
                        self.expr(&a.value);
                        if a.op == AssignOp::Add {
                            self.emit(Instr::Add, a.span);
                        }
                        self.emit(Instr::StoreCell(slot), a.span);
                    }
                    None => self.internal(a.span, "赋值没有经过名称解析"),
                },
                BlockItem::EarlyReturn(e) => {
                    // `x <- 右边`：右边是 `Option` / `Result` 值；`None` / `Err` 时指令把它
                    // 当作当前帧的返回值，否则压入载荷：绑定到 x，或（`_ <-`）弹掉。
                    self.expr(&e.init);
                    self.emit(Instr::EarlyReturn, e.span);
                    match e.local {
                        Some(local) => {
                            let slot = self.slot(local);
                            self.emit(Instr::StoreLocal(slot), e.span);
                        }
                        None => self.emit(Instr::Pop, e.span),
                    }
                }
                BlockItem::Expr(e) => {
                    if Some(i) != last {
                        // 表达式语句：检查器保证类型是 `()`（或 abort），值直接弹掉。
                        self.expr(e);
                        self.emit(Instr::Pop, e.span);
                    } else if tail {
                        self.tail_expr(e);
                    } else {
                        self.expr(e);
                    }
                }
            }
        }
    }

    /// 尾位置表达式：直接 / 间接调用发尾调用指令；if 与块把尾位置传进分支；
    /// 其他表达式按普通方式求值后落到 `Return`。
    fn tail_expr(&mut self, e: &Expr) {
        match &e.kind {
            // 构造器应用与内建函数不是函数调用指令，按普通表达式求值后落到 Return。
            ExprKind::Call { callee, .. }
                if matches!(
                    callee.kind,
                    ExprKind::Var(Var::Ctor(_)) | ExprKind::Var(Var::Builtin(_))
                ) =>
            {
                self.expr(e)
            }
            ExprKind::Call { callee, args } => self.call(e.span, callee, args, true),
            ExprKind::If { cond, then, else_ } => {
                self.expr(cond);
                let to_else = self.emit_jump(Instr::JumpIfFalse(0), e.span);
                self.block(then, true);
                let to_end = self.emit_jump(Instr::Jump(0), e.span);
                self.patch(to_else);
                match else_ {
                    Some(block) => self.block(block, true),
                    None => self.const_(Value::Unit, e.span),
                }
                self.patch(to_end);
            }
            ExprKind::Block(inner) => self.block(inner, true),
            // case 的每个分支体都在尾位置（分支体里的调用可以复用帧）。
            ExprKind::Case(_) => self.case_expr(e, true),
            _ => self.expr(e),
        }
    }

    /// 编译 lambda 为独立 chunk，返回它在 `functions` 里的下标。捕获槽接在参数之后。
    fn compile_lambda(
        &mut self,
        params: &[LambdaParam],
        captures: &[LocalId],
        body: &Block,
    ) -> u32 {
        let mut b = FuncBuilder::new(
            self.current,
            &self.name,
            self.decl_count,
            self.decls,
            self.resolution,
            self.hints,
            &mut *self.diagnostics,
            &mut *self.lambdas,
        );
        b.n_params = params.len() as u32;
        for p in params {
            match p.local {
                Some(local) => {
                    b.slot(local);
                }
                None => b.internal(p.name.span, "lambda 参数没有经过名称解析"),
            }
        }
        for capture in captures {
            b.slot(*capture);
        }
        b.n_captures = captures.len() as u32;
        b.block(body, true);
        b.emit(Instr::Return, body.span);
        let mut chunk = b.finish();
        // 嵌套 lambda 在编译体时已经先完成并入列；下标与名字都在入列时确定。
        let target = (self.decl_count + self.lambdas.len()) as u32;
        chunk.name = format!("{}.lambda{}", self.name, self.lambdas.len());
        self.lambdas.push(chunk);
        target
    }

    /// 调用：顶层函数的直接调用发 `Call` / `TailCall`；其余（局部、lambda、表达式）
    /// 先求出闭包值，发 `CallIndirect` / `TailCallIndirect`。
    fn call(&mut self, span: Span, callee: &Expr, args: &[Expr], tail: bool) {
        if let ExprKind::Member { obj, .. } = &callee.kind {
            if let Some(target) = self.hints.targets.get(&callee.span).copied() {
                if let CallTarget::Local(local) = target {
                    self.load_local(local, callee.span);
                    self.expr(obj);
                    for arg in args {
                        self.expr(arg);
                    }
                    let instr = if tail {
                        Instr::TailCallIndirect {
                            argc: args.len() as u32 + 1,
                        }
                    } else {
                        Instr::CallIndirect {
                            argc: args.len() as u32 + 1,
                        }
                    };
                    self.emit(instr, span);
                    return;
                }
                self.expr(obj);
                for arg in args {
                    self.expr(arg);
                }
                let argc = args.len() as u32 + 1;
                match target {
                    CallTarget::Method(def) | CallTarget::Free(def) => {
                        let instr = if tail {
                            Instr::TailCall {
                                target: def.0 as u32,
                                argc,
                            }
                        } else {
                            Instr::Call {
                                target: def.0 as u32,
                                argc,
                            }
                        };
                        self.emit(instr, span);
                    }
                    CallTarget::Builtin(op) => {
                        self.emit(Instr::Builtin { op, argc }, span);
                    }
                    CallTarget::Local(_) => {
                        self.internal(span, "局部 UFCS 候选没有走间接调用");
                    }
                }
                return;
            }
        }
        match callee.kind {
            ExprKind::Var(Var::Top(def)) if matches!(self.decls[def.0].kind, DeclKind::Func(_)) => {
                for arg in args {
                    self.expr(arg);
                }
                let instr = if tail {
                    Instr::TailCall {
                        target: def.0 as u32,
                        argc: args.len() as u32,
                    }
                } else {
                    Instr::Call {
                        target: def.0 as u32,
                        argc: args.len() as u32,
                    }
                };
                self.emit(instr, span);
            }
            _ => {
                self.expr(callee);
                for arg in args {
                    self.expr(arg);
                }
                let instr = if tail {
                    Instr::TailCallIndirect {
                        argc: args.len() as u32,
                    }
                } else {
                    Instr::CallIndirect {
                        argc: args.len() as u32,
                    }
                };
                self.emit(instr, span);
            }
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Lit(Lit::Int(text)) => match text.parse::<BigInt>() {
                Ok(n) => self.const_(Value::Int(n), e.span),
                Err(_) => self.internal(e.span, format!("非法整数字面量 `{text}`")),
            },
            // 内建函数作为值：检查器拒绝（E4001），不会到达。
            ExprKind::Var(Var::Builtin(_)) => {
                self.internal(e.span, "内建函数作为值不应进入代码生成")
            }
            // 空构造器：标签 + 空载荷。
            ExprKind::Var(Var::Ctor(ctor)) => {
                let name = self.ctor_name(*ctor);
                self.emit(
                    Instr::MakeVariant {
                        ctor: ctor.0,
                        name,
                        payload: false,
                    },
                    e.span,
                );
            }
            // 构造器应用：和类型构造标签 + 载荷；newtype 构造器只编译载荷，
            // 牌子在检查结束后完全擦除（M6）。
            ExprKind::Call { callee, args }
                if matches!(callee.kind, ExprKind::Var(Var::Ctor(_))) =>
            {
                let ExprKind::Var(Var::Ctor(ctor)) = callee.kind else {
                    unreachable!()
                };
                match &args[..] {
                    [arg] => {
                        self.expr(arg);
                        if !self.resolution.ctors[ctor.0 as usize].transparent {
                            let name = self.ctor_name(ctor);
                            self.emit(
                                Instr::MakeVariant {
                                    ctor: ctor.0,
                                    name,
                                    payload: true,
                                },
                                e.span,
                            );
                        }
                    }
                    _ => self.internal(e.span, "构造器应用的实参数与检查器不一致"),
                }
            }
            ExprKind::Call { callee, args }
                if matches!(callee.kind, ExprKind::Var(Var::Builtin(_))) =>
            {
                let ExprKind::Var(Var::Builtin(builtin)) = callee.kind else {
                    unreachable!()
                };
                match builtin {
                    // abort 不返回，不压值；assert 压 `()`。
                    Builtin::Abort => {
                        self.expr(&args[0]);
                        self.emit(Instr::Abort, e.span);
                    }
                    Builtin::Assert => {
                        self.expr(&args[0]);
                        self.emit(Instr::Assert, e.span);
                        self.const_(Value::Unit, e.span);
                    }
                    _ => {
                        for arg in args {
                            self.expr(arg);
                        }
                        self.emit(
                            Instr::Builtin {
                                op: builtin,
                                argc: args.len() as u32,
                            },
                            e.span,
                        );
                    }
                }
            }
            ExprKind::Index { obj, index } => {
                self.expr(obj);
                self.expr(index);
                self.emit(Instr::Index, e.span);
            }
            ExprKind::Slice {
                obj,
                start,
                end,
                inclusive,
            } => {
                self.expr(obj);
                for bound in [start, end] {
                    match bound {
                        Some(b) => self.expr(b),
                        None => self.const_(Value::Unit, e.span),
                    }
                }
                self.emit(
                    Instr::Slice {
                        inclusive: *inclusive,
                    },
                    e.span,
                );
            }
            ExprKind::Case(_) => self.case_expr(e, false),
            ExprKind::Lit(Lit::Bool(b)) => self.const_(Value::Bool(*b), e.span),
            ExprKind::Lit(Lit::Unit) => self.const_(Value::Unit, e.span),
            ExprKind::Lit(Lit::Str(parts)) => {
                if parts.iter().all(|p| matches!(p, StrPart::Text(_))) {
                    // 无插值：纯文本常量。
                    let mut text = String::new();
                    for part in parts {
                        if let StrPart::Text(s) = part {
                            text.push_str(s);
                        }
                    }
                    self.const_(Value::Str(Rc::from(text.as_str())), e.span);
                } else {
                    // 插值：文本段与表达式值交替压栈，MakeStr 按显示规则拼接。
                    for part in parts {
                        match part {
                            StrPart::Text(s) => {
                                self.const_(Value::Str(Rc::from(s.as_str())), e.span)
                            }
                            StrPart::Interp(inner) => self.expr(inner),
                        }
                    }
                    self.emit(Instr::MakeStr(parts.len() as u32), e.span);
                }
            }
            ExprKind::Lit(Lit::Char(c)) => self.const_(Value::Char(*c), e.span),
            ExprKind::Name(_) => self.internal(e.span, "名字没有经过名称解析"),
            ExprKind::Var(Var::Local(local)) => self.load_local(*local, e.span),
            ExprKind::Var(Var::Top(def)) => {
                if matches!(self.decls[def.0].kind, DeclKind::Binding(_)) {
                    self.emit(
                        Instr::CallValue {
                            target: def.0 as u32,
                        },
                        e.span,
                    );
                } else {
                    // 顶层函数作为值：无捕获的闭包。
                    self.emit(
                        Instr::MakeClosure {
                            target: def.0 as u32,
                            n_captures: 0,
                        },
                        e.span,
                    );
                }
            }
            ExprKind::Lambda { params, body } => {
                let captures = lambda_captures(params, body);
                for capture in &captures {
                    let slot = self.existing_slot(*capture, e.span);
                    self.emit(Instr::LoadLocal(slot), e.span);
                }
                let target = self.compile_lambda(params, &captures, body);
                self.emit(
                    Instr::MakeClosure {
                        target,
                        n_captures: captures.len() as u32,
                    },
                    e.span,
                );
            }
            ExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            } => {
                self.expr(operand);
                self.emit(Instr::Neg, e.span);
            }
            ExprKind::Binary { op, lhs, rhs } => self.binary(e.span, *op, lhs, rhs),
            ExprKind::Call { callee, args } => self.call(e.span, callee, args, false),
            ExprKind::If { cond, then, else_ } => {
                self.expr(cond);
                let to_else = self.emit_jump(Instr::JumpIfFalse(0), e.span);
                self.block(then, false);
                let to_end = self.emit_jump(Instr::Jump(0), e.span);
                self.patch(to_else);
                match else_ {
                    Some(block) => self.block(block, false),
                    None => self.const_(Value::Unit, e.span),
                }
                self.patch(to_end);
            }
            ExprKind::Block(inner) => self.block(inner, false),
            ExprKind::Tuple(elems) => {
                for elem in elems {
                    self.expr(elem);
                }
                self.emit(Instr::MakeTuple(elems.len() as u32), e.span);
            }
            ExprKind::List(elems) => {
                for elem in elems {
                    self.expr(elem);
                }
                self.emit(Instr::MakeList(elems.len() as u32), e.span);
            }
            ExprKind::Record(fields) => {
                // 字段按名字排序压栈（字段名常量与值交替），与检查器的结构类型一致；
                // 字面量的书写顺序不影响结构相等。
                let mut sorted: Vec<&RecordField> = fields.iter().collect();
                sorted.sort_by(|a, b| a.name.name.cmp(&b.name.name));
                for field in sorted {
                    self.const_(
                        Value::Str(Rc::from(field.name.name.as_str())),
                        field.name.span,
                    );
                    self.expr(&field.value);
                }
                self.emit(Instr::MakeRecord(fields.len() as u32), e.span);
            }
            ExprKind::With { obj, fields } => {
                self.expr(obj);
                let mut sorted: Vec<&RecordField> = fields.iter().collect();
                sorted.sort_by(|a, b| a.name.name.cmp(&b.name.name));
                for field in sorted {
                    self.const_(
                        Value::Str(Rc::from(field.name.name.as_str())),
                        field.name.span,
                    );
                    self.expr(&field.value);
                }
                self.emit(Instr::UpdateRecord(fields.len() as u32), e.span);
            }
            ExprKind::Member { obj, name } => {
                // 检查器保证 obj 是记录且字段存在（其余 `.` 已在 E4001 拒绝）。
                self.expr(obj);
                let idx = self.const_index(Value::Str(Rc::from(name.name.as_str())));
                self.emit(Instr::GetField(idx), e.span);
            }
            ExprKind::Error => self.internal(e.span, "错误节点不应进入代码生成"),
        }
    }

    /// 构造器名字在常量池里的下标（运行时值只存编号与名字）。
    fn ctor_name(&mut self, ctor: CtorId) -> u32 {
        let name = self.resolution.ctors[ctor.0 as usize].name.as_str();
        self.const_index(Value::Str(Rc::from(name)))
    }

    /// `case`：被匹配值求值一次存进临时槽；每个分支先做模式测试与守卫，不中就跳到下一
    /// 分支，中了执行分支体后跳到结尾。分支体在尾位置时按尾位置编译。
    fn case_expr(&mut self, e: &Expr, tail: bool) {
        let ExprKind::Case(case) = &e.kind else {
            return;
        };
        let mut scrutinee_slot = None;
        if let Some(scrutinee) = &case.scrutinee {
            self.expr(scrutinee);
            let slot = self.temp_slot();
            self.emit(Instr::StoreLocal(slot), scrutinee.span);
            scrutinee_slot = Some(slot);
        }
        let mut to_end = Vec::new();
        for branch in &case.branches {
            let mut fails = Vec::new();
            if let Some(slot) = scrutinee_slot {
                self.pattern_test(&branch.pattern, slot, &mut fails);
            }
            if let Some(guard) = &branch.guard {
                self.expr(guard);
                fails.push(self.emit_jump(Instr::JumpIfFalse(0), guard.span));
            }
            self.block(&branch.body, tail);
            let after = self.emit_jump(Instr::Jump(0), branch.body.span);
            for f in fails {
                self.patch(f);
            }
            to_end.push(after);
        }
        // 穷尽性由检查器保证，这里到不了；留一个值让栈保持一致。
        self.const_(Value::Unit, e.span);
        for j in to_end {
            self.patch(j);
        }
    }

    /// 模式测试：匹配则把绑定写进各自槽位继续，不匹配跳到 `fails` 收集的跳转（调用方回填）。
    fn pattern_test(&mut self, pat: &Pattern, slot: u32, fails: &mut Vec<usize>) {
        match &pat.kind {
            PatternKind::Wild | PatternKind::Error => {}
            PatternKind::Binding { local, .. } => match local {
                Some(id) => {
                    let target = self.slot(*id);
                    self.emit(Instr::LoadLocal(slot), pat.span);
                    self.emit(Instr::StoreLocal(target), pat.span);
                }
                None => self.internal(pat.span, "模式绑定没有经过名称解析"),
            },
            PatternKind::Typed { ty, local, .. } => {
                let Some(ctors) = type_pattern_ctors(self.resolution, self.decls, self.current, ty)
                else {
                    self.internal(ty.span, "类型分组模式没有经过类型检查");
                    return;
                };
                let mut passed = Vec::new();
                for ctor in &ctors {
                    self.emit(Instr::LoadLocal(slot), pat.span);
                    self.emit(Instr::TestCtor(ctor.0), pat.span);
                    let next = self.emit_jump(Instr::JumpIfFalse(0), pat.span);
                    passed.push(self.emit_jump(Instr::Jump(0), pat.span));
                    self.patch(next);
                }
                let failed = self.emit_jump(Instr::Jump(0), pat.span);
                fails.push(failed);
                for pass in passed {
                    self.patch(pass);
                }
                match local {
                    Some(id) => {
                        let target = self.slot(*id);
                        self.emit(Instr::LoadLocal(slot), pat.span);
                        self.emit(Instr::StoreLocal(target), pat.span);
                    }
                    None => self.internal(pat.span, "类型分组模式没有经过名称解析"),
                }
            }
            PatternKind::Lit(lit) => {
                self.emit(Instr::LoadLocal(slot), pat.span);
                self.lit_const(lit, pat.span);
                self.emit(Instr::Eq, pat.span);
                fails.push(self.emit_jump(Instr::JumpIfFalse(0), pat.span));
            }
            PatternKind::Tuple(elems) => {
                for (i, elem) in elems.iter().enumerate() {
                    let part = self.temp_slot();
                    self.emit(Instr::LoadLocal(slot), elem.span);
                    self.emit(Instr::TupleAt(i as u32), elem.span);
                    self.emit(Instr::StoreLocal(part), elem.span);
                    self.pattern_test(elem, part, fails);
                }
            }
            PatternKind::Ctor(c) => {
                let Some(ctor) = c.ctor else {
                    self.internal(pat.span, "未定义的构造器不应进入代码生成");
                    return;
                };
                self.emit(Instr::LoadLocal(slot), pat.span);
                self.emit(Instr::TestCtor(ctor.0), pat.span);
                fails.push(self.emit_jump(Instr::JumpIfFalse(0), pat.span));
                if let Some(arg) = c.args.first() {
                    let payload = self.temp_slot();
                    self.emit(Instr::LoadLocal(slot), pat.span);
                    self.emit(Instr::GetPayload, pat.span);
                    self.emit(Instr::StoreLocal(payload), pat.span);
                    self.pattern_test(arg, payload, fails);
                }
                if !c.fields.is_empty() {
                    let payload = self.temp_slot();
                    self.emit(Instr::LoadLocal(slot), pat.span);
                    self.emit(Instr::GetPayload, pat.span);
                    self.emit(Instr::StoreLocal(payload), pat.span);
                    for field in c.fields.iter().filter(|f| f.name.is_some()) {
                        let name = field.name.as_ref().map(|n| n.name.as_str()).unwrap_or("");
                        let idx = self.const_index(Value::Str(Rc::from(name)));
                        let part = self.temp_slot();
                        self.emit(Instr::LoadLocal(payload), field.pattern.span);
                        self.emit(Instr::GetField(idx), field.pattern.span);
                        self.emit(Instr::StoreLocal(part), field.pattern.span);
                        self.pattern_test(&field.pattern, part, fails);
                    }
                }
            }
        }
    }

    /// 字面量常量（模式里的字面量不能插值，parser 已拒绝）。
    fn lit_const(&mut self, lit: &Lit, span: Span) {
        match lit {
            Lit::Int(text) => match text.parse::<BigInt>() {
                Ok(n) => self.const_(Value::Int(n), span),
                Err(_) => self.internal(span, format!("非法整数字面量 `{text}`")),
            },
            Lit::Bool(b) => self.const_(Value::Bool(*b), span),
            Lit::Char(c) => self.const_(Value::Char(*c), span),
            Lit::Unit => self.const_(Value::Unit, span),
            Lit::Str(parts) => {
                let mut text = String::new();
                for part in parts {
                    if let StrPart::Text(s) = part {
                        text.push_str(s);
                    }
                }
                self.const_(Value::Str(Rc::from(text.as_str())), span);
            }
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
            BinaryOp::Concat => Instr::Concat,
            // `/` `%`：除数为 0 时 VM 中止（E5002）。
            BinaryOp::Div => Instr::Div,
            BinaryOp::Rem => Instr::Rem,
            BinaryOp::Pow => {
                self.internal(span, format!("运算符 `{}` 不应进入代码生成", op.symbol()));
                return;
            }
        };
        self.expr(lhs);
        self.expr(rhs);
        self.emit(simple, span);
    }
}

/// lambda 的捕获：体内用到、但在体内（参数、绑定，含嵌套块与 if 分支）没有声明的局部
/// 变量。嵌套 lambda 的自由变量经由它自己的捕获传上来。结果按 `LocalId` 排序去重——
/// 创建点（压捕获值）与 lambda chunk（捕获槽布局）用同一份计算，顺序必须一致。
fn lambda_captures(params: &[LambdaParam], body: &Block) -> Vec<LocalId> {
    let mut used = Vec::new();
    collect_used_block(body, &mut used);
    let mut declared = HashSet::new();
    for p in params {
        if let Some(local) = p.local {
            declared.insert(local);
        }
    }
    collect_declared_block(body, &mut declared);
    let mut captures: Vec<LocalId> = used
        .into_iter()
        .filter(|id| !declared.contains(id))
        .collect();
    captures.sort_by_key(|id| id.0);
    captures.dedup();
    captures
}

fn collect_used_block(block: &Block, out: &mut Vec<LocalId>) {
    for item in &block.items {
        match item {
            BlockItem::Let(l) => collect_used_expr(&l.init, out),
            BlockItem::Assign(a) => {
                // 只写不读的闭包也必须捕获 cell；否则 `(): x = 1; ()` 会缺槽。
                if let Some(local) = a.local {
                    out.push(local);
                }
                collect_used_expr(&a.value, out);
            }
            BlockItem::EarlyReturn(e) => collect_used_expr(&e.init, out),
            BlockItem::Expr(e) => collect_used_expr(e, out),
        }
    }
}

fn collect_used_expr(expr: &Expr, out: &mut Vec<LocalId>) {
    match &expr.kind {
        ExprKind::Var(Var::Local(id)) => out.push(*id),
        ExprKind::Lambda { params, body } => out.extend(lambda_captures(params, body)),
        ExprKind::Lit(Lit::Str(parts)) => {
            for part in parts {
                if let StrPart::Interp(inner) = part {
                    collect_used_expr(inner, out);
                }
            }
        }
        ExprKind::Unary { operand, .. } => collect_used_expr(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_used_expr(lhs, out);
            collect_used_expr(rhs, out);
        }
        ExprKind::Call { callee, args } => {
            collect_used_expr(callee, out);
            for arg in args {
                collect_used_expr(arg, out);
            }
        }
        ExprKind::If { cond, then, else_ } => {
            collect_used_expr(cond, out);
            collect_used_block(then, out);
            if let Some(block) = else_ {
                collect_used_block(block, out);
            }
        }
        ExprKind::Block(inner) => collect_used_block(inner, out),
        ExprKind::Member { obj, .. } => collect_used_expr(obj, out),
        ExprKind::Index { obj, index } => {
            collect_used_expr(obj, out);
            collect_used_expr(index, out);
        }
        ExprKind::Slice {
            obj, start, end, ..
        } => {
            collect_used_expr(obj, out);
            for bound in start.iter().chain(end.iter()) {
                collect_used_expr(bound, out);
            }
        }
        ExprKind::Case(case) => {
            if let Some(scrutinee) = &case.scrutinee {
                collect_used_expr(scrutinee, out);
            }
            for branch in &case.branches {
                if let Some(guard) = &branch.guard {
                    collect_used_expr(guard, out);
                }
                collect_used_block(&branch.body, out);
            }
        }
        ExprKind::Tuple(elems) | ExprKind::List(elems) => {
            for e in elems {
                collect_used_expr(e, out);
            }
        }
        ExprKind::Record(fields) => {
            for f in fields {
                collect_used_expr(&f.value, out);
            }
        }
        ExprKind::With { obj, fields } => {
            collect_used_expr(obj, out);
            for field in fields {
                collect_used_expr(&field.value, out);
            }
        }
        ExprKind::Lit(_)
        | ExprKind::Name(_)
        | ExprKind::Var(Var::Top(_))
        | ExprKind::Var(Var::Ctor(_))
        | ExprKind::Var(Var::Builtin(_))
        | ExprKind::Error => {}
    }
}

/// 本 lambda 体内声明的绑定（含嵌套块与 if 分支；不进嵌套 lambda——那里的绑定归它自己）。
fn collect_declared_block(block: &Block, out: &mut HashSet<LocalId>) {
    for item in &block.items {
        match item {
            BlockItem::Let(l) => {
                if let Some(local) = l.local {
                    out.insert(local);
                }
                collect_declared_expr(&l.init, out);
            }
            BlockItem::Assign(a) => collect_declared_expr(&a.value, out),
            BlockItem::EarlyReturn(e) => {
                if let Some(local) = e.local {
                    out.insert(local);
                }
                collect_declared_expr(&e.init, out);
            }
            BlockItem::Expr(e) => collect_declared_expr(e, out),
        }
    }
}

/// 类型分组模式的运行时标签集合。上行是恒等，所以直接测试原构造器 CtorId；
/// 裸变体递归展开并去重，不需要运行时类型字典。
fn type_pattern_ctors(
    resolution: &Resolution,
    decls: &[Decl],
    current: DefId,
    ty: &crate::ast::Type,
) -> Option<Vec<CtorId>> {
    fn owner_ctors(
        resolution: &Resolution,
        decls: &[Decl],
        owner: TypeOwner,
        visiting: &mut Vec<DefId>,
        out: &mut Vec<CtorId>,
    ) -> Option<()> {
        match owner {
            TypeOwner::Option => out.extend([builtin_ctor::NONE, builtin_ctor::SOME]),
            TypeOwner::Result => out.extend([builtin_ctor::OK, builtin_ctor::ERR]),
            TypeOwner::IntErr => out.extend([
                builtin_ctor::DIV_BY_ZERO,
                builtin_ctor::REM_BY_ZERO,
                builtin_ctor::NOT_INT,
            ]),
            TypeOwner::FsErr => out.extend([
                builtin_ctor::NOT_FOUND,
                builtin_ctor::PERMISSION,
                builtin_ctor::IO,
                builtin_ctor::BAD_UTF8,
            ]),
            TypeOwner::User(def) => {
                if visiting.contains(&def) {
                    return Some(());
                }
                visiting.push(def);
                out.extend(
                    resolution
                        .ctors
                        .iter()
                        .enumerate()
                        .filter(|(_, ctor)| ctor.owner == TypeOwner::User(def))
                        .map(|(i, _)| CtorId(i as u32)),
                );
                // 上面只收直接构造器；裸变体沿类型声明递归。
                let DeclKind::Type(decl) = &decls[def.0].kind else {
                    visiting.pop();
                    return None;
                };
                for variant in &decl.variants {
                    let Some(child) = resolution.flattened_type_for(def, &variant.name.name) else {
                        continue;
                    };
                    if variant.payload.is_none() {
                        owner_ctors(resolution, decls, child, visiting, out)?;
                    }
                }
                visiting.pop();
            }
        }
        Some(())
    }

    let owner = match &ty.kind {
        TypeKind::Name(name) | TypeKind::App { head: name, .. } => {
            resolution.type_for(current, &name.name).found()?
        }
        TypeKind::Qualified { module, name, .. } => {
            resolution.qualified_type(current, &module.name, &name.name)?
        }
        _ => return None,
    };
    let mut out = Vec::new();
    owner_ctors(resolution, decls, owner, &mut Vec::new(), &mut out)?;
    out.sort_by_key(|id| id.0);
    out.dedup();
    Some(out)
}

/// 模式里引入的全部绑定。
fn pattern_locals(pattern: &Pattern, out: &mut HashSet<LocalId>) {
    match &pattern.kind {
        PatternKind::Binding {
            local: Some(id), ..
        }
        | PatternKind::Typed {
            local: Some(id), ..
        } => {
            out.insert(*id);
        }
        PatternKind::Ctor(c) => {
            for arg in &c.args {
                pattern_locals(arg, out);
            }
            for field in &c.fields {
                pattern_locals(&field.pattern, out);
            }
        }
        PatternKind::Tuple(elems) => {
            for e in elems {
                pattern_locals(e, out);
            }
        }
        PatternKind::Wild
        | PatternKind::Lit(_)
        | PatternKind::Error
        | PatternKind::Binding { .. }
        | PatternKind::Typed { .. } => {}
    }
}

fn collect_declared_expr(expr: &Expr, out: &mut HashSet<LocalId>) {
    match &expr.kind {
        ExprKind::Block(inner) => collect_declared_block(inner, out),
        ExprKind::If { cond, then, else_ } => {
            collect_declared_expr(cond, out);
            collect_declared_block(then, out);
            if let Some(block) = else_ {
                collect_declared_block(block, out);
            }
        }
        ExprKind::Index { obj, index } => {
            collect_declared_expr(obj, out);
            collect_declared_expr(index, out);
        }
        ExprKind::Slice {
            obj, start, end, ..
        } => {
            collect_declared_expr(obj, out);
            for bound in start.iter().chain(end.iter()) {
                collect_declared_expr(bound, out);
            }
        }
        ExprKind::Case(case) => {
            if let Some(scrutinee) = &case.scrutinee {
                collect_declared_expr(scrutinee, out);
            }
            for branch in &case.branches {
                pattern_locals(&branch.pattern, out);
                if let Some(guard) = &branch.guard {
                    collect_declared_expr(guard, out);
                }
                collect_declared_block(&branch.body, out);
            }
        }
        ExprKind::Lit(Lit::Str(parts)) => {
            for part in parts {
                if let StrPart::Interp(inner) = part {
                    collect_declared_expr(inner, out);
                }
            }
        }
        ExprKind::Unary { operand, .. } => collect_declared_expr(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_declared_expr(lhs, out);
            collect_declared_expr(rhs, out);
        }
        ExprKind::Call { callee, args } => {
            collect_declared_expr(callee, out);
            for arg in args {
                collect_declared_expr(arg, out);
            }
        }
        ExprKind::Member { obj, .. } => collect_declared_expr(obj, out),
        ExprKind::Tuple(elems) | ExprKind::List(elems) => {
            for e in elems {
                collect_declared_expr(e, out);
            }
        }
        ExprKind::Record(fields) => {
            for f in fields {
                collect_declared_expr(&f.value, out);
            }
        }
        ExprKind::With { obj, fields } => {
            collect_declared_expr(obj, out);
            for field in fields {
                collect_declared_expr(&field.value, out);
            }
        }
        // 嵌套 lambda 的绑定归它自己的帧，这里不算。
        ExprKind::Lambda { .. }
        | ExprKind::Lit(_)
        | ExprKind::Name(_)
        | ExprKind::Var(_)
        | ExprKind::Error => {}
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
    fn lambdas_compile_to_make_closure_with_capture_layout() {
        let bc =
            lower_ok("make: (n: Int) -> (Int) -> Int = (x): x + n\nmain: () -> Int = make(1)(2)\n");
        // make 的 chunk：压捕获（load n）后 MakeClosure；main 里 make(1) 是直接调用，
        // 结果再被间接调用。
        let make = &bc.functions[0];
        assert_eq!(
            make.code,
            vec![
                Instr::LoadLocal(0),
                Instr::MakeClosure {
                    target: 2,
                    n_captures: 1
                },
                Instr::Return
            ]
        );
        // lambda chunk 排在所有顶层声明之后：参数在槽 0，捕获在槽 1。
        let lambda = &bc.functions[2];
        assert_eq!((lambda.params, lambda.captures, lambda.n_locals), (1, 1, 2));
        assert_eq!(
            lambda.code,
            vec![
                Instr::LoadLocal(0),
                Instr::LoadLocal(1),
                Instr::Add,
                Instr::Return
            ]
        );
        // main：make(1) 是直接调用得闭包，结果再间接调用（尾位置）
        let main = &bc.functions[1];
        assert_eq!(
            main.code,
            vec![
                Instr::Const(0),
                Instr::Call { target: 0, argc: 1 },
                Instr::Const(1),
                Instr::TailCallIndirect { argc: 1 },
                Instr::Return
            ]
        );
    }

    #[test]
    fn top_level_functions_become_closures_when_used_as_values() {
        let bc = lower_ok("double: (x: Int) -> Int = x * 2\napply: (f: (Int) -> Int, x: Int) -> Int = f(x)\nmain: () -> Int = apply(double, 21)\n");
        let main = &bc.functions[2];
        assert_eq!(
            main.code,
            vec![
                Instr::MakeClosure {
                    target: 0,
                    n_captures: 0
                },
                Instr::Const(0),
                Instr::TailCall { target: 1, argc: 2 },
                Instr::Return
            ]
        );
    }

    #[test]
    fn nested_lambdas_capture_through_the_outer_one() {
        let bc = lower_ok("curry_add: (n: Int) -> (Int) -> (Int) -> Int =\n    (a): (b): n + a + b\nmain: () -> Int = curry_add(1)(2)(3)\n");
        // 外层 lambda 自己不用 n，但嵌套 lambda 需要它：捕获经外层传下去。
        let outer = bc
            .functions
            .iter()
            .find(|c| c.name == "curry_add.lambda1")
            .expect("外层 lambda");
        assert_eq!((outer.params, outer.captures), (1, 1));
        let inner = bc
            .functions
            .iter()
            .find(|c| c.name == "curry_add.lambda0")
            .expect("嵌套 lambda");
        assert_eq!((inner.params, inner.captures), (1, 2));
    }

    #[test]
    fn tail_positions_emit_tail_calls() {
        // 函数体最后一个表达式、if 分支尾位置：直接调用发 TailCall。
        let bc = lower_ok("count: (n: Int) -> Int = if n == 0: 0 else: count(n - 1)\nmain: () -> Int = count(3)\n");
        assert!(
            bc.functions[0]
                .code
                .contains(&Instr::TailCall { target: 0, argc: 1 }),
            "{:?}",
            bc.functions[0].code
        );
        // 非尾位置（实参、运算数）仍是普通 Call。
        let bc = lower_ok(
            "f: (n: Int) -> Int = n\ng: (n: Int) -> Int = f(n) + 1\nmain: () -> Int = f(g(1))\n",
        );
        assert!(
            bc.functions[1]
                .code
                .contains(&Instr::Call { target: 0, argc: 1 }),
            "{:?}",
            bc.functions[1].code
        );
        assert!(
            !bc.functions[1]
                .code
                .iter()
                .any(|i| matches!(i, Instr::TailCall { .. })),
            "{:?}",
            bc.functions[1].code
        );
        // 值 thunk 不发尾调用（帧返回时要写缓存）。
        let bc = lower_ok("f: () -> Int = 1\nx: Int = f()\nmain: () -> Int = x\n");
        assert_eq!(
            bc.functions[1].code,
            vec![Instr::Call { target: 0, argc: 0 }, Instr::Return]
        );
    }

    #[test]
    fn data_literals_and_interpolation_compile_to_data_instructions() {
        // 记录字面量：字段按名字排序压栈（名字常量与值交替）；字段访问用 GetField。
        let bc = lower_ok("f: () -> Int =\n    r: {y: Int, x: Int} = {y: 2, x: 1}\n    r.x\n");
        let chunk = &bc.functions[0];
        assert_eq!(
            chunk.code,
            vec![
                Instr::Const(0), // "x"
                Instr::Const(1), // 1
                Instr::Const(2), // "y"
                Instr::Const(3), // 2
                Instr::MakeRecord(2),
                Instr::StoreLocal(0),
                Instr::LoadLocal(0),
                Instr::GetField(0),
                Instr::Return,
            ]
        );
        assert_eq!(
            chunk.constants,
            vec![
                Value::Str("x".into()),
                Value::Int(1.into()),
                Value::Str("y".into()),
                Value::Int(2.into())
            ]
        );
        // tuple / list / ++
        let bc = lower_ok("f: () -> (Int, [Int]) = (1, [2] ++ [])\n");
        let chunk = &bc.functions[0];
        assert_eq!(
            chunk.code,
            vec![
                Instr::Const(0),
                Instr::Const(1),
                Instr::MakeList(1),
                Instr::MakeList(0),
                Instr::Concat,
                Instr::MakeTuple(2),
                Instr::Return,
            ]
        );
        // 插值：文本段与表达式值交替压栈后 MakeStr；无插值仍是常量
        let bc = lower_ok("f: (n: Int) -> Str = \"a {n + 1} b\"\n");
        let chunk = &bc.functions[0];
        assert_eq!(
            chunk.code,
            vec![
                Instr::Const(0), // "a "
                Instr::LoadLocal(0),
                Instr::Const(1), // 1
                Instr::Add,
                Instr::Const(2), // " b"
                Instr::MakeStr(3),
                Instr::Return,
            ]
        );
        let bc = lower_ok("f: () -> Str = \"plain\"\n");
        assert_eq!(bc.functions[0].code, vec![Instr::Const(0), Instr::Return]);
        // Char 是常量
        let bc = lower_ok("f: () -> Char = '中'\n");
        assert_eq!(bc.functions[0].constants, vec![Value::Char('中')]);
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
