//! 保留表面语法的 AST。名称解析把 `Name` 原地改写成 `Var`，类型检查不另建 HIR
//! （PLAN 4：只在确实降低复杂度时才引入 hir.rs）。

use std::fmt;

use crate::span::Span;

/// 顶层声明在 `Program.decls` 里的下标。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DefId(pub usize);

/// 局部变量（参数或块内绑定）的全局唯一编号，见 `resolve::LocalDecl`。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LocalId(pub usize);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ArrowKind {
    pub world: bool,
    pub abort: bool,
    pub variable: bool,
}

impl ArrowKind {
    pub const PURE: ArrowKind = ArrowKind {
        world: false,
        abort: false,
        variable: false,
    };
    pub const ABORT: ArrowKind = ArrowKind {
        world: false,
        abort: true,
        variable: false,
    };
    pub const WORLD: ArrowKind = ArrowKind {
        world: true,
        abort: false,
        variable: false,
    };
    pub const WORLD_ABORT: ArrowKind = ArrowKind {
        world: true,
        abort: true,
        variable: false,
    };
    pub const VARIABLE: ArrowKind = ArrowKind {
        world: false,
        abort: false,
        variable: true,
    };
    pub const VARIABLE_ABORT: ArrowKind = ArrowKind {
        world: false,
        abort: true,
        variable: true,
    };
    pub const VARIABLE_WORLD: ArrowKind = ArrowKind {
        world: true,
        abort: false,
        variable: true,
    };
    pub const VARIABLE_WORLD_ABORT: ArrowKind = ArrowKind {
        world: true,
        abort: true,
        variable: true,
    };
}

/// 调试输出（`dump-tokens` / `dump-ast`）里用箭头本身，而不是三个布尔。
impl fmt::Debug for ArrowKind {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "Arrow({self})")
    }
}

impl fmt::Display for ArrowKind {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let symbol = match (self.world, self.abort, self.variable) {
            (false, false, false) => "->",
            (false, true, false) => "~>",
            (true, false, false) => "!->",
            (true, true, false) => "!~>",
            (false, false, true) => "?->",
            (false, true, true) => "?~>",
            (true, false, true) => "!?->",
            (true, true, true) => "!?~>",
        };
        f.write_str(symbol)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Program {
    pub decls: Vec<Decl>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Decl {
    pub name: Ident,
    pub span: Span,
    pub kind: DeclKind,
}

#[derive(Clone, Debug, PartialEq)]
pub enum DeclKind {
    Func(FuncDecl),
    Binding(Binding),
    /// 已诊断、不再处理的声明；仍占一个 `DefId`。
    Error,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FuncDecl {
    pub params: Vec<Param>,
    pub ret: Type,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub name: Ident,
    pub ty: Type,
    pub span: Span,
    /// 名称解析填入。
    pub local: Option<LocalId>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Binding {
    pub ty: Type,
    pub init: Block,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Type {
    pub kind: TypeKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TypeKind {
    Name(Ident),
    Unit,
    /// `(x: Int, ...) -> R`。省略箭头 / 返回类型时为 `None`（MVP 不接受，见 parser）。
    Fn {
        params: Vec<TypeParam>,
        ret: Option<Box<Type>>,
        arrow: Option<ArrowKind>,
    },
    /// `[T]`：list 类型，元素类型具体（M3b）。
    List(Box<Type>),
    /// `(A, B)`：元组类型，至少两个元素；`(A)` 是括号，不是元组。
    Tuple(Vec<Type>),
    /// `{x: T, ...}`：结构记录类型；字段顺序不影响类型相等（M3b）。
    Record(Vec<TypeRecordField>),
    /// `Head A B`：泛型类型应用，类型检查报 `E4001`。
    App {
        head: Ident,
        args: Vec<Type>,
    },
    Error,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TypeRecordField {
    pub name: Ident,
    pub ty: Type,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TypeParam {
    /// `(Int)` 这种只写类型的参数没有名字。
    pub name: Option<Ident>,
    pub ty: Type,
    pub span: Span,
}

/// 一串绑定加最后一个表达式。单行函数体与单行 if 分支也规范化成单项 Block。
#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub items: Vec<BlockItem>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum BlockItem {
    Let(Box<Let>),
    Expr(Box<Expr>),
}

impl BlockItem {
    pub fn span(&self) -> Span {
        match self {
            BlockItem::Let(l) => l.span,
            BlockItem::Expr(e) => e.span,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Let {
    pub name: Ident,
    pub ty: Type,
    pub init: Expr,
    pub span: Span,
    /// 名称解析填入。
    pub local: Option<LocalId>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Lit(Lit),
    /// 解析后的名字；名称解析之后不再存在。
    Name(Ident),
    Var(Var),
    Unary {
        op: UnaryOp,
        operand: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
    /// `(a, b, ...)`：元组字面量，至少两个元素；`(a)` 是括号表达式。
    Tuple(Vec<Expr>),
    /// `[a, b, ...]`：list 字面量；空 list `[]` 的类型由检查位确定（M3b）。
    List(Vec<Expr>),
    /// `{x: 1, ...}`：记录字面量，至少一个字段；字段顺序不影响结构相等。
    Record(Vec<RecordField>),
    /// `(x, y): body`。参数类型不写，由期望的函数类型确定（M3a）。
    Lambda {
        params: Vec<LambdaParam>,
        body: Block,
    },
    If {
        cond: Box<Expr>,
        then: Block,
        else_: Option<Block>,
    },
    Block(Block),
    /// `x.f` / `x.f()`：认识但不支持，类型检查报 `E4001`。
    Member {
        obj: Box<Expr>,
        name: Ident,
    },
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Var {
    Top(DefId),
    Local(LocalId),
}

#[derive(Clone, Debug, PartialEq)]
pub struct RecordField {
    pub name: Ident,
    pub value: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub struct LambdaParam {
    pub name: Ident,
    /// 名称解析填入。
    pub local: Option<LocalId>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Lit {
    Int(String),
    Bool(bool),
    Str(Vec<StrPart>),
    Char(char),
    Unit,
}

#[derive(Clone, Debug, PartialEq)]
pub enum StrPart {
    Text(String),
    Interp(Box<Expr>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    Neg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Pow,
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
    And,
    Or,
    /// `++`：String 连接与持久化 list 连接共用（M3b）。
    Concat,
}

impl BinaryOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinaryOp::Add => "+",
            BinaryOp::Sub => "-",
            BinaryOp::Mul => "*",
            BinaryOp::Div => "/",
            BinaryOp::Rem => "%",
            BinaryOp::Pow => "^",
            BinaryOp::Eq => "==",
            BinaryOp::Ne => "!=",
            BinaryOp::Lt => "<",
            BinaryOp::Gt => ">",
            BinaryOp::Le => "<=",
            BinaryOp::Ge => ">=",
            BinaryOp::And => "&&",
            BinaryOp::Or => "||",
            BinaryOp::Concat => "++",
        }
    }
}
