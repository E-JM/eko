//! 保留表面语法的 AST。名称解析把 `Name` 原地改写成 `Var`，类型检查不另建 HIR
//! （PLAN 4：只在确实降低复杂度时才引入 hir.rs）。

use std::fmt;

use crate::span::Span;

/// 顶层声明在 `Program.decls` 里的下标。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DefId(pub usize);

/// 局部变量（参数、块内绑定或模式绑定）的全局唯一编号，见 `resolve::LocalDecl`。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LocalId(pub usize);

/// 构造器的全局编号（M4）。内建构造器排在最前（`builtin_ctor`），用户的按声明顺序；
/// 运行时值 `Value::Variant` 只存编号与名字，不存类型。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CtorId(pub u32);

/// 内建构造器的固定编号：prelude 的 `Option` / `Result` 与 stdlib 的 `IntErr`。
/// 字节码（`Int.div` 的结果）与检查器都依赖这些常量。
pub mod builtin_ctor {
    use super::CtorId;
    pub const NONE: CtorId = CtorId(0);
    pub const SOME: CtorId = CtorId(1);
    pub const OK: CtorId = CtorId(2);
    pub const ERR: CtorId = CtorId(3);
    pub const DIV_BY_ZERO: CtorId = CtorId(4);
    pub const REM_BY_ZERO: CtorId = CtorId(5);
    pub const NOT_INT: CtorId = CtorId(6);
    pub const NOT_FOUND: CtorId = CtorId(7);
    pub const PERMISSION: CtorId = CtorId(8);
    pub const IO: CtorId = CtorId(9);
    pub const BAD_UTF8: CtorId = CtorId(10);
    /// 内建构造器总数；用户构造器从它开始编号。
    pub const COUNT: u32 = 11;
}

/// 不透明能力类型（M7b）。根能力只能由 VM 按入口签名注入；`File` 只能由 `Fs.open`
/// 创建。所有能力都没有源码构造器。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CapabilityKind {
    Out,
    In,
    Fs,
    File,
}

impl CapabilityKind {
    pub fn from_name(name: &str) -> Option<CapabilityKind> {
        Some(match name {
            "Out" => CapabilityKind::Out,
            "In" => CapabilityKind::In,
            "Fs" => CapabilityKind::Fs,
            "File" => CapabilityKind::File,
            _ => return None,
        })
    }

    pub fn from_root_name(name: &str) -> Option<CapabilityKind> {
        let capability = Self::from_name(name)?;
        (capability != CapabilityKind::File).then_some(capability)
    }

    pub fn name(self) -> &'static str {
        match self {
            CapabilityKind::Out => "Out",
            CapabilityKind::In => "In",
            CapabilityKind::Fs => "Fs",
            CapabilityKind::File => "File",
        }
    }
}

/// 内建函数不是普通顶层声明；多数容器参数走 M5 的统一类型变量与合一，`length` 的
/// list / Str 双形态和 Int 族操作仍由检查器按实参分派。
/// 用户自己的同名顶层函数优先（局部 > 顶层 > 内建）。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Builtin {
    Length,
    Reverse,
    Get,
    First,
    Last,
    Sum,
    Contains,
    Min,
    Max,
    /// `Int.div: (Int, Int) -> Result<Int, IntErr>`，`/` 的 total 孪生。
    IntDiv,
    /// `Int.rem`，`%` 的 total 孪生。
    IntRem,
    /// M6 UFCS / 内建组合子。
    IntAbs,
    BoolNot,
    ListMap,
    ListFilter,
    ListFold,
    OptionOr,
    ResultOr,
    OptionOkOr,
    ResultMapErr,
    /// `abort: (Str) ~> a`：panic 通道，不返回。
    Abort,
    /// `assert: (Bool) ~> ()`：条件为 False 时中止。
    Assert,
    /// `Out.println: (Out, Str) !-> ()`：运行时输出能力（M7b）。
    OutPrintln,
    /// `In.readline: (In) !-> Option<Str>`；EOF 是 `None`，坏 UTF-8 用 U+FFFD 替换。
    InReadline,
    /// `Fs.open: (Fs, Str, Str) !-> Result<File, FsErr>`。
    FsOpen,
    /// `Fs.with_open`：打开后执行回调，Ok / Err 两条路径都关闭文件。
    FsWithOpen,
    /// `File.read` / `File.write`：预期 IO 失败走 `Result`，不走 panic。
    FileRead,
    FileWrite,
    /// `File.with`：在回调返回后关闭文件。
    FileWith,
}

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

    /// 固定效应箭头（`->` `~>` `!->` `!~>`）。
    #[cfg(test)]
    pub fn is_fixed(self) -> bool {
        !self.variable
    }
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
    /// 顶层 `import` 声明，按源码顺序（M7a）。
    pub imports: Vec<ImportDecl>,
    pub decls: Vec<Decl>,
}

/// `import core, effects`（M7a）：一条声明一行，模块名必须是小写标识符；
/// 点路径、`as` 改名与选择性导入由 parser 报 E4001，不进 AST。
#[derive(Clone, Debug, PartialEq)]
pub struct ImportDecl {
    pub names: Vec<Ident>,
    /// 从 `import` 关键字到声明末尾（含诊断后跳过的内容）。
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

impl Ident {
    /// eko 的约定：类型名与构造器名大写开头（`Shape`、`Some`），小写名字是普通绑定。
    pub fn is_upper(&self) -> bool {
        self.name.chars().next().is_some_and(char::is_uppercase)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    Private,
    Public,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Decl {
    pub name: Ident,
    pub span: Span,
    pub visibility: Visibility,
    pub kind: DeclKind,
}

#[derive(Clone, Debug, PartialEq)]
pub enum DeclKind {
    Func(FuncDecl),
    Binding(Binding),
    /// `Shape: type = | Circle … | Rect {…}`：和类型声明（M4）；`Tree<a>: type` 带静态参数（M8）。
    Type(TypeDecl),
    /// `Name<a>: alias = T`。M8 只保留语法树，透明同义语义在 M9 实现。
    Alias(AliasDecl),
    /// `Name<a>: opaque type = T` 或带变体的 opaque 和类型。M8 只保留语法树。
    Opaque(TypeDecl),
    /// 已诊断、不再处理的声明；仍占一个 `DefId`。
    Error,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FuncDecl {
    /// `Type.name` 方法的 owner；普通自由函数为 `None`（M6 UFCS）。
    pub owner: Option<Ident>,
    /// 名字后的显式静态类型参数：`id<a>`。M8 保留旧式隐式泛型作兼容路径。
    pub static_params: Vec<Ident>,
    /// 签名末尾的 `where a <: T` 约束。
    pub bounds: Vec<WhereBound>,
    pub params: Vec<Param>,
    /// 声明的返回类型；`None` 表示省略（M5：`double: (x: Int) = x * 2`，由函数体推断）。
    pub ret: Option<Type>,
    /// 声明的箭头（`->` / `~>` / `!->` / `!~>`），决定函数体允许的效应。
    /// 省略箭头与返回类型的纯函数记作 `PURE`（parser 保证只有参数全命名的非空参数表可以省）。
    pub arrow: ArrowKind,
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
    /// 带注解的泛型值可写 `nothing<a>: Option<a>`；`:=` 推断绑定为空。
    pub static_params: Vec<Ident>,
    pub bounds: Vec<WhereBound>,
    /// 顶层绑定的注解类型；`None` 是 `名字 := 值`（M5：类型由右边推断）。
    pub ty: Option<Type>,
    pub init: Block,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TypeDecl {
    /// `Tree<a>: type` 的静态类型参数，按声明顺序；非泛型为空。
    /// 参数名小写开头且互不重复（parser 保证），变体载荷里以 `TypeKind::Name` 引用。
    pub params: Vec<Ident>,
    /// 和类型的变体；newtype 没有变体。
    pub variants: Vec<Variant>,
    /// `Name: type = T` 的表示类型（M6）。`Some` 时是透明 newtype，
    /// `variants` 为空；和类型则为 `None`。
    pub representation: Option<Type>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct AliasDecl {
    pub params: Vec<Ident>,
    pub target: Type,
}

#[derive(Clone, Debug, PartialEq)]
pub struct WhereBound {
    pub var: Ident,
    pub upper: Type,
    /// 从类型变量到上界末尾，覆盖 `<:`。
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Variant {
    pub name: Ident,
    /// 载荷：单个位置类型，或命名字段（记录载荷）。没有就是空构造器。
    pub payload: Option<VariantPayload>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum VariantPayload {
    /// `| Circle Float`：一个位置参数。
    Positional(Type),
    /// `| Rect {w: Float, h: Float}`：按名字写字段，按声明顺序作位置。
    Record(Vec<TypeRecordField>),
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
    /// `(x: Int, ...) -> R`。顶层声明里参数全命名时可以省略箭头与返回类型（两者都是 `None`，
    /// parser 把它变成 `FuncDecl { ret: None, arrow: PURE }`）；其他位置的省略形式由检查器拒绝。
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
    /// `Head<A, B>`：统一静态类型应用（M8）；迁移期也接受带弃用诊断的 `Head A B`。
    /// 内建的 `Option<T>` / `Result<T, E>`（M4）与用户泛型（M5，
    /// 参数个数由检查器对照 `TypeDecl.params`）。小写名字单独出现（`a`）是类型变量。
    App {
        head: Ident,
        args: Vec<Type>,
    },
    /// `core.Shape` / `core.Box<Int>`：模块限定的类型名（M7a / M8）。`args` 与 `App` 同一口径，
    /// 空的是裸限定名；未限定的名字仍是 `Name` / `App`。只接受单个 `模块.类型`，
    /// 更长的点路径由 parser 报 E4001，不产生嵌套限定。
    Qualified {
        module: Ident,
        name: Ident,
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
    /// `x = expr` / `x += expr`：只重新绑定局部 `var`，不是可链式表达式（M7c）。
    Assign(Box<Assign>),
    /// `x <- expr` / `_ <- expr`：`None` / `Err` 原样提前返回，其余取出载荷（M4）。
    EarlyReturn(Box<EarlyReturn>),
    Expr(Box<Expr>),
}

impl BlockItem {
    pub fn span(&self) -> Span {
        match self {
            BlockItem::Let(l) => l.span,
            BlockItem::Assign(a) => a.span,
            BlockItem::EarlyReturn(e) => e.span,
            BlockItem::Expr(e) => e.span,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Let {
    pub name: Ident,
    /// `false` 是不可变绑定；`true` 是函数内的局部 `var`（M7c）。
    pub mutable: bool,
    /// 局部绑定的注解类型；`None` 是 `名字 := 右边`（M5：类型由右边推断）。
    pub ty: Option<Type>,
    pub init: Expr,
    pub span: Span,
    /// 名称解析填入。
    pub local: Option<LocalId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssignOp {
    Set,
    Add,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Assign {
    pub name: Ident,
    pub op: AssignOp,
    pub value: Expr,
    pub span: Span,
    /// 名称解析填入；只能指向 `LocalKind::Var`。
    pub local: Option<LocalId>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct EarlyReturn {
    /// `None` 是 `_ <- expr`：只检查提前返回，不绑定载荷。
    pub name: Option<Ident>,
    /// `名字: 类型 <- expr` 的可选注解：载荷类型必须与它一致，绑定取注解类型。
    pub ty: Option<Type>,
    pub init: Expr,
    pub span: Span,
    /// 名称解析填入（`_` 没有绑定）。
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
    /// `x[i]`：list 元素或 Str 的码点；越界中止，负下标从末尾数（M4）。
    Index {
        obj: Box<Expr>,
        index: Box<Expr>,
    },
    /// `x[a:b]`（也写 `a..b` / `a..=b`）：切片，两端 clamp、不中止（M4）。
    Slice {
        obj: Box<Expr>,
        start: Option<Box<Expr>>,
        end: Option<Box<Expr>>,
        inclusive: bool,
    },
    /// `case 被匹配值: 模式 -> 分支 …`；没有被匹配值时是一排守卫（M4）。
    Case(Box<CaseExpr>),
    /// `x.f` / `x.f()`：字段或 UFCS 调用（M6）。
    Member {
        obj: Box<Expr>,
        name: Ident,
    },
    /// `x.with(field: value, …)`：不可变记录更新，保留 newtype 牌子（M6）。
    With {
        obj: Box<Expr>,
        fields: Vec<RecordField>,
    },
    Error,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CaseExpr {
    /// `case:` 没有被匹配值：模式只能是 `_`，分支靠守卫分派。
    pub scrutinee: Option<Expr>,
    pub branches: Vec<Branch>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Branch {
    pub pattern: Pattern,
    /// `模式 if 条件`：守卫为 `False` 时落到下一分支。
    pub guard: Option<Expr>,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Var {
    Top(DefId),
    Local(LocalId),
    /// 构造器引用（含内建的 `None` / `Some` / `Ok` / `Err`）。
    Ctor(CtorId),
    /// 内建函数（`length` / `get` / `Int.div` / `abort` / `assert`……）。
    Builtin(Builtin),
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
    /// `++`：Str 连接与持久化 list 连接共用（M3b）。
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

/// `case` 分支的模式（M4）。
#[derive(Clone, Debug, PartialEq)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum PatternKind {
    /// `_`：匹配任何值。
    Wild,
    /// 小写名字：绑定被匹配的值。
    Binding {
        name: Ident,
        /// 名称解析填入。
        local: Option<LocalId>,
    },
    /// `e: ParseErr`：按类型分组匹配，绑定值保持原形状但静态类型收窄（M6）。
    Typed {
        name: Ident,
        ty: Type,
        local: Option<LocalId>,
    },
    /// 字面量：`0`、`'a'`、`True`、`"s"`、`()`。
    Lit(Lit),
    /// 构造器模式：`None`、`Some p`、`Err (Msg m)`、`Rect {w, h: hh, _, ..}`。
    Ctor(Box<CtorPattern>),
    /// 元组模式：`(a, b)`，元数必须相等。
    Tuple(Vec<Pattern>),
    /// 语法错误已报；检查器按 `_` 处理。
    Error,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CtorPattern {
    /// 模块限定（M7a）：`core.Circle x` 的 `core`；未限定的构造器是 `None`。
    /// 只接受单个 `模块.构造器`，更长的点路径由 parser 报 E4001。
    pub module: Option<Ident>,
    pub name: Ident,
    /// 名称解析填入；未定义的构造器是 `None`（已报 E2002）。
    pub ctor: Option<CtorId>,
    /// 位置载荷模式：`Some p`、`Err (Msg m)`。设计里至多一个；多写的不在语法层拒绝，
    /// 由检查器报 E3003（`Cat a b`），与表达式位的构造器应用同一口径。
    pub args: Vec<Pattern>,
    /// 记录载荷：`Rect {w, h: hh, _, ..}`。`_` 按位置丢弃，名字按名字匹配。
    pub fields: Vec<PatternField>,
    /// `..` 收尾：没列出的字段都是 `_`（只能一次、放最后，parser 保证）。
    pub rest: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct PatternField {
    /// `None` 是 `_`：按位置对应声明里的第 n 个字段。
    pub name: Option<Ident>,
    /// 字段名（简写 `{w}`）时是 `Binding { name: w }`。
    pub pattern: Pattern,
}
