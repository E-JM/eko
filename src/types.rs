//! 检查器内部类型与效应，以及 M5 的 Hindley–Milner 推断核心（类型变量、替换、合一、
//! 泛化 / 实例化）。入口分 `infer`（推导）与 `check`（按期望类型检查）两层；上行与 M6 的
//! 方差不在这里——合一只有等式，检查位的放宽在 `check.rs`。
//!
//! 类型形状按 PLAN 5.4 / 5.5 预留：函数类型带效应，七种箭头映射成同一套
//! `{world, abort, variable}`。M4 加入和类型（`Sum`：内建 `Option` / `Result` / `IntErr` 与
//! 用户 `type` 声明）、构造器编号与 `abort` 的“不返回”类型 `Abort`（任何期望类型都接受它）。
//!
//! M5 加入两种类型变量：
//!
//! - `Type::Var(TVar)`：推断变量，答案写在 [`Infer`] 的替换表里（每个变量一条 `link`）。
//!   带层级（Rémy 的 level）：进入 lambda 体与 let 右边时层级加一，泛化只量化层级高于当前
//!   层级的变量，所以外层环境里的变量不会被内层 let 偷走。
//! - `Type::Rigid(RigidVar)`：显式类型变量——函数签名里的裸小写名字（`(x: a) -> a`）与
//!   `Tree: type a` 的参数。它们在定义体内是固定的（不能与具体类型合一），声明检查完后才
//!   被量化进 [`Scheme`]；相互递归的 SCC 内引用同一成员时只实例化这些显式变量，推断出来的
//!   部分保持单态，避免不健全的多态递归。
//!
//! 每个推断变量记着来源（[`VarOrigin`]）：既是诊断里的“约束来源”标签，也决定它算不算
//! “已受约束”——`[]` / `None` / `Ok` / `Err` / 裸构造器引入的变量到声明结束仍未绑定，就是
//! E3007（不盲目生成无意义的多态值），而 lambda 参数、实例化出来的变量泛化成 `∀` 是正常的。

use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;

use crate::ast::{ArrowKind, DefId};
use crate::span::Span;

/// `?` 箭头绑定的效应变量。M4 里永远不出现 `Some`；实例化在 M7d。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EffectVar(pub u32);

/// 内部统一效应表示（PLAN 5.5）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Effect {
    pub world: bool,
    pub abort: bool,
    pub variable: Option<EffectVar>,
}

impl Effect {
    pub const PURE: Effect = Effect {
        world: false,
        abort: false,
        variable: None,
    };

    /// 把 `other` 用到的效应并进来（顺序组合取并）。
    pub fn union(self, other: Effect) -> Effect {
        Effect {
            world: self.world || other.world,
            abort: self.abort || other.abort,
            variable: self.variable.or(other.variable),
        }
    }

    /// `used` 的效应是否装得进 `self`（声明）：`->` 装不下 `~>`，反过来可以。
    /// 效应已是子类型（types.eko 协变节），这是检查位唯一放宽的规则。
    pub fn allows(self, used: Effect) -> bool {
        (!used.world || self.world) && (!used.abort || self.abort) && used.variable.is_none()
    }

    /// 四种固定箭头里与这个效应对应的那种；带效应变量的不属于 M4。
    pub fn arrow(self) -> Option<ArrowKind> {
        Some(match (self.world, self.abort, self.variable) {
            (false, false, None) => ArrowKind::PURE,
            (false, true, None) => ArrowKind::ABORT,
            (true, false, None) => ArrowKind::WORLD,
            (true, true, None) => ArrowKind::WORLD_ABORT,
            _ => return None,
        })
    }
}

impl ArrowKind {
    /// 表面箭头 → 统一效应。`?` 的变量编号只是占位。
    pub fn effect(self) -> Effect {
        Effect {
            world: self.world,
            abort: self.abort,
            variable: self.variable.then_some(EffectVar(0)),
        }
    }
}

/// 和类型的身份：prelude 的 `Option` / `Result`、stdlib 的 `IntErr`，或用户的 `type` 声明。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SumId {
    Option,
    Result,
    IntErr,
    User(DefId),
}

/// 和类型应用：`Option Int`、`Result Int IntErr`、`Shape`、`Tree Int`。
/// 名字只用于诊断显示；相等与哈希仍只看 `id`（同一声明必同名），所以比较时不参与。
#[derive(Clone, Debug)]
pub struct SumType {
    pub id: SumId,
    pub name: Rc<str>,
    pub args: Vec<Type>,
}

/// newtype 应用：身份是声明 `DefId`，表示类型保存在检查器的声明表里。
/// `args` 与泛型和类型共用实例化、替换和方差机制；非泛型时为空。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NewtypeType {
    pub id: DefId,
    pub name: Rc<str>,
    pub args: Vec<Type>,
}

/// 推断变量：`Infer` 替换表里的下标。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TVar(pub u32);

/// 显式类型变量（签名里的裸小写名字、`type` 声明的参数）。相等只看 `id`：两个声明各自
/// 写的 `a` 是不同的变量，显示时同名加撇号区分。
#[derive(Clone, Debug)]
pub struct RigidVar {
    pub id: u32,
    pub name: Rc<str>,
}

impl PartialEq for RigidVar {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for RigidVar {}

impl std::hash::Hash for RigidVar {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

/// 检查器内部类型。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    Int,
    Bool,
    Str,
    /// Unicode 标量值（M3b）；与 String / Int 之间没有隐式转换。
    Char,
    Unit,
    /// list：元素类型可以是类型变量（空 list 字面量 / 泛型参数）。
    List(Box<Type>),
    /// 元组：至少两个元素，按位置结构相等。
    Tuple(Vec<Type>),
    /// 结构记录：字段按名字排序存放，类型相等与字段顺序无关（M3b）。
    Record(Vec<(String, Type)>),
    /// 函数类型：参数、返回类型、效应。顶层函数签名、参数位与绑定注解里的函数类型、
    /// lambda 的期望类型都是它；带 `?` 的箭头在 resolve_type 被拒绝（M7d）。
    Fn {
        params: Vec<Type>,
        ret: Box<Type>,
        effect: Effect,
    },
    /// 和类型（M4）：构造器标签 + 载荷；类型参数与用户泛型共用 `args`。
    Sum(SumType),
    /// 透明 newtype（M6）：编译期有独立牌子，运行时就是表示值。
    Newtype(NewtypeType),
    /// 推断变量（M5）。
    Var(TVar),
    /// 显式类型变量（M5）：定义体内 rigid，声明结束后量化。
    Rigid(RigidVar),
    /// `abort(…)` 的类型：不返回。它可以满足任何期望类型，也不会出现在任何声明里。
    Abort,
    /// 已报错，用来避免级联诊断；与任何类型都合一。
    Error,
}

/// 推断变量从哪来。既是诊断里的“约束来源”，也决定它算不算“已受约束”：
/// lambda 参数、省略的返回类型与模式绑定的变量是 `determined`——它们泛化成 `∀` 是程序的
/// 本来意思；字面量与实例化出来的变量到最后还没绑定就是 E3007。
#[derive(Clone, Debug)]
pub enum VarOrigin {
    /// 空 list `[]` 的元素类型。
    EmptyList,
    /// `None` 的载荷类型。
    None,
    /// `Ok v` 的错误类型（成功类型是 `v` 的类型）。
    Ok(Type),
    /// `Err e` 的成功类型（错误类型是 `e` 的类型）。
    Err(Type),
    /// 没有期望类型时构造器的类型参数：`Leaf` 的 `Tree a` 里的 `a`。
    CtorParam {
        ctor: String,
        owner: String,
        param: String,
    },
    /// 推断位 lambda 的参数。
    LambdaParam(String),
    /// 省略的返回类型。
    Ret(String),
    /// 引用泛型定义（顶层 scheme、局部 `:=` 的 scheme）时实例化出来的变量。
    Ref(String),
    /// 把函数值当被调方时，为它的参数 / 返回类型补的变量。
    Call(String),
    /// 模式匹配把被匹配值（推断变量）定成某个形状时补的变量，如 `Some v` 的 `v`。
    Pattern(String),
}

impl VarOrigin {
    /// 这个来源是否让变量“已受约束”（见类型文档）：lambda 参数、省略的返回类型、模式
    /// 绑定——它们泛化成 `∀` 是程序的本来意思。
    fn determined(&self) -> bool {
        matches!(
            self,
            VarOrigin::LambdaParam(_) | VarOrigin::Ret(_) | VarOrigin::Pattern(_)
        )
    }

    /// 诊断里“这个变量是在哪引入的”。
    pub fn describe(&self) -> String {
        match self {
            VarOrigin::EmptyList => "空 list `[]` 的元素类型".to_string(),
            VarOrigin::None => "`None` 的载荷类型".to_string(),
            VarOrigin::Ok(_) => "`Ok …` 的错误类型".to_string(),
            VarOrigin::Err(_) => "`Err …` 的成功类型".to_string(),
            VarOrigin::CtorParam { ctor, param, .. } => {
                format!("构造器 `{ctor}` 的类型参数 `{param}`")
            }
            VarOrigin::LambdaParam(name) => format!("lambda 参数 `{name}`"),
            VarOrigin::Ret(name) => format!("`{name}` 省略的返回类型"),
            VarOrigin::Ref(name) => format!("引用 {name} 时实例化的类型变量"),
            VarOrigin::Call(name) if name == "函数值" => {
                "调用函数值时为它的参数 / 返回类型补的变量".to_string()
            }
            VarOrigin::Call(name) => format!("调用 `{name}` 时的参数 / 返回类型"),
            VarOrigin::Pattern(name) => format!("模式 `{name}` 的被匹配值 / 载荷"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundKind {
    /// `T <: a`。
    Lower,
    /// `a <: T`。
    Upper,
}

#[derive(Clone, Debug)]
pub struct TypeBound {
    pub kind: BoundKind,
    pub ty: Type,
    pub span: Span,
}

/// 替换表里一个推断变量的状态。等价类以根变量（`link` 为 `None` 的那个）的记录为准：
/// 并入时 `determined` 取或、层级取最小，边界约束合并。
#[derive(Clone, Debug)]
pub struct VarInfo {
    /// `Some(t)`：已绑定到 `t`（`Type::Var` 表示并入了另一个变量）。
    pub link: Option<Type>,
    /// 泛化层级：只量化层级高于当前层级的变量。
    pub level: u32,
    /// 等价类里是否有“有意义”的来源（lambda 参数、省略的返回类型）。
    pub determined: bool,
    /// 引入这个变量的源码位置。
    pub span: Span,
    pub origin: VarOrigin,
    /// 从泛型方案实例化带来的下界 / 上界；合一本身不检查它们。
    pub bounds: Vec<TypeBound>,
}

/// 显式类型变量的登记：名字与声明位置，给 rigid 不匹配的诊断作标签。
#[derive(Clone, Debug)]
pub struct RigidInfo {
    pub name: String,
    pub span: Span,
    /// `函数 `id` 的签名` / `类型 `Tree` 的参数`。
    pub what: String,
}

/// 类型方案：`vars` 里是量化的变量（在 `ty` 里自由出现、在替换表里永远未绑定），
/// `vars` 为空就是单态。`ty` 总是 resolved 过的（里面没有已绑定的变量）。
#[derive(Clone, Debug)]
pub struct Scheme {
    pub vars: Vec<TVar>,
    pub ty: Type,
    /// 量化变量的上行约束；实例化时与类型一起替换并复制给 fresh 变量。
    pub bounds: Vec<(TVar, TypeBound)>,
}

/// 合一失败。`Mismatch` 的两个类型是**最内层**不一致的那一对（都 resolved 过）；
/// `Occurs` 是无限类型。
#[derive(Clone, Debug)]
pub enum UnifyError {
    Mismatch { left: Type, right: Type },
    Occurs { var: TVar, ty: Type },
}

impl NewtypeType {
    pub fn new(id: DefId, name: &str, args: Vec<Type>) -> NewtypeType {
        NewtypeType {
            id,
            name: Rc::from(name),
            args,
        }
    }
}

impl SumType {
    pub fn new(id: SumId, name: &str, args: Vec<Type>) -> SumType {
        SumType {
            id,
            name: Rc::from(name),
            args,
        }
    }
}

impl PartialEq for SumType {
    /// 名字由声明决定，不参与相等：`SumId::User(DefId(3))` 的名字恒为它的声明名。
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id && self.args == other.args
    }
}

impl Eq for SumType {}

impl Type {
    pub fn list(elem: Type) -> Type {
        Type::List(Box::new(elem))
    }

    pub fn sum(id: SumId, name: &str, args: Vec<Type>) -> Type {
        Type::Sum(SumType::new(id, name, args))
    }

    pub fn newtype(id: DefId, name: &str, args: Vec<Type>) -> Type {
        Type::Newtype(NewtypeType::new(id, name, args))
    }

    pub fn fn_(params: Vec<Type>, ret: Type, effect: Effect) -> Type {
        Type::Fn {
            params,
            ret: Box::new(ret),
            effect,
        }
    }

    pub fn as_sum(&self) -> Option<&SumType> {
        match self {
            Type::Sum(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_fn(&self) -> Option<(&[Type], &Type, Effect)> {
        match self {
            Type::Fn {
                params,
                ret,
                effect,
            } => Some((params, ret, *effect)),
            _ => None,
        }
    }

    /// 类型里是否（递归地）含函数值。函数值不可比较（设计未定义函数相等），这样的类型
    /// 不能 `==` / `!=`，也不能插值显示——容器不能绕过这条规则（M3b）。检查器沿用户和类型
    /// 的声明表展开，这里的版本只看类型本身（单元测试用）。
    #[cfg(test)]
    pub fn contains_fn(&self) -> bool {
        match self {
            Type::Fn { .. } => true,
            Type::List(elem) => elem.contains_fn(),
            Type::Tuple(elems) => elems.iter().any(Type::contains_fn),
            Type::Record(fields) => fields.iter().any(|(_, t)| t.contains_fn()),
            Type::Sum(sum) => sum.args.iter().any(Type::contains_fn),
            Type::Newtype(newtype) => newtype.args.iter().any(Type::contains_fn),
            Type::Int
            | Type::Bool
            | Type::Str
            | Type::Char
            | Type::Unit
            | Type::Abort
            | Type::Error
            | Type::Var(_)
            | Type::Rigid(_) => false,
        }
    }
}

impl fmt::Display for Type {
    /// 不带替换表的显示：推断变量只能显示成 `_`。诊断请用 [`Infer::show`]，它解析变量并
    /// 给未绑定的变量起名（`?a`、`?b`……）。
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Type::Int => f.write_str("Int"),
            Type::Bool => f.write_str("Bool"),
            Type::Str => f.write_str("String"),
            Type::Char => f.write_str("Char"),
            Type::Unit => f.write_str("()"),
            Type::Error => f.write_str("<错误>"),
            Type::Abort => f.write_str("abort"),
            Type::Var(_) => f.write_str("_"),
            Type::Rigid(r) => f.write_str(&r.name),
            Type::List(elem) => write!(f, "[{elem}]"),
            Type::Tuple(elems) => {
                let elems: Vec<String> = elems.iter().map(ToString::to_string).collect();
                write!(f, "({})", elems.join(", "))
            }
            Type::Record(fields) => {
                let fields: Vec<String> = fields.iter().map(|(n, t)| format!("{n}: {t}")).collect();
                write!(f, "{{{}}}", fields.join(", "))
            }
            Type::Sum(sum) => {
                f.write_str(&sum.name)?;
                for arg in &sum.args {
                    write!(f, " {arg}")?;
                }
                Ok(())
            }
            Type::Newtype(newtype) => {
                f.write_str(&newtype.name)?;
                for arg in &newtype.args {
                    write!(f, " {arg}")?;
                }
                Ok(())
            }
            Type::Fn {
                params,
                ret,
                effect,
            } => {
                let params: Vec<String> = params.iter().map(ToString::to_string).collect();
                let arrow = effect
                    .arrow()
                    .map(|a| a.to_string())
                    .unwrap_or_else(|| "->".to_string());
                write!(f, "({}) {arrow} {ret}", params.join(", "))
            }
        }
    }
}

/// 推断核心：替换表 + 层级。所有方法都可变地改表；类型本身是不可变的树。
#[derive(Debug)]
pub struct Infer {
    pub vars: Vec<VarInfo>,
    pub rigids: Vec<RigidInfo>,
    /// 当前泛化层级：顶层声明体为 1，lambda 体 / let 右边各加一。
    pub level: u32,
}

impl Default for Infer {
    fn default() -> Self {
        Self::new()
    }
}

impl Infer {
    pub fn new() -> Infer {
        Infer {
            vars: Vec::new(),
            rigids: Vec::new(),
            level: 0,
        }
    }

    /// 新的推断变量。
    pub fn fresh(&mut self, level: u32, span: Span, origin: VarOrigin) -> TVar {
        let id = TVar(self.vars.len() as u32);
        self.vars.push(VarInfo {
            link: None,
            level,
            determined: origin.determined(),
            span,
            origin,
            bounds: Vec::new(),
        });
        id
    }

    /// 当前层级的推断变量。
    pub fn fresh_here(&mut self, span: Span, origin: VarOrigin) -> TVar {
        let level = self.level;
        self.fresh(level, span, origin)
    }

    /// 新的显式类型变量。
    pub fn fresh_rigid(&mut self, name: &str, span: Span, what: impl Into<String>) -> RigidVar {
        let id = self.rigids.len() as u32;
        self.rigids.push(RigidInfo {
            name: name.to_string(),
            span,
            what: what.into(),
        });
        RigidVar {
            id,
            name: Rc::from(name),
        }
    }

    pub fn rigid_info(&self, r: &RigidVar) -> &RigidInfo {
        &self.rigids[r.id as usize]
    }

    pub fn info(&self, v: TVar) -> &VarInfo {
        &self.vars[v.0 as usize]
    }

    /// 把 `v` 所在等价类标成“已受约束”（比如它是在按一个已报错的期望类型检查时产生的，
    /// 不能再为它报 E3007 级联）。
    pub fn mark_determined(&mut self, v: TVar) {
        if let Type::Var(root) = self.resolve_var(v) {
            self.vars[root.0 as usize].determined = true;
        }
    }

    /// 只跟到根：未绑定时是 `Var(root)`，否则是它绑定的类型（不深入容器）。
    pub fn resolve_var(&self, v: TVar) -> Type {
        let mut cur = v;
        loop {
            match &self.vars[cur.0 as usize].link {
                None => return Type::Var(cur),
                Some(Type::Var(next)) => cur = *next,
                Some(t) => return t.clone(),
            }
        }
    }

    /// 把类型里所有已绑定的变量换成它们的答案（zoning）。未绑定的变量保留为根变量。
    pub fn resolve(&self, t: &Type) -> Type {
        match t {
            Type::Var(v) => match self.resolve_var(*v) {
                Type::Var(root) => Type::Var(root),
                bound => self.resolve(&bound),
            },
            Type::List(elem) => Type::List(Box::new(self.resolve(elem))),
            Type::Tuple(elems) => Type::Tuple(elems.iter().map(|e| self.resolve(e)).collect()),
            Type::Record(fields) => Type::Record(
                fields
                    .iter()
                    .map(|(n, t)| (n.clone(), self.resolve(t)))
                    .collect(),
            ),
            Type::Sum(sum) => Type::Sum(SumType::new(
                sum.id,
                &sum.name,
                sum.args.iter().map(|a| self.resolve(a)).collect(),
            )),
            Type::Newtype(newtype) => Type::Newtype(NewtypeType::new(
                newtype.id,
                &newtype.name,
                newtype.args.iter().map(|a| self.resolve(a)).collect(),
            )),
            Type::Fn {
                params,
                ret,
                effect,
            } => Type::Fn {
                params: params.iter().map(|p| self.resolve(p)).collect(),
                ret: Box::new(self.resolve(ret)),
                effect: *effect,
            },
            _ => t.clone(),
        }
    }

    /// 合一：成功时改写替换表；失败时不回滚（调用方报错后不再依赖这两个类型）。
    /// `Error` 与 `Abort` 和任何类型合一。函数类型要求效应相等（检查位的效应子类型在
    /// `check.rs` 的 `expect_type` 里放宽）。
    pub fn unify(&mut self, a: &Type, b: &Type) -> Result<(), UnifyError> {
        let a = self.resolve(a);
        let b = self.resolve(b);
        self.unify_resolved(&a, &b)
    }

    fn unify_resolved(&mut self, a: &Type, b: &Type) -> Result<(), UnifyError> {
        use Type::*;
        if a == b {
            return Ok(());
        }
        match (a, b) {
            (Error, _) | (_, Error) | (Abort, _) | (_, Abort) => Ok(()),
            (Var(v), Var(w)) => {
                self.union(*v, *w);
                Ok(())
            }
            (Var(v), _) => self.bind(*v, b.clone()),
            (_, Var(w)) => self.bind(*w, a.clone()),
            (List(x), List(y)) => self.unify(x, y),
            (Tuple(x), Tuple(y)) => {
                if x.len() != y.len() {
                    return Err(self.mismatch(a, b));
                }
                for (p, q) in x.iter().zip(y) {
                    self.unify(p, q)?;
                }
                Ok(())
            }
            (Record(x), Record(y)) => {
                if x.len() != y.len() {
                    return Err(self.mismatch(a, b));
                }
                for ((nx, px), (ny, py)) in x.iter().zip(y) {
                    if nx != ny {
                        return Err(self.mismatch(a, b));
                    }
                    self.unify(px, py)?;
                }
                Ok(())
            }
            (Sum(x), Sum(y)) => {
                if x.id != y.id || x.args.len() != y.args.len() {
                    return Err(self.mismatch(a, b));
                }
                for (p, q) in x.args.iter().zip(&y.args) {
                    self.unify(p, q)?;
                }
                Ok(())
            }
            (Newtype(x), Newtype(y)) => {
                if x.id != y.id || x.args.len() != y.args.len() {
                    return Err(self.mismatch(a, b));
                }
                for (p, q) in x.args.iter().zip(&y.args) {
                    self.unify(p, q)?;
                }
                Ok(())
            }
            (
                Fn {
                    params: px,
                    ret: rx,
                    effect: ex,
                },
                Fn {
                    params: py,
                    ret: ry,
                    effect: ey,
                },
            ) => {
                if px.len() != py.len() {
                    return Err(self.mismatch(a, b));
                }
                for (p, q) in px.iter().zip(py) {
                    self.unify(p, q)?;
                }
                self.unify(rx, ry)?;
                // 效应是函数类型的一部分；检查位的子类型在 `expect_type` 里放宽。放在最后，
                // 参数 / 返回类型的不一致先报出来（更具体）。
                if ex != ey {
                    return Err(self.mismatch(a, b));
                }
                Ok(())
            }
            _ => Err(self.mismatch(a, b)),
        }
    }

    fn mismatch(&self, a: &Type, b: &Type) -> UnifyError {
        UnifyError::Mismatch {
            left: a.clone(),
            right: b.clone(),
        }
    }

    /// 两个未绑定变量并入一个等价类：根取 `a`，层级取最小，`determined` 取或。
    fn union(&mut self, a: TVar, b: TVar) {
        if a == b || self.vars[b.0 as usize].link.is_some() {
            return;
        }
        let (level, determined, bounds) = {
            let b_info = &self.vars[b.0 as usize];
            (b_info.level, b_info.determined, b_info.bounds.clone())
        };
        let a_info = &mut self.vars[a.0 as usize];
        a_info.level = a_info.level.min(level);
        a_info.determined |= determined;
        a_info.bounds.extend(bounds);
        self.vars[b.0 as usize].link = Some(Type::Var(a));
    }

    /// `?v := t`：先做 occurs check（顺手把 `t` 里变量的层级压到不高于 `v` 的层级）。
    fn bind(&mut self, v: TVar, t: Type) -> Result<(), UnifyError> {
        if let Type::Var(w) = t {
            self.union(v, w);
            return Ok(());
        }
        let level = self.vars[v.0 as usize].level;
        if self.occurs(v, &t, level) {
            return Err(UnifyError::Occurs { var: v, ty: t });
        }
        self.vars[v.0 as usize].link = Some(t);
        Ok(())
    }

    /// `v` 是否出现在 `t` 里；遍历时把遇到的未绑定变量的层级压到 `max_level 以下。
    fn occurs(&mut self, v: TVar, t: &Type, max_level: u32) -> bool {
        match t {
            Type::Var(w) => {
                if *w == v {
                    return true;
                }
                let info = &mut self.vars[w.0 as usize];
                if info.link.is_none() {
                    info.level = info.level.min(max_level);
                }
                false
            }
            Type::List(elem) => self.occurs(v, elem, max_level),
            Type::Tuple(elems) => elems.iter().any(|e| self.occurs(v, e, max_level)),
            Type::Record(fields) => fields.iter().any(|(_, t)| self.occurs(v, t, max_level)),
            Type::Sum(sum) => sum.args.iter().any(|t| self.occurs(v, t, max_level)),
            Type::Newtype(newtype) => newtype.args.iter().any(|t| self.occurs(v, t, max_level)),
            Type::Fn { params, ret, .. } => {
                params.iter().any(|p| self.occurs(v, p, max_level))
                    || self.occurs(v, ret, max_level)
            }
            Type::Int
            | Type::Bool
            | Type::Str
            | Type::Char
            | Type::Unit
            | Type::Abort
            | Type::Error
            | Type::Rigid(_) => false,
        }
    }

    /// `t` 里自由出现（resolved 后仍未绑定）的变量，按出现顺序去重。
    pub fn free_vars(&self, t: &Type) -> Vec<TVar> {
        let mut out = Vec::new();
        self.collect_free(t, &mut out);
        out
    }

    fn collect_free(&self, t: &Type, out: &mut Vec<TVar>) {
        match t {
            Type::Var(v) => {
                if let Type::Var(root) = self.resolve_var(*v) {
                    if !out.contains(&root) {
                        out.push(root);
                    }
                }
            }
            Type::List(elem) => self.collect_free(elem, out),
            Type::Tuple(elems) => elems.iter().for_each(|e| self.collect_free(e, out)),
            Type::Record(fields) => fields.iter().for_each(|(_, t)| self.collect_free(t, out)),
            Type::Sum(sum) => sum.args.iter().for_each(|t| self.collect_free(t, out)),
            Type::Newtype(newtype) => newtype.args.iter().for_each(|t| self.collect_free(t, out)),
            Type::Fn { params, ret, .. } => {
                params.iter().for_each(|p| self.collect_free(p, out));
                self.collect_free(ret, out);
            }
            Type::Int
            | Type::Bool
            | Type::Str
            | Type::Char
            | Type::Unit
            | Type::Abort
            | Type::Error
            | Type::Rigid(_) => {}
        }
    }

    /// 泛化：`t` 里层级高于 `level` 的自由变量全部量化。调用方负责保证这符合 let 规则
    /// （let 右边在 `level + 1` 推断、lambda 体在 `level + 1` 推断）。
    pub fn generalize(&self, t: &Type, level: u32) -> Scheme {
        let ty = self.resolve(t);
        let vars: Vec<TVar> = self
            .free_vars(&ty)
            .into_iter()
            .filter(|v| self.vars[v.0 as usize].level > level)
            .collect();
        let mut bounds = Vec::new();
        for &v in &vars {
            for bound in &self.vars[v.0 as usize].bounds {
                bounds.push((v, bound.clone()));
            }
        }
        Scheme { vars, ty, bounds }
    }

    /// 实例化：量化变量换成当前层级的新变量（来源 `origin`，用于诊断）。
    pub fn instantiate(&mut self, scheme: &Scheme, span: Span, origin: VarOrigin) -> Type {
        if scheme.vars.is_empty() {
            return scheme.ty.clone();
        }
        let mut map: HashMap<TVar, TVar> = HashMap::with_capacity(scheme.vars.len());
        for &v in &scheme.vars {
            let fresh = self.fresh_here(span, origin.clone());
            map.insert(v, fresh);
        }
        for (v, bound) in &scheme.bounds {
            let Some(&fresh) = map.get(v) else {
                continue;
            };
            let ty = rewrite(&bound.ty, &mut |leaf| match leaf {
                Type::Var(v) => match self.resolve_var(*v) {
                    Type::Var(root) => map.get(&root).copied().map(Type::Var),
                    _ => None,
                },
                _ => None,
            });
            self.vars[fresh.0 as usize].bounds.push(TypeBound {
                kind: bound.kind,
                ty,
                span: bound.span,
            });
        }
        rewrite(&scheme.ty, &mut |leaf| match leaf {
            Type::Var(v) => match self.resolve_var(*v) {
                Type::Var(root) => map.get(&root).copied().map(Type::Var),
                _ => None,
            },
            _ => None,
        })
    }

    /// 把显式类型变量换成当前层级的新变量：相互递归的 SCC 内引用同一成员时，只实例化
    /// 签名里的显式变量，推断出来的部分（省略的返回类型）保持共享的单态。
    #[cfg(test)]
    pub fn instantiate_rigids(
        &mut self,
        t: &Type,
        rigids: &[RigidVar],
        span: Span,
        origin: VarOrigin,
    ) -> Type {
        self.instantiate_rigids_with_map(t, rigids, span, origin).0
    }

    pub fn instantiate_rigids_with_map(
        &mut self,
        t: &Type,
        rigids: &[RigidVar],
        span: Span,
        origin: VarOrigin,
    ) -> (Type, HashMap<u32, TVar>) {
        if rigids.is_empty() {
            return (t.clone(), HashMap::new());
        }
        let mut map: HashMap<u32, TVar> = HashMap::with_capacity(rigids.len());
        for r in rigids {
            let fresh = self.fresh_here(span, origin.clone());
            map.insert(r.id, fresh);
        }
        let ty = rewrite(t, &mut |leaf| match leaf {
            Type::Rigid(r) => map.get(&r.id).map(|v| Type::Var(*v)),
            _ => None,
        });
        (ty, map)
    }

    /// 把显式类型变量换成推断变量（声明检查完、要量化时用）。只换 `rigids` 里的；
    /// 新变量建在 `level` 层，调用方随后在更外层泛化。
    #[cfg(test)]
    pub fn derigidify(&mut self, t: &Type, rigids: &[RigidVar], level: u32) -> Type {
        self.derigidify_with_map(t, rigids, level).0
    }

    /// 同 `derigidify`，并返回 rigid → fresh 的映射供约束一起实例化。
    pub fn derigidify_with_map(
        &mut self,
        t: &Type,
        rigids: &[RigidVar],
        level: u32,
    ) -> (Type, HashMap<u32, TVar>) {
        if rigids.is_empty() {
            return (t.clone(), HashMap::new());
        }
        let mut map: HashMap<u32, TVar> = HashMap::new();
        let ty = rewrite(t, &mut |leaf| match leaf {
            Type::Rigid(r) => {
                let id = r.id;
                if !rigids.contains(r) {
                    return None;
                }
                let v = match map.get(&id) {
                    Some(v) => *v,
                    None => {
                        let info = self.rigid_info(r);
                        let (span, name, what) = (info.span, info.name.clone(), info.what.clone());
                        let v = self.fresh(
                            level,
                            span,
                            VarOrigin::Ret(format!("{what}的类型变量 `{name}`")),
                        );
                        map.insert(id, v);
                        v
                    }
                };
                Some(Type::Var(v))
            }
            _ => None,
        });
        (ty, map)
    }

    /// 诊断显示：解析替换，未绑定的推断变量按出现顺序命名 `?a`、`?b`……；显式变量用源码
    /// 里的名字，同名不同变量加撇号。
    pub fn show(&self, t: &Type) -> String {
        self.show_all(&[t]).remove(0)
    }

    pub fn show_all(&self, types: &[&Type]) -> Vec<String> {
        let mut namer = Namer::default();
        types
            .iter()
            .map(|t| self.fmt(&self.resolve(t), &mut namer))
            .collect()
    }

    fn fmt(&self, t: &Type, namer: &mut Namer) -> String {
        match t {
            Type::Var(v) => namer.name(*v),
            Type::Rigid(r) => namer.rigid(r.id, &r.name),
            Type::List(elem) => format!("[{}]", self.fmt(elem, namer)),
            Type::Tuple(elems) => {
                let parts: Vec<String> = elems.iter().map(|e| self.fmt(e, namer)).collect();
                format!("({})", parts.join(", "))
            }
            Type::Record(fields) => {
                let parts: Vec<String> = fields
                    .iter()
                    .map(|(n, t)| format!("{n}: {}", self.fmt(t, namer)))
                    .collect();
                format!("{{{}}}", parts.join(", "))
            }
            Type::Sum(sum) => {
                let mut out = sum.name.to_string();
                for arg in &sum.args {
                    out.push(' ');
                    out.push_str(&self.fmt(arg, namer));
                }
                out
            }
            Type::Newtype(newtype) => {
                let mut out = newtype.name.to_string();
                for arg in &newtype.args {
                    out.push(' ');
                    out.push_str(&self.fmt(arg, namer));
                }
                out
            }
            Type::Fn {
                params,
                ret,
                effect,
            } => {
                let parts: Vec<String> = params.iter().map(|p| self.fmt(p, namer)).collect();
                let arrow = effect
                    .arrow()
                    .map(|a| a.to_string())
                    .unwrap_or_else(|| "->".to_string());
                format!("({}) {arrow} {}", parts.join(", "), self.fmt(ret, namer))
            }
            _ => t.to_string(),
        }
    }
}

/// 类型树的重写：`leaf` 对叶子（变量、rigid）给出替换就替换，容器原样重建。
/// 实例化、去 rigid、类型参数替换共用。
pub fn rewrite(t: &Type, leaf: &mut dyn FnMut(&Type) -> Option<Type>) -> Type {
    if let Some(replacement) = leaf(t) {
        return replacement;
    }
    match t {
        Type::List(elem) => Type::List(Box::new(rewrite(elem, leaf))),
        Type::Tuple(elems) => Type::Tuple(elems.iter().map(|e| rewrite(e, leaf)).collect()),
        Type::Record(fields) => Type::Record(
            fields
                .iter()
                .map(|(n, t)| (n.clone(), rewrite(t, leaf)))
                .collect(),
        ),
        Type::Sum(sum) => Type::Sum(SumType::new(
            sum.id,
            &sum.name,
            sum.args.iter().map(|a| rewrite(a, leaf)).collect(),
        )),
        Type::Newtype(newtype) => Type::Newtype(NewtypeType::new(
            newtype.id,
            &newtype.name,
            newtype.args.iter().map(|a| rewrite(a, leaf)).collect(),
        )),
        Type::Fn {
            params,
            ret,
            effect,
        } => Type::Fn {
            params: params.iter().map(|p| rewrite(p, leaf)).collect(),
            ret: Box::new(rewrite(ret, leaf)),
            effect: *effect,
        },
        _ => t.clone(),
    }
}

/// 把用户类型载荷模板里的类型参数（rigid）换成应用点的实参：`Tree a` 的 `a := Int`。
/// 内建 `Option` / `Result` 的载荷不经过这里（由检查器按 `args` 现算）。
pub fn substitute_rigids(t: &Type, params: &[RigidVar], args: &[Type]) -> Type {
    if params.is_empty() || args.is_empty() {
        return t.clone();
    }
    rewrite(t, &mut |leaf| match leaf {
        Type::Rigid(r) => params
            .iter()
            .position(|p| p.id == r.id)
            .and_then(|i| args.get(i).cloned()),
        _ => None,
    })
}

/// 一次显示里的变量命名。
#[derive(Default)]
struct Namer {
    vars: HashMap<TVar, String>,
    rigids: HashMap<u32, String>,
    names: Vec<String>,
    next: usize,
}

impl Namer {
    fn name(&mut self, v: TVar) -> String {
        if let Some(s) = self.vars.get(&v) {
            return s.clone();
        }
        // a..z，然后 a1、b1……
        let letters = (b'a'..=b'z').map(|c| c as usize).collect::<Vec<_>>();
        let round = self.next / letters.len();
        let letter = (letters[self.next % letters.len()] as u8 as char).to_string();
        let base = if round == 0 {
            letter
        } else {
            format!("{letter}{round}")
        };
        self.next += 1;
        let name = format!("?{base}");
        self.vars.insert(v, name.clone());
        name
    }

    fn rigid(&mut self, id: u32, name: &str) -> String {
        if let Some(s) = self.rigids.get(&id) {
            return s.clone();
        }
        let mut candidate = name.to_string();
        while self.names.iter().any(|n| n == &candidate) {
            candidate.push('\'');
        }
        self.names.push(candidate.clone());
        self.rigids.insert(id, candidate.clone());
        candidate
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn span() -> Span {
        Span::default()
    }

    fn int_fn(t: Type) -> Type {
        Type::fn_(vec![Type::Int], t, Effect::PURE)
    }

    #[test]
    fn arrows_map_to_the_unified_effect() {
        assert_eq!(ArrowKind::PURE.effect(), Effect::PURE);
        assert_eq!(
            ArrowKind::ABORT.effect(),
            Effect {
                world: false,
                abort: true,
                variable: None
            }
        );
        assert_eq!(
            ArrowKind::WORLD.effect(),
            Effect {
                world: true,
                abort: false,
                variable: None
            }
        );
        assert_eq!(
            ArrowKind::WORLD_ABORT.effect(),
            Effect {
                world: true,
                abort: true,
                variable: None
            }
        );
        assert_eq!(
            ArrowKind::VARIABLE.effect(),
            Effect {
                world: false,
                abort: false,
                variable: Some(EffectVar(0))
            }
        );
        assert_eq!(
            ArrowKind::VARIABLE_WORLD.effect(),
            Effect {
                world: true,
                abort: false,
                variable: Some(EffectVar(0))
            }
        );
        assert_eq!(ArrowKind::PURE.to_string(), "->");
        assert_eq!(ArrowKind::VARIABLE_WORLD.to_string(), "!?->");
        assert!(ArrowKind::PURE.is_fixed() && ArrowKind::WORLD_ABORT.is_fixed());
        assert!(!ArrowKind::VARIABLE.is_fixed());
    }

    #[test]
    fn effects_union_and_allowance() {
        let pure = ArrowKind::PURE.effect();
        let abort = ArrowKind::ABORT.effect();
        let world = ArrowKind::WORLD.effect();
        let both = ArrowKind::WORLD_ABORT.effect();
        assert_eq!(pure.union(abort), abort);
        assert_eq!(abort.union(world), both);
        assert_eq!(both.union(abort), both);
        // 声明装得下使用：纯函数可以声明 ~>（过宽警告在 M7），但 ~> 装不进 ->
        assert!(abort.allows(pure));
        assert!(both.allows(abort));
        assert!(!pure.allows(abort));
        assert!(!abort.allows(world));
        assert!(!world.allows(abort));
        assert_eq!(pure.arrow(), Some(ArrowKind::PURE));
        assert_eq!(both.arrow(), Some(ArrowKind::WORLD_ABORT));
        assert_eq!(
            ArrowKind::VARIABLE.effect().arrow(),
            None,
            "带 ? 的效应不是固定箭头"
        );
    }

    #[test]
    fn display() {
        assert_eq!(Type::Int.to_string(), "Int");
        assert_eq!(Type::Unit.to_string(), "()");
        assert_eq!(Type::Char.to_string(), "Char");
        let f = Type::fn_(vec![Type::Int, Type::Str], Type::Bool, Effect::PURE);
        assert_eq!(f.to_string(), "(Int, String) -> Bool");
        let g = Type::fn_(vec![Type::Int], Type::Int, ArrowKind::WORLD_ABORT.effect());
        assert_eq!(g.to_string(), "(Int) !~> Int");
        let data = Type::Record(vec![
            ("p".to_string(), Type::Tuple(vec![Type::Int, Type::Char])),
            ("xs".to_string(), Type::list(Type::Str)),
        ]);
        assert_eq!(data.to_string(), "{p: (Int, Char), xs: [String]}");
        assert_eq!(
            Type::sum(SumId::Option, "Option", vec![Type::Int]).to_string(),
            "Option Int"
        );
        assert_eq!(
            Type::sum(
                SumId::Result,
                "Result",
                vec![Type::Int, Type::sum(SumId::IntErr, "IntErr", vec![])],
            )
            .to_string(),
            "Result Int IntErr"
        );
        assert_eq!(
            Type::sum(SumId::User(DefId(2)), "Shape", vec![]).to_string(),
            "Shape"
        );
        // 名字不参与相等
        assert_eq!(
            Type::sum(SumId::Option, "Option", vec![Type::Int]),
            Type::sum(SumId::Option, "别的名字", vec![Type::Int])
        );
        assert_eq!(Type::Abort.to_string(), "abort");
        // 不带替换表时推断变量只能是 `_`；显式变量显示源码名
        assert_eq!(Type::Var(TVar(3)).to_string(), "_");
        let a = RigidVar {
            id: 0,
            name: "a".into(),
        };
        assert_eq!(Type::Rigid(a).to_string(), "a");
    }

    #[test]
    fn contains_fn_reaches_through_containers() {
        let f = int_fn(Type::Int);
        assert!(f.contains_fn());
        assert!(Type::list(f.clone()).contains_fn());
        assert!(Type::Tuple(vec![Type::Int, f.clone()]).contains_fn());
        assert!(Type::Record(vec![("f".to_string(), f.clone())]).contains_fn());
        assert!(Type::sum(SumId::Option, "Option", vec![f]).contains_fn());
        assert!(!Type::list(Type::Tuple(vec![Type::Int, Type::Str])).contains_fn());
        assert!(!Type::Error.contains_fn());
        assert!(!Type::Abort.contains_fn());
        assert!(!Type::Var(TVar(0)).contains_fn());
    }

    #[test]
    fn unify_binds_vars_and_follows_links() {
        let mut inf = Infer::new();
        let a = inf.fresh(0, span(), VarOrigin::Ret("f".into()));
        let b = inf.fresh(0, span(), VarOrigin::Ret("g".into()));
        // ?a ~ [?b]；?b ~ Int → ?a 解析为 [Int]
        inf.unify(&Type::Var(a), &Type::list(Type::Var(b))).unwrap();
        inf.unify(&Type::Var(b), &Type::Int).unwrap();
        assert_eq!(inf.resolve(&Type::Var(a)), Type::list(Type::Int));
        assert_eq!(inf.resolve_var(b), Type::Int);
        assert!(matches!(inf.resolve_var(a), Type::List(_)));
        // 结构合一：不同类型失败，Error / Abort 与任何类型成功
        let c = inf.fresh(0, span(), VarOrigin::Ret("h".into()));
        assert!(inf.unify(&Type::Var(c), &Type::Error).is_ok());
        assert!(inf.unify(&Type::Str, &Type::Abort).is_ok());
        let err = inf
            .unify(&Type::list(Type::Int), &Type::list(Type::Str))
            .unwrap_err();
        assert!(matches!(
            err,
            UnifyError::Mismatch {
                left: Type::Int,
                right: Type::Str
            }
        ));
        // 函数类型：参数、返回都要合一，效应要相等
        assert!(inf.unify(&int_fn(Type::Int), &int_fn(Type::Int)).is_ok());
        assert!(inf
            .unify(
                &int_fn(Type::Int),
                &Type::fn_(vec![Type::Int], Type::Int, ArrowKind::ABORT.effect())
            )
            .is_err());
        let d = inf.fresh(0, span(), VarOrigin::Ret("k".into()));
        inf.unify(&int_fn(Type::Var(d)), &int_fn(Type::Bool))
            .unwrap();
        assert_eq!(inf.resolve_var(d), Type::Bool);
    }

    #[test]
    fn occurs_check_rejects_infinite_types() {
        let mut inf = Infer::new();
        let a = inf.fresh(0, span(), VarOrigin::LambdaParam("x".into()));
        let r = inf.fresh(0, span(), VarOrigin::Call("x".into()));
        // ?a ~ (?a) -> ?r 是无限类型
        let err = inf
            .unify(
                &Type::Var(a),
                &Type::fn_(vec![Type::Var(a)], Type::Var(r), Effect::PURE),
            )
            .unwrap_err();
        assert!(matches!(err, UnifyError::Occurs { var, .. } if var == a));
        assert!(matches!(inf.resolve_var(a), Type::Var(_)), "失败不写替换表");
        // 经过 list 的间接包含同样拒绝
        let b = inf.fresh(0, span(), VarOrigin::LambdaParam("y".into()));
        let err = inf
            .unify(&Type::Var(b), &Type::list(Type::Var(b)))
            .unwrap_err();
        assert!(matches!(err, UnifyError::Occurs { .. }));
        // 不包含自己时正常绑定，且内层变量层级被压低
        let outer = inf.fresh(0, span(), VarOrigin::Ret("o".into()));
        let inner = inf.fresh(3, span(), VarOrigin::Ref("id".into()));
        inf.unify(&Type::Var(outer), &Type::list(Type::Var(inner)))
            .unwrap();
        assert_eq!(inf.info(inner).level, 0);
    }

    #[test]
    fn union_merges_determined_flag() {
        let mut inf = Infer::new();
        let lit = inf.fresh(
            0,
            span(),
            VarOrigin::CtorParam {
                ctor: "Leaf".into(),
                owner: "Tree".into(),
                param: "a".into(),
            },
        );
        let param = inf.fresh(0, span(), VarOrigin::LambdaParam("x".into()));
        assert!(!inf.info(lit).determined && inf.info(param).determined);
        inf.unify(&Type::Var(lit), &Type::Var(param)).unwrap();
        assert_eq!(inf.resolve_var(lit), Type::Var(lit), "根是先传入的那个");
        assert!(inf.info(lit).determined, "并入 lambda 参数后算已受约束");
        assert_eq!(inf.resolve_var(param), Type::Var(lit));
    }

    #[test]
    fn rigid_variables_only_unify_with_themselves() {
        let mut inf = Infer::new();
        let a = inf.fresh_rigid("a", span(), "函数 `id` 的签名");
        let b = inf.fresh_rigid("b", span(), "函数 `g` 的签名");
        assert!(inf
            .unify(&Type::Rigid(a.clone()), &Type::Rigid(a.clone()))
            .is_ok());
        assert!(inf.unify(&Type::Rigid(a.clone()), &Type::Int).is_err());
        assert!(inf
            .unify(&Type::Rigid(a.clone()), &Type::Rigid(b.clone()))
            .is_err());
        // 推断变量可以绑到 rigid
        let v = inf.fresh(0, span(), VarOrigin::Ref("`id`".into()));
        inf.unify(&Type::Var(v), &Type::Rigid(a.clone())).unwrap();
        assert_eq!(inf.resolve_var(v), Type::Rigid(a.clone()));
        // 相等只看 id：同名不同变量不等
        assert_ne!(Type::Rigid(a), Type::Rigid(b.clone()));
    }

    #[test]
    fn generalize_and_instantiate_id() {
        let mut inf = Infer::new();
        inf.level = 1;
        // id := (x): x —— 参数变量在 lambda 体（层级 2）创建，let 右边也在更高层推断
        inf.level = 2;
        let x = inf.fresh(2, span(), VarOrigin::LambdaParam("x".into()));
        inf.level = 1;
        let id_ty = Type::fn_(vec![Type::Var(x)], Type::Var(x), Effect::PURE);
        let scheme = inf.generalize(&id_ty, 1);
        assert_eq!(scheme.vars, vec![x], "层级 2 > 1 的自由变量被量化");
        assert_eq!(scheme.ty, id_ty);
        // 实例化两次得到互不相干的变量
        let i1 = inf.instantiate(&scheme, span(), VarOrigin::Ref("`id`".into()));
        let i2 = inf.instantiate(&scheme, span(), VarOrigin::Ref("`id`".into()));
        let (Type::Fn { params: p1, .. }, Type::Fn { params: p2, .. }) = (&i1, &i2) else {
            panic!()
        };
        assert_ne!(p1[0], p2[0]);
        inf.unify(&i1, &int_fn(Type::Int)).unwrap();
        inf.unify(&i2, &Type::fn_(vec![Type::Str], Type::Str, Effect::PURE))
            .unwrap();
        assert_eq!(inf.resolve(&i1), int_fn(Type::Int));
        assert_eq!(
            inf.resolve(&i2),
            Type::fn_(vec![Type::Str], Type::Str, Effect::PURE)
        );
        assert_eq!(inf.resolve(&scheme.ty), id_ty, "scheme 本身不受实例化影响");
        // 单态方案原样返回
        let mono = inf.generalize(&Type::Int, 0);
        assert!(mono.vars.is_empty());
    }

    #[test]
    fn levels_keep_outer_variables_monomorphic() {
        let mut inf = Infer::new();
        // f := (x): (g := (y): x; (g(1), g("s"), x))
        inf.level = 2; // f 的 lambda 体
        let x = inf.fresh(2, span(), VarOrigin::LambdaParam("x".into()));
        inf.level = 3; // g 的右边
        let y = inf.fresh(3, span(), VarOrigin::LambdaParam("y".into()));
        let g_ty = Type::fn_(vec![Type::Var(y)], Type::Var(x), Effect::PURE);
        inf.level = 2;
        let g_scheme = inf.generalize(&g_ty, 2);
        assert_eq!(g_scheme.vars, vec![y], "只量化 y；x 属于外层环境，保持单态");
        let g1 = inf.instantiate(&g_scheme, span(), VarOrigin::Ref("`g`".into()));
        let r1 = inf.fresh(2, span(), VarOrigin::Call("`g`".into()));
        inf.unify(
            &g1,
            &Type::fn_(vec![Type::Int], Type::Var(r1), Effect::PURE),
        )
        .unwrap();
        let g2 = inf.instantiate(&g_scheme, span(), VarOrigin::Ref("`g`".into()));
        let r2 = inf.fresh(2, span(), VarOrigin::Call("`g`".into()));
        inf.unify(
            &g2,
            &Type::fn_(vec![Type::Str], Type::Var(r2), Effect::PURE),
        )
        .unwrap();
        // 两次调用都返回 x 的类型：r1、r2、x 是同一个变量
        assert_eq!(inf.resolve_var(r1), Type::Var(x));
        assert_eq!(inf.resolve_var(r2), Type::Var(x));
    }

    #[test]
    fn show_names_unbound_vars_in_order() {
        let mut inf = Infer::new();
        let a = inf.fresh(0, span(), VarOrigin::EmptyList);
        let b = inf.fresh(0, span(), VarOrigin::None);
        let r1 = inf.fresh_rigid("a", span(), "x");
        let r2 = inf.fresh_rigid("a", span(), "y");
        let t1 = Type::fn_(
            vec![Type::Var(a), Type::Var(b)],
            Type::list(Type::Var(a)),
            Effect::PURE,
        );
        let shown = inf.show_all(&[&t1, &Type::Rigid(r1), &Type::Rigid(r2)]);
        assert_eq!(shown[0], "(?a, ?b) -> [?a]");
        assert_eq!(shown[1], "a");
        assert_eq!(shown[2], "a'", "同名不同变量加撇号");
        assert_eq!(
            inf.show(&Type::list(Type::Var(b))),
            "[?a]",
            "单次显示从头命名"
        );
        assert_eq!(
            inf.show(&Type::sum(SumId::Option, "Option", vec![Type::Var(a)])),
            "Option ?a"
        );
        // 字母用完后带序号
        for _ in 0..26 {
            inf.fresh(0, span(), VarOrigin::EmptyList);
        }
        let mut inf2 = Infer::new();
        let mut tys = Vec::new();
        for i in 0..28 {
            tys.push(Type::Var(inf2.fresh(0, span(), VarOrigin::None)));
            let _ = i;
        }
        let refs: Vec<&Type> = tys.iter().collect();
        let shown = inf2.show_all(&refs);
        assert_eq!(shown[0], "?a");
        assert_eq!(shown[25], "?z");
        assert_eq!(shown[26], "?a1");
        assert_eq!(shown[27], "?b1");
    }

    #[test]
    fn derigidify_replaces_only_listed_rigids() {
        let mut inf = Infer::new();
        let a = inf.fresh_rigid("a", span(), "函数 `id` 的签名");
        let b = inf.fresh_rigid("b", span(), "函数 `g` 的签名");
        let ty = Type::fn_(
            vec![Type::Rigid(a.clone())],
            Type::Rigid(b.clone()),
            Effect::PURE,
        );
        let out = inf.derigidify(&ty, std::slice::from_ref(&a), 1);
        let Type::Fn { params, ret, .. } = &out else {
            panic!()
        };
        assert!(matches!(params[0], Type::Var(_)));
        assert_eq!(**ret, Type::Rigid(b), "没列出的 rigid 原样保留");
        let scheme = inf.generalize(&out, 0);
        assert_eq!(scheme.vars.len(), 1);
    }

    #[test]
    fn substitution_replaces_mapped_vars() {
        let mut inf = Infer::new();
        let a = inf.fresh(0, span(), VarOrigin::EmptyList);
        let b = inf.fresh(0, span(), VarOrigin::EmptyList);
        // 实例化：量化变量换成新变量
        let scheme = Scheme {
            vars: vec![a],
            ty: Type::Tuple(vec![Type::Var(a), Type::Int, Type::list(Type::Var(a))]),
            bounds: Vec::new(),
        };
        let out = inf.instantiate(&scheme, span(), VarOrigin::Ref("`id`".into()));
        let Type::Tuple(parts) = &out else { panic!() };
        assert!(matches!(parts[0], Type::Var(v) if v != a && v != b));
        assert_eq!(parts[1], Type::Int);
        assert!(matches!(&parts[2], Type::List(inner) if **inner == parts[0]));
        // 类型参数替换：rigid → 实参
        let p = inf.fresh_rigid("a", span(), "类型 `Tree` 的参数");
        let q = inf.fresh_rigid("b", span(), "类型 `Tree` 的参数");
        let template = Type::Tuple(vec![Type::Rigid(p.clone()), Type::Rigid(q.clone())]);
        assert_eq!(
            substitute_rigids(&template, &[p, q], &[Type::Int, Type::Str]),
            Type::Tuple(vec![Type::Int, Type::Str])
        );
        // 同一 SCC 内引用：显式变量实例化成推断变量
        let mut inf = Infer::new();
        let r = inf.fresh_rigid("a", span(), "函数 `f` 的签名");
        let ty = Type::fn_(
            vec![Type::Rigid(r.clone())],
            Type::Rigid(r.clone()),
            Effect::PURE,
        );
        let inst = inf.instantiate_rigids(
            &ty,
            std::slice::from_ref(&r),
            span(),
            VarOrigin::Ref("`f`".into()),
        );
        let (params, ret, _) = inst.as_fn().unwrap();
        assert_eq!(params[0], *ret, "同一个 rigid 换成同一个新变量");
        assert!(matches!(params[0], Type::Var(_)));
        assert_eq!(ty.as_fn().unwrap().0[0], Type::Rigid(r), "原签名不动");
    }
}
