//! 检查器内部类型与效应。MVP 只用类型相等；类型变量、上行、方差、量纲在后续里程碑加入，
//! 这里的形状按 PLAN 5.4 / 5.5 预留：函数类型带效应，七种箭头映射成同一套 `{world, abort, variable}`。
//!
//! M4 加入和类型（`Sum`：内建 `Option` / `Result` / `IntErr` 与用户 `type` 声明）、
//! 构造器编号与 `abort` 的“不返回”类型 `Abort`（任何期望类型都接受它）。

use std::fmt;
use std::rc::Rc;

use crate::ast::{ArrowKind, DefId};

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
    /// 效应已是子类型（types.eko 协变节），这是 M4 唯一放宽的检查位规则。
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

/// 和类型应用：`Option Int`、`Result Int IntErr`、`Shape`（用户类型没有类型参数）。
/// 名字只用于诊断显示；相等与哈希仍只看 `id`（同一声明必同名），所以比较时不参与。
#[derive(Clone, Debug)]
pub struct SumType {
    pub id: SumId,
    pub name: Rc<str>,
    pub args: Vec<Type>,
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
    /// list：元素类型具体（M3b）；空 list 字面量的类型由检查位确定。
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
    /// 和类型（M4）：构造器标签 + 载荷。
    Sum(SumType),
    /// `abort(…)` 的类型：不返回。它可以满足任何期望类型，也不会出现在任何声明里。
    Abort,
    /// 已报错，用来避免级联诊断。
    Error,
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
    pub fn sum(id: SumId, name: &str, args: Vec<Type>) -> Type {
        Type::Sum(SumType::new(id, name, args))
    }

    pub fn as_sum(&self) -> Option<&SumType> {
        match self {
            Type::Sum(s) => Some(s),
            _ => None,
        }
    }

    /// 类型里是否（递归地）含函数值。函数值不可比较（设计未定义函数相等），这样的类型
    /// 不能 `==` / `!=`，也不能插值显示——容器不能绕过这条规则（M3b）。
    #[cfg(test)]
    pub fn contains_fn(&self) -> bool {
        match self {
            Type::Fn { .. } => true,
            Type::List(elem) => elem.contains_fn(),
            Type::Tuple(elems) => elems.iter().any(Type::contains_fn),
            Type::Record(fields) => fields.iter().any(|(_, t)| t.contains_fn()),
            Type::Sum(sum) => sum.args.iter().any(Type::contains_fn),
            Type::Int
            | Type::Bool
            | Type::Str
            | Type::Char
            | Type::Unit
            | Type::Abort
            | Type::Error => false,
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Type::Int => f.write_str("Int"),
            Type::Bool => f.write_str("Bool"),
            Type::Str => f.write_str("String"),
            Type::Char => f.write_str("Char"),
            Type::Unit => f.write_str("()"),
            Type::Error => f.write_str("<错误>"),
            Type::Abort => f.write_str("abort"),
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

#[cfg(test)]
mod tests {
    use super::*;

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
            ArrowKind::VARIABLE_ABORT.effect(),
            Effect {
                world: false,
                abort: true,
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
        assert_eq!(
            ArrowKind::VARIABLE_WORLD_ABORT.effect(),
            Effect {
                world: true,
                abort: true,
                variable: Some(EffectVar(0))
            }
        );
        assert_eq!(ArrowKind::PURE.to_string(), "->");
        assert_eq!(ArrowKind::VARIABLE_WORLD.to_string(), "!?->");
        assert_eq!(ArrowKind::VARIABLE_WORLD_ABORT.to_string(), "!?~>");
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
        let f = Type::Fn {
            params: vec![Type::Int, Type::Str],
            ret: Box::new(Type::Bool),
            effect: Effect::PURE,
        };
        assert_eq!(f.to_string(), "(Int, String) -> Bool");
        let g = Type::Fn {
            params: vec![Type::Int],
            ret: Box::new(Type::Int),
            effect: ArrowKind::WORLD_ABORT.effect(),
        };
        assert_eq!(g.to_string(), "(Int) !~> Int");
        let data = Type::Record(vec![
            ("p".to_string(), Type::Tuple(vec![Type::Int, Type::Char])),
            ("xs".to_string(), Type::List(Box::new(Type::Str))),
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
                vec![Type::Int, Type::sum(SumId::IntErr, "IntErr", vec![])]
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
    }

    #[test]
    fn contains_fn_reaches_through_containers() {
        let f = Type::Fn {
            params: vec![Type::Int],
            ret: Box::new(Type::Int),
            effect: Effect::PURE,
        };
        assert!(f.contains_fn());
        assert!(Type::List(Box::new(f.clone())).contains_fn());
        assert!(Type::Tuple(vec![Type::Int, f.clone()]).contains_fn());
        assert!(Type::Record(vec![("f".to_string(), f.clone())]).contains_fn());
        assert!(Type::sum(SumId::Option, "Option", vec![f]).contains_fn());
        assert!(!Type::List(Box::new(Type::Tuple(vec![Type::Int, Type::Str]))).contains_fn());
        assert!(!Type::Error.contains_fn());
        assert!(!Type::Abort.contains_fn());
    }
}
