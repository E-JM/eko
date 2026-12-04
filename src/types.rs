//! 检查器内部类型与效应。MVP 只用类型相等；类型变量、上行、方差、量纲在后续里程碑加入，
//! 这里的形状按 PLAN 5.4 / 5.5 预留：函数类型带效应，七种箭头映射成同一套 `{world, abort, variable}`。

use std::fmt;

use crate::ast::ArrowKind;

/// `?` 箭头绑定的效应变量。MVP 里永远不出现 `Some`；实例化在 M7d。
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
    /// 函数类型：参数、返回类型、效应。顶层函数签名、参数位与绑定注解里的纯函数类型、
    /// lambda 的期望类型都是它；效应非纯的表面箭头在 resolve_type 就被拒绝（M4 / M7）。
    Fn {
        params: Vec<Type>,
        ret: Box<Type>,
        effect: Effect,
    },
    /// 已报错，用来避免级联诊断。
    Error,
}

impl Type {
    /// 类型里是否（递归地）含函数值。函数值不可比较（设计未定义函数相等），这样的类型
    /// 不能 `==` / `!=`，也不能插值显示——容器不能绕过这条规则（M3b）。
    pub fn contains_fn(&self) -> bool {
        match self {
            Type::Fn { .. } => true,
            Type::List(elem) => elem.contains_fn(),
            Type::Tuple(elems) => elems.iter().any(Type::contains_fn),
            Type::Record(fields) => fields.iter().any(|(_, t)| t.contains_fn()),
            Type::Int | Type::Bool | Type::Str | Type::Char | Type::Unit | Type::Error => false,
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
            Type::List(elem) => write!(f, "[{elem}]"),
            Type::Tuple(elems) => {
                let elems: Vec<String> = elems.iter().map(ToString::to_string).collect();
                write!(f, "({})", elems.join(", "))
            }
            Type::Record(fields) => {
                let fields: Vec<String> = fields.iter().map(|(n, t)| format!("{n}: {t}")).collect();
                write!(f, "{{{}}}", fields.join(", "))
            }
            Type::Fn { params, ret, .. } => {
                let params: Vec<String> = params.iter().map(ToString::to_string).collect();
                write!(f, "({}) -> {ret}", params.join(", "))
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
        let data = Type::Record(vec![
            ("p".to_string(), Type::Tuple(vec![Type::Int, Type::Char])),
            ("xs".to_string(), Type::List(Box::new(Type::Str))),
        ]);
        assert_eq!(data.to_string(), "{p: (Int, Char), xs: [String]}");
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
        assert!(Type::Record(vec![("f".to_string(), f)]).contains_fn());
        assert!(!Type::List(Box::new(Type::Tuple(vec![Type::Int, Type::Str]))).contains_fn());
        assert!(!Type::Error.contains_fn());
    }
}
