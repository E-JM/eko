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
    Unit,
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

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Type::Int => f.write_str("Int"),
            Type::Bool => f.write_str("Bool"),
            Type::Str => f.write_str("String"),
            Type::Unit => f.write_str("()"),
            Type::Error => f.write_str("<错误>"),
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
        let f = Type::Fn {
            params: vec![Type::Int, Type::Str],
            ret: Box::new(Type::Bool),
            effect: Effect::PURE,
        };
        assert_eq!(f.to_string(), "(Int, String) -> Bool");
    }
}
