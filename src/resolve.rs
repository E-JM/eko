//! 名称解析：在类型检查之前把 `Name` 原地改写成 `Var`，并给参数、局部绑定与模式绑定分配
//! 稳定的 `LocalId`。检查重复定义、未定义名字与前向引用规则：
//!
//! - 函数可以前向引用（递归、互相调用都合法，json.eko 有先例）；类型声明同理（类型是静态的，
//!   没有“初始化顺序”），先于任何函数体登记；
//! - 顶层**值**不能前向引用（含函数体里引用后面的值）：NOTES.md 未决，先不开放；
//! - 顶层值经函数形成的间接求值环也拒绝，并显示依赖路径；普通函数递归不受影响；
//! - 同一函数内不允许重复定义（参数、局部绑定，含嵌套块与模式里的绑定）——这是 MVP 编译器
//!   限制，设计里还没有局部遮蔽规则，见 spec/mvp.md。
//!
//! M4：和类型的名字进 `types`，构造器进 `ctors`（内建 `None` / `Some` / `Ok` / `Err` 与
//! `IntErr` 的三个变体排在最前，编号固定）；大写开头的名字在表达式位与模式位都是构造器。
//! 内建自由函数（`length` / `get` / `Int.div` / `abort` / `assert`……）只在没有任何局部或顶层
//! 同名声明时才被引用：局部 > 顶层 > 内建。
//!
//! M5：`名字 := 右边` 的顶层 / 局部绑定与省略返回类型的函数声明走完全相同的规则（它们只是
//! 注解类型为 `None`）。类型参数（`Tree<a>: type`）与类型位置的 `a` 不是值名，名称解析不看它们：
//! 参数留在 `TypeDecl.params`，类型里的引用留给检查器。

use std::collections::HashMap;

use crate::ast::*;
use crate::diagnostic::{codes, Diagnostic};
use crate::module::{ModuleGraph, ModuleId};
use crate::span::Span;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalKind {
    Param {
        decl: DefId,
        index: usize,
    },
    /// lambda 的参数：类型来自期望的函数类型，不进顶层签名。
    LambdaParam,
    Let,
    /// 函数 / lambda 的局部 `var`；被内层 lambda 引用时捕获的是共享 cell（M7c）。
    Var,
    /// `case` 分支模式里的绑定（`Some v`、`Rect {w, h}`）。
    Pattern,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalDecl {
    pub name: String,
    pub span: Span,
    pub kind: LocalKind,
}

/// 一个 lambda 直接读取 / 写入外层 `var` cell 的情况。嵌套 lambda 单独登记：把 cell
/// 继续传给内层闭包不等于外层闭包自己读写了它。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VarCapture {
    pub read: bool,
    pub write: bool,
}

/// 和类型的身份：prelude / stdlib 的内建类型，或用户的 `type` 声明。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TypeOwner {
    Option,
    Result,
    IntErr,
    FsErr,
    User(DefId),
}

/// 构造器登记：名字、所属类型、在类型里的序号，以及载荷形状。
#[derive(Clone, Debug, PartialEq)]
pub struct CtorDecl {
    pub name: String,
    pub span: Span,
    pub owner: TypeOwner,
    pub index: usize,
    /// newtype 的同名构造器：检查时返回牌子类型，代码生成只保留载荷（M6）。
    pub transparent: bool,
    /// 位置载荷的类型（用户类型）。内建构造器的载荷类型由检查器按类型参数确定，
    /// 这里是 `None`。
    pub payload: Option<Type>,
    /// 记录载荷的字段（按声明顺序）。
    pub fields: Option<Vec<TypeRecordField>>,
}

impl CtorDecl {
    /// 带一个位置参数（含内建的 `Some` / `Ok` / `Err` / `NotInt`）。
    pub fn takes_positional_arg(&self) -> bool {
        self.payload.is_some() || self.is_builtin_with_arg()
    }

    fn is_builtin_with_arg(&self) -> bool {
        matches!(self.name.as_str(), "Some" | "Ok" | "Err" | "NotInt")
    }

    pub fn takes_record(&self) -> bool {
        self.fields.is_some()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MethodOwner {
    Int,
    Bool,
    String,
    Char,
    Capability(CapabilityKind),
    Type(TypeOwner),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NameLookup<T> {
    Missing,
    Found(T),
    Ambiguous(Vec<(ModuleId, T)>),
}

impl<T> NameLookup<T> {
    pub fn found(self) -> Option<T> {
        match self {
            NameLookup::Found(value) => Some(value),
            NameLookup::Missing | NameLookup::Ambiguous(_) => None,
        }
    }
}

#[derive(Default, Debug)]
pub struct ModuleScope {
    pub name: String,
    pub imports: Vec<(String, ModuleId)>,
    pub top: HashMap<String, DefId>,
    pub types: HashMap<String, TypeOwner>,
    pub ctor_names: HashMap<String, CtorId>,
}

#[derive(Default, Debug)]
pub struct Resolution {
    /// 顶层值名字（函数与值绑定）→ 声明。重名时保留第一个。
    pub top: HashMap<String, DefId>,
    /// 类型名字 → 身份。内建 `Option` / `Result` / `IntErr` 先登记，用户类型随后。
    pub types: HashMap<String, TypeOwner>,
    /// 构造器名字 → 编号。
    pub ctor_names: HashMap<String, CtorId>,
    /// 全部构造器，按 `CtorId` 下标；前 `builtin_ctor::COUNT` 个是内建的。
    pub ctors: Vec<CtorDecl>,
    /// `(Type, name)` → 方法声明（M6 UFCS）；类型身份含模块，方法与自由函数命名空间分开。
    pub methods: HashMap<(MethodOwner, String), DefId>,
    /// `x.f` 的 Span → 当前作用域可见的局部 f（UFCS 第 3 级候选）。
    pub ufcs_locals: HashMap<Span, LocalId>,
    /// 全部局部变量，按 `LocalId` 下标。
    pub locals: Vec<LocalDecl>,
    /// 多模块编译时的每模块私有表；单模块路径保持为空，继续使用上面的全局表。
    pub modules: Vec<ModuleScope>,
    pub decl_modules: Vec<ModuleId>,
    pub root: ModuleId,
    pub diagnostics: Vec<Diagnostic>,
    /// 当前嵌套 lambda 深度；普通函数体为 0，lambda 自己的 var 与更内层 lambda 由此区分。
    lambda_depth: usize,
    /// 每个局部名字的声明 lambda 深度（与 `locals` 平行）。
    var_depths: Vec<usize>,
    /// lambda 的 Span → 它直接读 / 写外层 var cell 的效应来源。
    pub lambda_var_captures: HashMap<Span, VarCapture>,
    /// 正在解析的 lambda 捕获栈；嵌套 lambda 只写自己的记录，不污染外层。
    var_capture_stack: Vec<VarCapture>,
}

type Scopes = Vec<HashMap<String, LocalId>>;

struct Ctx<'a> {
    current: DefId,
    is_func: &'a [bool],
}

fn builtin_ctor_decl(name: &str, owner: TypeOwner, index: usize) -> CtorDecl {
    let field = |name: &str, ty: &str| TypeRecordField {
        name: Ident {
            name: name.to_string(),
            span: Span::default(),
        },
        ty: Type {
            kind: TypeKind::Name(Ident {
                name: ty.to_string(),
                span: Span::default(),
            }),
            span: Span::default(),
        },
    };
    let fields = match name {
        "NotFound" | "Permission" => Some(vec![field("path", "Str")]),
        "Io" => Some(vec![field("path", "Str"), field("msg", "Str")]),
        "BadUtf8" => Some(vec![field("path", "Str"), field("at", "Int")]),
        _ => None,
    };
    CtorDecl {
        name: name.to_string(),
        span: Span::default(),
        owner,
        index,
        transparent: false,
        payload: None,
        fields,
    }
}

/// 内建函数名 → `Builtin`（用户没有同名声明时才用）。
pub(crate) fn builtin_fn(name: &str) -> Option<Builtin> {
    Some(match name {
        "length" => Builtin::Length,
        "reverse" => Builtin::Reverse,
        "get" => Builtin::Get,
        "first" => Builtin::First,
        "last" => Builtin::Last,
        "sum" => Builtin::Sum,
        "contains" => Builtin::Contains,
        "min" => Builtin::Min,
        "max" => Builtin::Max,
        "abs" => Builtin::IntAbs,
        "not" => Builtin::BoolNot,
        "map" => Builtin::ListMap,
        "filter" => Builtin::ListFilter,
        "fold" => Builtin::ListFold,
        "or" => Builtin::OptionOr,
        "ok_or" => Builtin::OptionOkOr,
        "map_err" => Builtin::ResultMapErr,
        "abort" => Builtin::Abort,
        "assert" => Builtin::Assert,
        "println" => Builtin::OutPrintln,
        "readline" => Builtin::InReadline,
        "open" => Builtin::FsOpen,
        "with_open" => Builtin::FsWithOpen,
        "read" => Builtin::FileRead,
        "write" => Builtin::FileWrite,
        "with" => Builtin::FileWith,
        _ => return None,
    })
}

impl Resolution {
    pub fn decl_module(&self, def: DefId) -> ModuleId {
        self.decl_modules.get(def.0).copied().unwrap_or(ModuleId(0))
    }

    pub fn module_name(&self, id: ModuleId) -> &str {
        self.modules
            .get(id.0)
            .map_or("", |module| module.name.as_str())
    }

    pub fn own_top(&self, module: ModuleId, name: &str) -> Option<DefId> {
        if self.modules.is_empty() {
            self.top.get(name).copied()
        } else {
            self.modules.get(module.0)?.top.get(name).copied()
        }
    }

    fn visible_module(&self, current: DefId, name: &str) -> Option<ModuleId> {
        if self.modules.is_empty() {
            return None;
        }
        let module = self.decl_module(current);
        let scope = self.modules.get(module.0)?;
        if scope.name == name {
            return Some(module);
        }
        scope
            .imports
            .iter()
            .find(|(import, _)| import == name)
            .map(|(_, target)| *target)
    }

    fn exported(name: &str) -> bool {
        name != "main" && !name.starts_with("test_")
    }

    pub fn top_for(&self, current: DefId, name: &str) -> NameLookup<DefId> {
        if self.modules.is_empty() {
            return self
                .top
                .get(name)
                .copied()
                .map_or(NameLookup::Missing, NameLookup::Found);
        }
        let module = self.decl_module(current);
        if let Some(found) = self.own_top(module, name) {
            return NameLookup::Found(found);
        }
        let mut candidates = Vec::new();
        if Self::exported(name) {
            for (_, target) in &self.modules[module.0].imports {
                if let Some(found) = self.modules[target.0].top.get(name).copied() {
                    candidates.push((*target, found));
                }
            }
        }
        match candidates.len() {
            0 => NameLookup::Missing,
            1 => NameLookup::Found(candidates[0].1),
            _ => NameLookup::Ambiguous(candidates),
        }
    }

    pub fn qualified_top(&self, current: DefId, module: &str, name: &str) -> Option<DefId> {
        let current_module = self.decl_module(current);
        let target = self.visible_module(current, module)?;
        if target != current_module && !Self::exported(name) {
            return None;
        }
        self.modules[target.0].top.get(name).copied()
    }

    pub fn type_for(&self, current: DefId, name: &str) -> NameLookup<TypeOwner> {
        if self.modules.is_empty() {
            return self
                .types
                .get(name)
                .copied()
                .map_or(NameLookup::Missing, NameLookup::Found);
        }
        let module = self.decl_module(current);
        if let Some(found) = self.modules[module.0].types.get(name).copied() {
            return NameLookup::Found(found);
        }
        let mut candidates = Vec::new();
        for (_, target) in &self.modules[module.0].imports {
            if let Some(found) = self.modules[target.0].types.get(name).copied() {
                candidates.push((*target, found));
            }
        }
        match candidates.len() {
            0 => self
                .types
                .get(name)
                .copied()
                .map_or(NameLookup::Missing, NameLookup::Found),
            1 => NameLookup::Found(candidates[0].1),
            _ => NameLookup::Ambiguous(candidates),
        }
    }

    pub fn qualified_type(&self, current: DefId, module: &str, name: &str) -> Option<TypeOwner> {
        let target = self.visible_module(current, module)?;
        self.modules[target.0].types.get(name).copied()
    }

    pub fn ctor_for(&self, current: DefId, name: &str) -> NameLookup<CtorId> {
        if self.modules.is_empty() {
            return self
                .ctor_names
                .get(name)
                .copied()
                .map_or(NameLookup::Missing, NameLookup::Found);
        }
        let module = self.decl_module(current);
        if let Some(found) = self.modules[module.0].ctor_names.get(name).copied() {
            return NameLookup::Found(found);
        }
        let mut candidates = Vec::new();
        for (_, target) in &self.modules[module.0].imports {
            if let Some(found) = self.modules[target.0].ctor_names.get(name).copied() {
                candidates.push((*target, found));
            }
        }
        match candidates.len() {
            0 => self
                .ctor_names
                .get(name)
                .copied()
                .map_or(NameLookup::Missing, NameLookup::Found),
            1 => NameLookup::Found(candidates[0].1),
            _ => NameLookup::Ambiguous(candidates),
        }
    }

    pub fn qualified_ctor(&self, current: DefId, module: &str, name: &str) -> Option<CtorId> {
        let target = self.visible_module(current, module)?;
        self.modules[target.0].ctor_names.get(name).copied()
    }

    /// 裸变体平铺只看本模块与 prelude；import 不能把既有的空构造器静默改成上行边。
    pub fn flattened_type_for(&self, parent: DefId, name: &str) -> Option<TypeOwner> {
        let owner = if self.modules.is_empty() {
            self.types.get(name).copied()
        } else {
            let module = self.decl_module(parent);
            self.modules[module.0]
                .types
                .get(name)
                .copied()
                .or_else(|| self.types.get(name).copied())
        }?;
        (owner != TypeOwner::User(parent)).then_some(owner)
    }

    pub fn method_owner_for(&self, current: DefId, name: &str) -> NameLookup<MethodOwner> {
        match name {
            "Int" => NameLookup::Found(MethodOwner::Int),
            "Bool" => NameLookup::Found(MethodOwner::Bool),
            "String" | "Str" => NameLookup::Found(MethodOwner::String),
            "Char" => NameLookup::Found(MethodOwner::Char),
            _ if CapabilityKind::from_name(name).is_some() => NameLookup::Found(
                MethodOwner::Capability(CapabilityKind::from_name(name).unwrap()),
            ),
            _ => match self.type_for(current, name) {
                NameLookup::Missing => NameLookup::Missing,
                NameLookup::Found(owner) => NameLookup::Found(MethodOwner::Type(owner)),
                NameLookup::Ambiguous(candidates) => NameLookup::Ambiguous(
                    candidates
                        .into_iter()
                        .map(|(module, owner)| (module, MethodOwner::Type(owner)))
                        .collect(),
                ),
            },
        }
    }

    pub fn ambiguous_diagnostic(
        &self,
        span: Span,
        name: &str,
        candidates: &[(ModuleId, String)],
    ) -> Diagnostic {
        let sources = candidates
            .iter()
            .map(|(_, declaration)| declaration.as_str())
            .collect::<Vec<_>>()
            .join(" 与 ");
        let help = candidates
            .first()
            .map(|(module, _)| format!("写 `{}.{}` 明确选择来源", self.module_name(*module), name))
            .unwrap_or_default();
        Diagnostic::error(
            codes::AMBIGUOUS_NAME,
            span,
            format!("裸名 `{name}` 有歧义：来自 {sources}"),
        )
        .with_help(help)
    }

    fn ambiguity_modules<T>(&mut self, span: Span, name: &str, candidates: &[(ModuleId, T)]) {
        let candidates = candidates
            .iter()
            .map(|(module, _)| (*module, self.module_name(*module).to_string()))
            .collect::<Vec<_>>();
        self.diagnostics
            .push(self.ambiguous_diagnostic(span, name, &candidates));
    }
}

#[cfg(test)]
pub fn resolve(program: &mut Program) -> Resolution {
    resolve_inner(program, None)
}

pub fn resolve_modules(program: &mut Program, graph: &ModuleGraph) -> Resolution {
    resolve_inner(program, Some(graph))
}

fn resolve_inner(program: &mut Program, graph: Option<&ModuleGraph>) -> Resolution {
    let mut res = Resolution::default();
    // prelude / stdlib：Option、Result、IntErr 与它们的构造器，编号固定。
    res.types.insert("Option".into(), TypeOwner::Option);
    res.types.insert("Result".into(), TypeOwner::Result);
    res.types.insert("IntErr".into(), TypeOwner::IntErr);
    res.types.insert("FsErr".into(), TypeOwner::FsErr);
    for (name, owner, index) in [
        ("None", TypeOwner::Option, 0),
        ("Some", TypeOwner::Option, 1),
        ("Ok", TypeOwner::Result, 0),
        ("Err", TypeOwner::Result, 1),
        ("DivByZero", TypeOwner::IntErr, 0),
        ("RemByZero", TypeOwner::IntErr, 1),
        ("NotInt", TypeOwner::IntErr, 2),
        ("NotFound", TypeOwner::FsErr, 0),
        ("Permission", TypeOwner::FsErr, 1),
        ("Io", TypeOwner::FsErr, 2),
        ("BadUtf8", TypeOwner::FsErr, 3),
    ] {
        let id = CtorId(res.ctors.len() as u32);
        res.ctors.push(builtin_ctor_decl(name, owner, index));
        res.ctor_names.insert(name.to_string(), id);
    }
    debug_assert_eq!(res.ctors.len() as u32, builtin_ctor::COUNT);

    if let Some(graph) = graph {
        res.root = graph.root;
        res.modules = graph
            .modules
            .iter()
            .map(|module| ModuleScope {
                name: module.name.clone(),
                imports: module
                    .imports
                    .iter()
                    .filter_map(|import| {
                        import
                            .target
                            .map(|target| (import.name.name.clone(), target))
                    })
                    .collect(),
                ..ModuleScope::default()
            })
            .collect();
        res.decl_modules = vec![ModuleId(0); program.decls.len()];
        for module in &graph.modules {
            for def in module.decl_range.clone() {
                res.decl_modules[def] = module.id;
            }
        }
    }

    let is_func: Vec<bool> = program
        .decls
        .iter()
        .map(|d| matches!(d.kind, DeclKind::Func(_)))
        .collect();
    let names: Vec<(String, Span)> = program
        .decls
        .iter()
        .map(|d| (d.name.name.clone(), d.name.span))
        .collect();

    // 每个模块独立查重；不同模块可以声明同名函数、类型与构造器。
    let mut declared_names: HashMap<(ModuleId, String), DefId> = HashMap::new();
    for (i, (name, span)) in names.iter().enumerate() {
        if matches!(&program.decls[i].kind, DeclKind::Func(f) if f.owner.is_some()) {
            continue;
        }
        let def = DefId(i);
        let module = res.decl_module(def);
        let key = (module, name.clone());
        if let Some(first) = declared_names.get(&key) {
            let diag = Diagnostic::error(codes::DUPLICATE_DEF, *span, format!("重复定义 `{name}`"))
                .with_label(names[first.0].1, "第一次在这里定义");
            res.diagnostics.push(diag);
            continue;
        }
        declared_names.insert(key, def);
        match &program.decls[i].kind {
            DeclKind::Type(_) | DeclKind::Alias(_) | DeclKind::Opaque(_) => {}
            DeclKind::Func(f) if f.owner.is_some() => {}
            _ if res.modules.is_empty() => {
                res.top.insert(name.clone(), def);
            }
            _ => {
                res.modules[module.0].top.insert(name.clone(), def);
            }
        }
    }

    // 先登记全部类型名，再登记构造器：裸变体平铺可以引用后声明的类型。
    for (i, decl) in program.decls.iter().enumerate() {
        if !matches!(decl.kind, DeclKind::Type(_)) {
            continue;
        }
        let builtin = matches!(
            decl.name.name.as_str(),
            "Int"
                | "Bool"
                | "String"
                | "Str"
                | "Char"
                | "Option"
                | "Result"
                | "IntErr"
                | "FsErr"
                | "Out"
                | "In"
                | "Fs"
                | "File"
        );
        let def = DefId(i);
        let module = res.decl_module(def);
        let duplicate = if res.modules.is_empty() {
            res.types.contains_key(&decl.name.name)
        } else {
            res.modules[module.0].types.contains_key(&decl.name.name)
        };
        if builtin || duplicate {
            let mut diag = Diagnostic::error(
                codes::DUPLICATE_DEF,
                decl.name.span,
                format!(
                    "`{}` 是内建类型或本模块已有类型，不能重复声明",
                    decl.name.name
                ),
            );
            if matches!(decl.name.name.as_str(), "IntErr" | "FsErr") {
                diag = diag.with_help("stdlib 错误类型是 prelude（errors.eko 替它声明一遍只是文档），直接使用它的构造器");
            }
            res.diagnostics.push(diag);
            continue;
        }
        if res.modules.is_empty() {
            res.types
                .insert(decl.name.name.clone(), TypeOwner::User(def));
        } else {
            res.modules[module.0]
                .types
                .insert(decl.name.name.clone(), TypeOwner::User(def));
        }
    }

    // 构造器随后登记。类型名与值 / 构造器名共用顶层命名空间；构造器与类型可以同名
    // （`Foo: type = | Foo`：类型位与表达式位不混），构造器与值不能。
    for (i, decl) in program.decls.iter().enumerate() {
        let DeclKind::Type(ty) = &decl.kind else {
            continue;
        };
        let def = DefId(i);
        let mut declared_ctors = Vec::with_capacity(ty.variants.len() + 1);
        if let Some(representation) = &ty.representation {
            // newtype 的类型名在类型位、同名构造器在表达式位；运行时没有额外标签。
            declared_ctors.push(CtorDecl {
                name: decl.name.name.clone(),
                span: decl.name.span,
                owner: TypeOwner::User(def),
                index: 0,
                transparent: true,
                payload: Some(representation.clone()),
                fields: None,
            });
        }
        for (index, variant) in ty.variants.iter().enumerate() {
            if variant.name.name.is_empty() {
                continue;
            }
            let flatten = variant.payload.is_none()
                && res.flattened_type_for(def, &variant.name.name).is_some();
            if flatten {
                // `| IntErr` 是上行边，不是无载荷构造器；不给它分配 CtorId。
                continue;
            }
            declared_ctors.push(CtorDecl {
                name: variant.name.name.clone(),
                span: variant.name.span,
                owner: TypeOwner::User(def),
                index,
                transparent: false,
                payload: match &variant.payload {
                    Some(VariantPayload::Positional(t)) => Some(t.clone()),
                    _ => None,
                },
                fields: match &variant.payload {
                    Some(VariantPayload::Record(fields)) => Some(fields.clone()),
                    _ => None,
                },
            });
        }
        for decl_ctor in declared_ctors {
            let id = CtorId(res.ctors.len() as u32);
            let ctor_name = decl_ctor.name.clone();
            let ctor_span = decl_ctor.span;
            // 构造器在本模块内唯一；跨模块撞名通过裸名使用点歧义或 module.Ctor 解决。
            // 与自己的类型同名合法（和类型 `Foo: type = | Foo` 与 newtype 都一样）。
            let module = res.decl_module(def);
            let (ctor_clash, type_clash, top_clash) = if res.modules.is_empty() {
                (
                    res.ctor_names.contains_key(&ctor_name),
                    res.types
                        .get(&ctor_name)
                        .filter(|owner| **owner != TypeOwner::User(def))
                        .copied(),
                    res.top.get(&ctor_name).copied(),
                )
            } else {
                let scope = &res.modules[module.0];
                (
                    scope.ctor_names.contains_key(&ctor_name),
                    scope
                        .types
                        .get(&ctor_name)
                        .filter(|owner| **owner != TypeOwner::User(def))
                        .copied(),
                    scope.top.get(&ctor_name).copied(),
                )
            };
            let clash = if ctor_clash || builtin_ctor_name(&ctor_name) {
                Some(("构造器", "另一个构造器"))
            } else if type_clash.is_some() {
                Some(("构造器", "类型名"))
            } else if top_clash.is_some() {
                Some(("构造器", "顶层绑定 / 函数"))
            } else {
                None
            };
            if let Some((what, other)) = clash {
                let first = if res.modules.is_empty() {
                    res.ctor_names.get(&ctor_name)
                } else {
                    res.modules[module.0].ctor_names.get(&ctor_name)
                }
                .map(|id| res.ctors[id.0 as usize].span);
                let mut diag = Diagnostic::error(
                    codes::DUPLICATE_DEF,
                    ctor_span,
                    format!("{what} `{ctor_name}` 与{other}重名"),
                );
                if let Some(owner) = type_clash {
                    let builtin = !matches!(owner, TypeOwner::User(_));
                    diag = diag.with_help(format!(
                        "`{ctor_name}` 是{}类型，不是构造器{}",
                        if builtin { "内建" } else { "" },
                        if builtin {
                            "（和类型的裸变体平铺 `| IntErr` 在 M6）"
                        } else {
                            ""
                        }
                    ));
                } else if first == Some(Span::default()) || builtin_ctor_name(&ctor_name) {
                    diag = diag.with_help(format!("`{ctor_name}` 是内建构造器"));
                } else if let Some(span) = first {
                    diag = diag.with_label(span, "第一次在这里定义");
                } else if let Some(d) = top_clash {
                    diag = diag.with_label(names[d.0].1, "这里也有同名声明");
                }
                res.diagnostics.push(diag);
                continue;
            }
            res.ctors.push(decl_ctor);
            if res.modules.is_empty() {
                res.ctor_names.insert(ctor_name, id);
            } else {
                res.modules[module.0].ctor_names.insert(ctor_name, id);
            }
        }
    }

    // 方法表：owner 必须是已声明类型或内建基础类型；同 owner 同名字冲突。
    for (i, decl) in program.decls.iter().enumerate() {
        let DeclKind::Func(f) = &decl.kind else {
            continue;
        };
        let Some(owner) = &f.owner else {
            continue;
        };
        let def = DefId(i);
        let method_owner = match res.method_owner_for(def, &owner.name) {
            NameLookup::Found(owner) => owner,
            NameLookup::Ambiguous(candidates) => {
                res.ambiguity_modules(owner.span, &owner.name, &candidates);
                continue;
            }
            NameLookup::Missing => {
                res.diagnostics.push(Diagnostic::error(
                    codes::UNKNOWN_TYPE,
                    owner.span,
                    format!("方法 owner `{}` 不是已知类型", owner.name),
                ));
                continue;
            }
        };
        if let MethodOwner::Type(TypeOwner::User(type_def)) = method_owner {
            if res.decl_module(type_def) != res.decl_module(def) {
                res.diagnostics.push(
                    Diagnostic::error(
                        codes::DUPLICATE_DEF,
                        owner.span,
                        format!(
                            "类型 `{}` 与方法 `{}.{}` 必须属于同一模块",
                            owner.name, owner.name, decl.name.name
                        ),
                    )
                    .with_label(names[type_def.0].1, "类型在其他模块声明")
                    .with_help("跨模块扩展使用同模块的自由函数，UFCS 第 3 级会找到它"),
                );
                continue;
            }
        }
        let key = (method_owner, decl.name.name.clone());
        if let Some(first) = res.methods.get(&key) {
            res.diagnostics.push(
                Diagnostic::error(
                    codes::DUPLICATE_DEF,
                    decl.name.span,
                    format!("方法 `{}.{}` 重复定义", owner.name, decl.name.name),
                )
                .with_label(names[first.0].1, "第一次在这里定义"),
            );
        } else {
            res.methods.insert(key, DefId(i));
        }
    }

    for (i, decl) in program.decls.iter_mut().enumerate() {
        let ctx = Ctx {
            current: DefId(i),
            is_func: &is_func,
        };
        let mut scopes: Scopes = Vec::new();
        match &mut decl.kind {
            DeclKind::Func(f) => {
                scopes.push(HashMap::new());
                for (index, p) in f.params.iter_mut().enumerate() {
                    let local = res.declare_local(
                        &p.name,
                        LocalKind::Param {
                            decl: DefId(i),
                            index,
                        },
                    );
                    p.local = Some(local);
                    res.bind(&mut scopes, &p.name, local);
                }
                res.resolve_block(&mut f.body, &mut scopes, &ctx);
            }
            DeclKind::Binding(b) => res.resolve_block(&mut b.init, &mut scopes, &ctx),
            DeclKind::Type(_) | DeclKind::Alias(_) | DeclKind::Opaque(_) | DeclKind::Error => {}
        }
    }
    // 直接前向引用已经报错时先不追加依赖环，避免同一个根因级联出多条诊断。
    if res.diagnostics.is_empty() {
        res.reject_value_cycles(program);
    }
    res
}

fn builtin_ctor_name(name: &str) -> bool {
    matches!(
        name,
        "None"
            | "Some"
            | "Ok"
            | "Err"
            | "DivByZero"
            | "RemByZero"
            | "NotInt"
            | "NotFound"
            | "Permission"
            | "Io"
            | "BadUtf8"
    )
}

fn lookup_local(scopes: &Scopes, name: &str) -> Option<LocalId> {
    scopes
        .iter()
        .rev()
        .find_map(|scope| scope.get(name))
        .copied()
}

fn block_top_refs(block: &Block, out: &mut Vec<DefId>) {
    for item in &block.items {
        match item {
            BlockItem::Let(l) => expr_top_refs(&l.init, out),
            BlockItem::Assign(a) => expr_top_refs(&a.value, out),
            BlockItem::EarlyReturn(e) => expr_top_refs(&e.init, out),
            BlockItem::Expr(e) => expr_top_refs(e, out),
        }
    }
}

fn expr_top_refs(expr: &Expr, out: &mut Vec<DefId>) {
    match &expr.kind {
        ExprKind::Var(Var::Top(def)) => out.push(*def),
        ExprKind::Lit(Lit::Str(parts)) => {
            for part in parts {
                if let StrPart::Interp(inner) = part {
                    expr_top_refs(inner, out);
                }
            }
        }
        ExprKind::Unary { operand, .. } => expr_top_refs(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            expr_top_refs(lhs, out);
            expr_top_refs(rhs, out);
        }
        ExprKind::Call { callee, args } => {
            expr_top_refs(callee, out);
            for arg in args {
                expr_top_refs(arg, out);
            }
        }
        ExprKind::Lambda { body, .. } => block_top_refs(body, out),
        ExprKind::If { cond, then, else_ } => {
            expr_top_refs(cond, out);
            block_top_refs(then, out);
            if let Some(block) = else_ {
                block_top_refs(block, out);
            }
        }
        ExprKind::Block(block) => block_top_refs(block, out),
        ExprKind::Member { obj, .. } => expr_top_refs(obj, out),
        ExprKind::Index { obj, index } => {
            expr_top_refs(obj, out);
            expr_top_refs(index, out);
        }
        ExprKind::Slice {
            obj, start, end, ..
        } => {
            expr_top_refs(obj, out);
            for bound in start.iter().chain(end.iter()) {
                expr_top_refs(bound, out);
            }
        }
        ExprKind::Case(case) => {
            if let Some(scrutinee) = &case.scrutinee {
                expr_top_refs(scrutinee, out);
            }
            for branch in &case.branches {
                if let Some(guard) = &branch.guard {
                    expr_top_refs(guard, out);
                }
                block_top_refs(&branch.body, out);
            }
        }
        ExprKind::Tuple(elems) | ExprKind::List(elems) => {
            for e in elems {
                expr_top_refs(e, out);
            }
        }
        ExprKind::Record(fields) => {
            for f in fields {
                expr_top_refs(&f.value, out);
            }
        }
        ExprKind::With { obj, fields } => {
            expr_top_refs(obj, out);
            for field in fields {
                expr_top_refs(&field.value, out);
            }
        }
        ExprKind::Lit(_)
        | ExprKind::Name(_)
        | ExprKind::Var(Var::Local(_))
        | ExprKind::Var(Var::Ctor(_))
        | ExprKind::Var(Var::Builtin(_))
        | ExprKind::Error => {}
    }
}

/// 迭代 DFS 寻找 `start → … → start`。只从值绑定调用；函数自己的递归不会进入这里。
fn value_cycle(start: DefId, graph: &[Vec<DefId>]) -> Option<Vec<DefId>> {
    let mut seen = vec![false; graph.len()];
    let mut parents = vec![None; graph.len()];
    let mut stack = Vec::new();
    seen[start.0] = true;
    for &dep in graph[start.0].iter().rev() {
        if dep == start {
            return Some(vec![start, start]);
        }
        if !seen[dep.0] {
            seen[dep.0] = true;
            parents[dep.0] = Some(start);
            stack.push(dep);
        }
    }

    while let Some(node) = stack.pop() {
        for &dep in graph[node.0].iter().rev() {
            if dep == start {
                let mut path = vec![node];
                let mut current = node;
                while current != start {
                    current = parents[current.0]?;
                    path.push(current);
                }
                path.reverse();
                path.push(start);
                return Some(path);
            }
            if !seen[dep.0] {
                seen[dep.0] = true;
                parents[dep.0] = Some(node);
                stack.push(dep);
            }
        }
    }
    None
}

impl Resolution {
    /// 顶层值可以经函数间接依赖自己：`a = f()`、`f() = a`。纯函数自身的递归合法，
    /// 但含值绑定的求值环没有有限的初始值，必须在进入代码生成前拒绝。
    fn reject_value_cycles(&mut self, program: &Program) {
        let dependencies: Vec<Vec<DefId>> = program
            .decls
            .iter()
            .map(|decl| {
                let mut deps = Vec::new();
                match &decl.kind {
                    DeclKind::Func(f) => block_top_refs(&f.body, &mut deps),
                    DeclKind::Binding(b) => block_top_refs(&b.init, &mut deps),
                    DeclKind::Type(_)
                    | DeclKind::Alias(_)
                    | DeclKind::Opaque(_)
                    | DeclKind::Error => {}
                }
                deps
            })
            .collect();

        for (index, decl) in program.decls.iter().enumerate() {
            if !matches!(decl.kind, DeclKind::Binding(_)) {
                continue;
            }
            let start = DefId(index);
            if let Some(cycle) = value_cycle(start, &dependencies) {
                let path = cycle
                    .iter()
                    .map(|def| program.decls[def.0].name.name.as_str())
                    .collect::<Vec<_>>()
                    .join(" → ");
                self.diagnostics.push(Diagnostic::error(
                    codes::FORWARD_REF,
                    decl.name.span,
                    format!(
                        "顶层值 `{}` 的求值依赖自身：{path}（顶层值不能有循环依赖）",
                        decl.name.name
                    ),
                ));
            }
        }
    }

    fn declare_local(&mut self, name: &Ident, kind: LocalKind) -> LocalId {
        let id = LocalId(self.locals.len());
        self.var_depths.push(self.lambda_depth);
        self.locals.push(LocalDecl {
            name: name.name.clone(),
            span: name.span,
            kind,
        });
        id
    }

    /// 把局部名放进最内层作用域；同一函数里已有同名则报重复定义。
    /// 没有作用域是编译器 bug：报内部错误，绝不静默丢弃（否则名字会“未定义”）。
    fn bind(&mut self, scopes: &mut Scopes, name: &Ident, id: LocalId) {
        if let Some(prev) = lookup_local(scopes, &name.name) {
            let prev_span = self.locals[prev.0].span;
            let diag = Diagnostic::error(
                codes::DUPLICATE_DEF,
                name.span,
                format!("`{}` 在同一函数中重复定义", name.name),
            )
            .with_label(prev_span, "已在这里定义");
            self.diagnostics.push(diag);
        }
        match scopes.last_mut() {
            Some(scope) => {
                scope.insert(name.name.clone(), id);
            }
            None => self.diagnostics.push(Diagnostic::internal(
                codes::INTERNAL,
                Some(name.span),
                format!("绑定 `{}` 时没有作用域", name.name),
            )),
        }
    }

    /// 块总是有自己的作用域：顶层值绑定的缩进块（`x: Int =` 换行缩进）也一样。
    fn resolve_block(&mut self, block: &mut Block, scopes: &mut Scopes, ctx: &Ctx) {
        if scopes.is_empty() {
            scopes.push(HashMap::new());
        }
        for item in &mut block.items {
            match item {
                BlockItem::Let(l) => {
                    self.resolve_expr(&mut l.init, scopes, ctx);
                    if l.mutable && !ctx.is_func[ctx.current.0] && self.lambda_depth == 0 {
                        self.diagnostics.push(Diagnostic::error(
                            codes::UNSUPPORTED,
                            l.span,
                            "顶层值块里的 `var`：可变状态只能活在函数或 lambda 里",
                        ));
                    }
                    let kind = if l.mutable {
                        LocalKind::Var
                    } else {
                        LocalKind::Let
                    };
                    let local = self.declare_local(&l.name, kind);
                    l.local = Some(local);
                    self.bind(scopes, &l.name, local);
                }
                BlockItem::Assign(a) => {
                    self.resolve_expr(&mut a.value, scopes, ctx);
                    match lookup_local(scopes, &a.name.name) {
                        Some(local) => {
                            if matches!(&self.locals[local.0].kind, LocalKind::Var)
                                && self.var_depths[local.0] < self.lambda_depth
                            {
                                if let Some(capture) = self.var_capture_stack.last_mut() {
                                    capture.write = true;
                                    capture.read |= a.op == AssignOp::Add;
                                }
                            }
                            a.local = Some(local);
                        }
                        None => {
                            self.diagnostics.push(Diagnostic::error(
                                codes::UNDEFINED_NAME,
                                a.name.span,
                                format!(
                                    "赋值目标 `{}` 不是已声明的局部绑定；顶层值不能重新赋值",
                                    a.name.name
                                ),
                            ));
                        }
                    }
                }
                BlockItem::EarlyReturn(e) => {
                    self.resolve_expr(&mut e.init, scopes, ctx);
                    if let Some(name) = &e.name {
                        let local = self.declare_local(name, LocalKind::Let);
                        e.local = Some(local);
                        self.bind(scopes, name, local);
                    }
                }
                BlockItem::Expr(e) => self.resolve_expr(e, scopes, ctx),
            }
        }
    }

    fn resolve_expr(&mut self, expr: &mut Expr, scopes: &mut Scopes, ctx: &Ctx) {
        let expr_span = expr.span;
        match &mut expr.kind {
            ExprKind::Name(ident) => {
                if let Some(local) = lookup_local(scopes, &ident.name) {
                    if matches!(&self.locals[local.0].kind, LocalKind::Var)
                        && self.var_depths[local.0] < self.lambda_depth
                    {
                        if let Some(capture) = self.var_capture_stack.last_mut() {
                            capture.read = true;
                        }
                    }
                    expr.kind = ExprKind::Var(Var::Local(local));
                    return;
                }
                match self.top_for(ctx.current, &ident.name) {
                    NameLookup::Found(def) => {
                        if !ctx.is_func[def.0]
                            && self.decl_module(def) == self.decl_module(ctx.current)
                            && def.0 >= ctx.current.0
                        {
                            self.diagnostics.push(Diagnostic::error(
                                codes::FORWARD_REF,
                                ident.span,
                                format!("顶层值 `{}` 不能前向引用（NOTES.md 未决项）", ident.name),
                            ));
                        }
                        expr.kind = ExprKind::Var(Var::Top(def));
                        return;
                    }
                    NameLookup::Ambiguous(candidates) => {
                        self.ambiguity_modules(ident.span, &ident.name, &candidates);
                        expr.kind = ExprKind::Error;
                        return;
                    }
                    NameLookup::Missing => {}
                }
                if ident.is_upper() {
                    // 大写开头的名字是构造器；内建与用户构造器都按当前模块候选集查找。
                    match self.ctor_for(ctx.current, &ident.name) {
                        NameLookup::Found(ctor) => expr.kind = ExprKind::Var(Var::Ctor(ctor)),
                        NameLookup::Ambiguous(candidates) => {
                            self.ambiguity_modules(ident.span, &ident.name, &candidates);
                            expr.kind = ExprKind::Error;
                        }
                        NameLookup::Missing => {
                            let mut diag = Diagnostic::error(
                                codes::UNDEFINED_NAME,
                                ident.span,
                                format!("未定义的构造器 `{}`", ident.name),
                            );
                            if ident.name == "Int"
                                || matches!(
                                    self.type_for(ctx.current, &ident.name),
                                    NameLookup::Found(_)
                                )
                            {
                                diag = diag.with_help(format!(
                                    "`{}` 是类型名，不是值；类型不能出现在表达式位",
                                    ident.name
                                ));
                            } else {
                                diag = diag.with_help(
                                    "大写开头的名字是构造器：先声明和类型，如 `Shape: type = | Circle Int`",
                                );
                            }
                            self.diagnostics.push(diag);
                            expr.kind = ExprKind::Error;
                        }
                    }
                } else if let Some(builtin) = builtin_fn(&ident.name) {
                    expr.kind = ExprKind::Var(Var::Builtin(builtin));
                } else {
                    self.diagnostics.push(Diagnostic::error(
                        codes::UNDEFINED_NAME,
                        ident.span,
                        format!("未定义的名字 `{}`", ident.name),
                    ));
                    expr.kind = ExprKind::Error;
                }
            }
            ExprKind::Lit(Lit::Str(parts)) => {
                for part in parts {
                    if let StrPart::Interp(inner) = part {
                        self.resolve_expr(inner, scopes, ctx);
                    }
                }
            }
            ExprKind::Unary { operand, .. } => self.resolve_expr(operand, scopes, ctx),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.resolve_expr(lhs, scopes, ctx);
                self.resolve_expr(rhs, scopes, ctx);
            }
            ExprKind::Call { callee, args } => {
                self.resolve_expr(callee, scopes, ctx);
                for arg in args {
                    self.resolve_expr(arg, scopes, ctx);
                }
            }
            ExprKind::Lambda { params, body } => {
                // lambda 有自己的作用域；与函数内其他绑定一样，不允许遮蔽任何可见名字
                // （MVP 编译器限制，见 spec/mvp.md）。外层不可变绑定对它可见，成为捕获。
                // `_` 参数有槽位但不绑定名字。
                self.lambda_depth += 1;
                self.var_capture_stack.push(VarCapture::default());
                scopes.push(HashMap::new());
                for p in params.iter_mut() {
                    let local = self.declare_local(&p.name, LocalKind::LambdaParam);
                    p.local = Some(local);
                    if p.name.name != "_" {
                        self.bind(scopes, &p.name, local);
                    }
                }
                self.resolve_block(body, scopes, ctx);
                scopes.pop();
                self.lambda_depth -= 1;
                let capture = self.var_capture_stack.pop().unwrap_or_default();
                if capture.read || capture.write {
                    self.lambda_var_captures.insert(expr_span, capture);
                }
            }
            ExprKind::If { cond, then, else_ } => {
                self.resolve_expr(cond, scopes, ctx);
                scopes.push(HashMap::new());
                self.resolve_block(then, scopes, ctx);
                scopes.pop();
                if let Some(else_block) = else_ {
                    scopes.push(HashMap::new());
                    self.resolve_block(else_block, scopes, ctx);
                    scopes.pop();
                }
            }
            ExprKind::Block(inner) => {
                scopes.push(HashMap::new());
                self.resolve_block(inner, scopes, ctx);
                scopes.pop();
            }
            ExprKind::Case(case) => {
                if let Some(scrutinee) = &mut case.scrutinee {
                    self.resolve_expr(scrutinee, scopes, ctx);
                }
                // 每个分支有自己的作用域：模式绑定只在这个分支的守卫与体内可见。
                for branch in &mut case.branches {
                    scopes.push(HashMap::new());
                    self.resolve_pattern(&mut branch.pattern, scopes, ctx);
                    if let Some(guard) = &mut branch.guard {
                        self.resolve_expr(guard, scopes, ctx);
                    }
                    self.resolve_block(&mut branch.body, scopes, ctx);
                    scopes.pop();
                }
            }
            ExprKind::Member { obj, name } => {
                if let Some(local) = lookup_local(scopes, &name.name) {
                    self.ufcs_locals.insert(expr.span, local);
                }
                // `module.Type.method(x)`：显式选择跨模块同名类型的方法。
                if let ExprKind::Member {
                    obj: module_expr,
                    name: owner,
                } = &obj.kind
                {
                    if let ExprKind::Name(module) = &module_expr.kind {
                        let owner_ty = if lookup_local(scopes, &module.name).is_none() {
                            self.qualified_type(ctx.current, &module.name, &owner.name)
                        } else {
                            None
                        };
                        if let Some(owner_ty) = owner_ty {
                            let key = (MethodOwner::Type(owner_ty), name.name.clone());
                            if let Some(&method) = self.methods.get(&key) {
                                expr.kind = ExprKind::Var(Var::Top(method));
                            } else {
                                self.diagnostics.push(Diagnostic::error(
                                    codes::UNDEFINED_NAME,
                                    name.span,
                                    format!(
                                        "类型 `{}.{}` 没有方法 `{}`",
                                        module.name, owner.name, name.name
                                    ),
                                ));
                                expr.kind = ExprKind::Error;
                            }
                            return;
                        }
                    }
                }
                // `Int.div` / `Int.rem`：stdlib 的 total 孪生，限定名在名称解析就落到内建。
                if let ExprKind::Name(owner) = &obj.kind {
                    // 与 ExprKind::Name 一样局部优先：模块名不能劫持局部字段 / UFCS。
                    if lookup_local(scopes, &owner.name).is_some() {
                        self.resolve_expr(obj, scopes, ctx);
                        return;
                    }
                    if owner.name == "Int" && matches!(name.name.as_str(), "div" | "rem") {
                        expr.kind = ExprKind::Var(Var::Builtin(if name.name == "div" {
                            Builtin::IntDiv
                        } else {
                            Builtin::IntRem
                        }));
                        return;
                    }
                    let builtin = match (owner.name.as_str(), name.name.as_str()) {
                        ("Int", "abs") => Some(Builtin::IntAbs),
                        ("Bool", "not") => Some(Builtin::BoolNot),
                        ("Option", "or") => Some(Builtin::OptionOr),
                        ("Result", "or") => Some(Builtin::ResultOr),
                        ("Option", "ok_or") => Some(Builtin::OptionOkOr),
                        ("Result", "map_err") => Some(Builtin::ResultMapErr),
                        ("Out", "println") => Some(Builtin::OutPrintln),
                        ("In", "readline") => Some(Builtin::InReadline),
                        ("Fs", "open") => Some(Builtin::FsOpen),
                        ("Fs", "with_open") => Some(Builtin::FsWithOpen),
                        ("File", "read") => Some(Builtin::FileRead),
                        ("File", "write") => Some(Builtin::FileWrite),
                        ("File", "with") => Some(Builtin::FileWith),
                        _ => None,
                    };
                    if let Some(builtin) = builtin {
                        expr.kind = ExprKind::Var(Var::Builtin(builtin));
                        return;
                    }
                    // 静态 Type.method 先于模块自限定，避免 Shape.eko 里的 Shape 被当成模块。
                    match self.method_owner_for(ctx.current, &owner.name) {
                        NameLookup::Found(method_owner) => {
                            if let Some(&method) =
                                self.methods.get(&(method_owner, name.name.clone()))
                            {
                                expr.kind = ExprKind::Var(Var::Top(method));
                                return;
                            }
                        }
                        NameLookup::Ambiguous(candidates) => {
                            self.ambiguity_modules(owner.span, &owner.name, &candidates);
                            expr.kind = ExprKind::Error;
                            return;
                        }
                        NameLookup::Missing => {}
                    }
                    if let Some(module) = self.visible_module(ctx.current, &owner.name) {
                        let qualified = if name.is_upper() {
                            self.qualified_ctor(ctx.current, &owner.name, &name.name)
                                .map(Var::Ctor)
                        } else {
                            self.qualified_top(ctx.current, &owner.name, &name.name)
                                .map(Var::Top)
                        };
                        if let Some(var) = qualified {
                            if let Var::Top(def) = var {
                                if !ctx.is_func[def.0]
                                    && module == self.decl_module(ctx.current)
                                    && def.0 >= ctx.current.0
                                {
                                    self.diagnostics.push(Diagnostic::error(
                                        codes::FORWARD_REF,
                                        name.span,
                                        format!("顶层值 `{}` 不能前向引用", name.name),
                                    ));
                                }
                            }
                            expr.kind = ExprKind::Var(var);
                        } else {
                            self.diagnostics.push(Diagnostic::error(
                                codes::UNDEFINED_NAME,
                                name.span,
                                if name.is_upper() {
                                    format!("模块 `{}` 没有构造器 `{}`", owner.name, name.name)
                                } else {
                                    format!(
                                        "模块 `{}` 没有导出的名字 `{}`（main 与 test_* 不导出）",
                                        owner.name, name.name
                                    )
                                },
                            ));
                            expr.kind = ExprKind::Error;
                        }
                        return;
                    }
                }
                self.resolve_expr(obj, scopes, ctx);
            }
            ExprKind::Index { obj, index } => {
                self.resolve_expr(obj, scopes, ctx);
                self.resolve_expr(index, scopes, ctx);
            }
            ExprKind::Slice {
                obj, start, end, ..
            } => {
                self.resolve_expr(obj, scopes, ctx);
                for bound in start.iter_mut().chain(end.iter_mut()) {
                    self.resolve_expr(bound, scopes, ctx);
                }
            }
            ExprKind::Tuple(elems) | ExprKind::List(elems) => {
                for e in elems {
                    self.resolve_expr(e, scopes, ctx);
                }
            }
            ExprKind::Record(fields) => {
                for f in fields {
                    self.resolve_expr(&mut f.value, scopes, ctx);
                }
            }
            ExprKind::With { obj, fields } => {
                self.resolve_expr(obj, scopes, ctx);
                for field in fields {
                    self.resolve_expr(&mut field.value, scopes, ctx);
                }
            }
            ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Error => {}
        }
    }

    /// 模式里的绑定名进当前分支作用域；构造器名解析成编号（未定义的已报 E2002）。
    fn resolve_pattern(&mut self, pattern: &mut Pattern, scopes: &mut Scopes, ctx: &Ctx) {
        match &mut pattern.kind {
            PatternKind::Binding { name, local } => {
                let id = self.declare_local(name, LocalKind::Pattern);
                *local = Some(id);
                self.bind(scopes, name, id);
            }
            PatternKind::Typed { name, local, .. } => {
                let id = self.declare_local(name, LocalKind::Pattern);
                *local = Some(id);
                self.bind(scopes, name, id);
            }
            PatternKind::Ctor(c) => {
                let mut ambiguous = false;
                if let Some(module) = &c.module {
                    c.ctor = self.qualified_ctor(ctx.current, &module.name, &c.name.name);
                } else {
                    match self.ctor_for(ctx.current, &c.name.name) {
                        NameLookup::Found(ctor) => c.ctor = Some(ctor),
                        NameLookup::Ambiguous(candidates) => {
                            self.ambiguity_modules(c.name.span, &c.name.name, &candidates);
                            c.ctor = None;
                            ambiguous = true;
                        }
                        NameLookup::Missing => c.ctor = None,
                    }
                }
                if c.ctor.is_none() && !ambiguous {
                    let diag = Diagnostic::error(
                        codes::UNDEFINED_NAME,
                        c.name.span,
                        format!("未定义的构造器 `{}`", c.name.name),
                    )
                    .with_help("模式里大写开头的名字是构造器：先声明和类型或导入其模块");
                    self.diagnostics.push(diag);
                }
                for arg in &mut c.args {
                    self.resolve_pattern(arg, scopes, ctx);
                }
                for field in &mut c.fields {
                    self.resolve_pattern(&mut field.pattern, scopes, ctx);
                }
            }
            PatternKind::Tuple(elems) => {
                for e in elems {
                    self.resolve_pattern(e, scopes, ctx);
                }
            }
            PatternKind::Wild | PatternKind::Lit(_) | PatternKind::Error => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::lex;
    use crate::parser::parse;

    /// 测试辅助：把块项当表达式（绑定 / `<-` 取它的右边）。
    trait ItemExpr {
        fn expr(&self) -> &Expr;
    }

    impl ItemExpr for BlockItem {
        fn expr(&self) -> &Expr {
            match self {
                BlockItem::Expr(e) => e,
                BlockItem::Let(l) => &l.init,
                BlockItem::Assign(a) => &a.value,
                BlockItem::EarlyReturn(e) => &e.init,
            }
        }
    }

    fn resolved(src: &str) -> (Program, Resolution) {
        let (tokens, _) = lex(src);
        let (mut program, diags) = parse(tokens);
        assert!(diags.is_empty(), "{diags:#?}");
        let resolution = resolve(&mut program);
        (program, resolution)
    }

    fn codes_of(src: &str) -> Vec<&'static str> {
        resolved(src).1.diagnostics.iter().map(|d| d.code).collect()
    }

    /// 收集表达式里所有 `Var`，按出现顺序。
    fn vars(e: &Expr, out: &mut Vec<Var>) {
        match &e.kind {
            ExprKind::Var(v) => out.push(*v),
            ExprKind::Unary { operand, .. } => vars(operand, out),
            ExprKind::Binary { lhs, rhs, .. } => {
                vars(lhs, out);
                vars(rhs, out);
            }
            ExprKind::Call { callee, args } => {
                vars(callee, out);
                args.iter().for_each(|a| vars(a, out));
            }
            ExprKind::If { cond, then, else_ } => {
                vars(cond, out);
                block_vars(then, out);
                if let Some(b) = else_ {
                    block_vars(b, out);
                }
            }
            ExprKind::Case(case) => {
                if let Some(s) = &case.scrutinee {
                    vars(s, out);
                }
                for b in &case.branches {
                    if let Some(g) = &b.guard {
                        vars(g, out);
                    }
                    block_vars(&b.body, out);
                }
            }
            ExprKind::Lambda { body, .. } => block_vars(body, out),
            ExprKind::Block(b) => block_vars(b, out),
            ExprKind::Member { obj, .. } => vars(obj, out),
            ExprKind::Name(_) => panic!("unresolved name left behind: {e:?}"),
            _ => {}
        }
    }

    fn block_vars(b: &Block, out: &mut Vec<Var>) {
        for item in &b.items {
            match item {
                BlockItem::Let(l) => vars(&l.init, out),
                BlockItem::Assign(a) => vars(&a.value, out),
                BlockItem::EarlyReturn(e) => vars(&e.init, out),
                BlockItem::Expr(e) => vars(e, out),
            }
        }
    }

    #[test]
    fn params_locals_and_recursion_get_stable_ids() {
        let (program, r) =
            resolved("fact: (n: Int) -> Int =\n    if n <= 1: 1 else: n * fact(n - 1)\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let n = f.params[0].local.unwrap();
        assert_eq!(
            r.locals[n.0],
            LocalDecl {
                name: "n".into(),
                span: Span::new(7, 8),
                kind: LocalKind::Param {
                    decl: DefId(0),
                    index: 0
                }
            }
        );
        let mut found = Vec::new();
        vars(f.body.items[0].expr(), &mut found);
        assert_eq!(
            found,
            vec![
                Var::Local(n),
                Var::Local(n),
                Var::Top(DefId(0)),
                Var::Local(n)
            ]
        );
    }

    #[test]
    fn lets_get_ids_in_order() {
        let (program, r) =
            resolved("f: (a: Int) -> Int =\n    b: Int = a\n    c: Int = b\n    a + b + c\n");
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let a = f.params[0].local.unwrap();
        let [BlockItem::Let(b), BlockItem::Let(c), BlockItem::Expr(e)] = &f.body.items[..] else {
            panic!()
        };
        assert_eq!(
            (a, b.local.unwrap(), c.local.unwrap()),
            (LocalId(0), LocalId(1), LocalId(2))
        );
        let mut found = Vec::new();
        vars(e, &mut found);
        assert_eq!(
            found,
            vec![
                Var::Local(LocalId(0)),
                Var::Local(LocalId(1)),
                Var::Local(LocalId(2))
            ]
        );
        assert!(r.diagnostics.is_empty());
    }

    #[test]
    fn top_level_binding_block_has_a_local_scope() {
        let (program, r) = resolved("x: Int =\n    y: Int = 1\n    y + 1\nmain: () -> Int = x\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Binding(binding) = &program.decls[0].kind else {
            panic!()
        };
        let [BlockItem::Let(y), BlockItem::Expr(result)] = &binding.init.items[..] else {
            panic!()
        };
        let mut found = Vec::new();
        vars(result, &mut found);
        assert_eq!(found, vec![Var::Local(y.local.unwrap())]);
    }

    #[test]
    fn undefined_name_has_its_span() {
        let (program, r) = resolved("f: () -> Int = x\n");
        assert_eq!(codes_of("f: () -> Int = x\n"), vec![codes::UNDEFINED_NAME]);
        assert_eq!(r.diagnostics[0].span, Some(Span::new(15, 16)));
        assert!(r.diagnostics[0].help.is_none());
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        assert!(matches!(f.body.items[0].expr().kind, ExprKind::Error));
        // 小写未定义名字没有构造器提示；大写的有
        let (_, r) = resolved("f: () -> Int = Nope\n");
        assert_eq!(r.diagnostics[0].code, codes::UNDEFINED_NAME);
        assert!(r.diagnostics[0]
            .help
            .as_deref()
            .unwrap_or("")
            .contains("构造器"));
        assert!(r.diagnostics[0].message.contains("未定义的构造器 `Nope`"));
    }

    #[test]
    fn duplicate_definitions() {
        let (_, r) = resolved("f: () -> Int = 1\nf: () -> Int = 2\n");
        assert_eq!(r.diagnostics.len(), 1);
        assert_eq!(r.diagnostics[0].code, codes::DUPLICATE_DEF);
        assert_eq!(r.diagnostics[0].span, Some(Span::new(17, 18)));
        assert_eq!(r.diagnostics[0].labels[0].span, Span::new(0, 1));

        assert_eq!(
            codes_of("f: (x: Int, x: Int) -> Int = x\n"),
            vec![codes::DUPLICATE_DEF]
        );
        assert_eq!(
            codes_of("f: (x: Int) -> Int =\n    x: Int = 1\n    x\n"),
            vec![codes::DUPLICATE_DEF]
        );
        assert_eq!(
            codes_of("f: () -> Int =\n    x: Int = 1\n    x: Int = 2\n    x\n"),
            vec![codes::DUPLICATE_DEF]
        );
        // 不同分支里的同名绑定互不干扰
        let (_, r) = resolved("f: (a: Int) -> Int =\n    if a > 0:\n        y: Int = 1\n        y\n    else:\n        y: Int = 2\n        y\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        // 局部名字遮蔽顶层函数是允许的（局部优先）
        let (_, r) = resolved("g: () -> Int = 1\nf: () -> Int =\n    g: Int = 2\n    g\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
    }

    #[test]
    fn indirect_top_level_value_cycles_are_rejected() {
        let (_, r) = resolved("a: Int = f()\nf: () -> Int = a\n");
        assert_eq!(r.diagnostics.len(), 1, "{:#?}", r.diagnostics);
        assert_eq!(r.diagnostics[0].code, codes::FORWARD_REF);
        assert!(r.diagnostics[0].message.contains("a → f → a"));

        let (_, r) = resolved("a: Int = f()\nf: () -> Int = g()\ng: () -> Int = a\n");
        assert!(r.diagnostics[0].message.contains("a → f → g → a"));

        // 不含值绑定的函数递归不是初始化环，仍由正常运行时语义处理。
        let (_, r) = resolved("f: () -> Int = g()\ng: () -> Int = f()\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let (_, r) = resolved("a: Int = 1\nf: () -> Int = a + a\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
    }

    #[test]
    fn lambda_params_and_captures_resolve_in_lexical_scope() {
        let (program, r) = resolved(
            "make: (n: Int) -> (Int) -> Int =\n    (x):\n        y: Int = n + x\n        y * 2\nmain: () -> Int = make(1)(2)\n",
        );
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let n = f.params[0].local.unwrap();
        let [BlockItem::Expr(lambda)] = &f.body.items[..] else {
            panic!()
        };
        let ExprKind::Lambda { params, body } = &lambda.kind else {
            panic!()
        };
        let x = params[0].local.unwrap();
        assert_eq!(r.locals[x.0].kind, LocalKind::LambdaParam);
        let [BlockItem::Let(y), BlockItem::Expr(result)] = &body.items[..] else {
            panic!()
        };
        // lambda 体同时看到参数 x、外层参数 n 与自己的绑定 y（词法作用域）
        let mut found = Vec::new();
        vars(&y.init, &mut found);
        assert_eq!(found, vec![Var::Local(n), Var::Local(x)]);
        let mut found = Vec::new();
        vars(result, &mut found);
        assert_eq!(found, vec![Var::Local(y.local.unwrap())]);
    }

    #[test]
    fn lambda_does_not_shadow_visible_names() {
        // MVP 限制：lambda 参数与体内绑定不能遮蔽任何可见名字（与嵌套块一致）
        assert_eq!(
            codes_of("f: (x: Int) -> Int = (x): x\n"),
            vec![codes::DUPLICATE_DEF]
        );
        assert_eq!(
            codes_of("f: (x: Int) -> Int =\n    (y):\n        x: Int = 1\n        y\n"),
            vec![codes::DUPLICATE_DEF]
        );
        // lambda 的参数互相重名也不行
        assert_eq!(
            codes_of("f: (Int, Int) -> Int = (x, x): x\n"),
            vec![codes::DUPLICATE_DEF]
        );
        // 两个并列 lambda 的作用域互不影响
        let (_, r) =
            resolved("f: () -> (Int) -> Int =\n    g: (Int) -> Int = (x): x\n    (y): y\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        // `_` 参数不绑定名字：两个 `_` 不算重名，也不能被引用（引用 `_` 是 E4001）
        let (program, r) = resolved("f: (g: (Int, Int) -> Int) -> Int = g((_, _): 1)\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let [BlockItem::Expr(e)] = &f.body.items[..] else {
            panic!()
        };
        let ExprKind::Call { args, .. } = &e.kind else {
            panic!()
        };
        let ExprKind::Lambda { params, .. } = &args[0].kind else {
            panic!()
        };
        assert_eq!(params.len(), 2);
        assert!(params.iter().all(|p| p.local.is_some()));
        assert_eq!(r.locals.len(), 3, "g、两个 `_` 参数");
    }

    #[test]
    fn lambda_bodies_follow_top_level_rules() {
        // lambda 体里的名字走同一套规则：未定义、顶层值前向引用都照样报
        assert_eq!(
            codes_of("f: () -> (Int) -> Int = (x): nope\n"),
            vec![codes::UNDEFINED_NAME]
        );
        assert_eq!(
            codes_of("f: () -> (Int) -> Int = (x): v\nv: Int = 1\n"),
            vec![codes::FORWARD_REF]
        );
        // 顶层函数在 lambda 里作值：允许（函数可以前向引用）
        assert!(codes_of("f: () -> (Int) -> Int = (x): g(x)\ng: (x: Int) -> Int = x\n").is_empty());
        // lambda 体经顶层值形成的求值环也会被拒绝
        let (_, r) = resolved("a: (Int) -> Int = (x): a(x)\n");
        assert_eq!(r.diagnostics.len(), 1, "{:#?}", r.diagnostics);
        assert_eq!(r.diagnostics[0].code, codes::FORWARD_REF);
        // M3a 刻意保守：即使 lambda 延迟执行，也把它纳入值环分析；spec 记录了替代写法。
        assert_eq!(
            codes_of(
                "f: (Int) -> Int = (x): if x == 0: 0 else: g(x - 1)\ng: (x: Int) -> Int = f(x)\n"
            ),
            vec![codes::FORWARD_REF]
        );
    }

    #[test]
    fn names_inside_data_literals_resolve() {
        // 名称解析递归进 tuple / list / record 字面量与插值；未定义名字照样报
        assert_eq!(
            codes_of("f: () -> (Int, Int) = (x, 1)\n"),
            vec![codes::UNDEFINED_NAME]
        );
        assert_eq!(
            codes_of("f: () -> [Int] = [1, x]\n"),
            vec![codes::UNDEFINED_NAME]
        );
        assert_eq!(
            codes_of("f: () -> {x: Int} = {x: nope}\n"),
            vec![codes::UNDEFINED_NAME]
        );
        assert_eq!(
            codes_of("f: () -> Str = \"{nope}\"\n"),
            vec![codes::UNDEFINED_NAME]
        );
        // 数据字面量里的绑定与捕获：lambda 捕获经 record 字段传递
        let (program, r) = resolved(
            "make: (n: Int) -> {f: (Int) -> Int} = {f: (x): x + n}\nmain: () -> Int = make(1).f(2)\n",
        );
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let n = f.params[0].local.unwrap();
        let [BlockItem::Expr(record)] = &f.body.items[..] else {
            panic!()
        };
        let ExprKind::Record(fields) = &record.kind else {
            panic!()
        };
        let ExprKind::Lambda { body, .. } = &fields[0].value.kind else {
            panic!()
        };
        let mut found = Vec::new();
        vars(body.items[0].expr(), &mut found);
        assert_eq!(found, vec![Var::Local(LocalId(1)), Var::Local(n)]);
    }

    #[test]
    fn forward_reference_rules() {
        assert_eq!(
            codes_of("a: Int = b\nb: Int = 1\n"),
            vec![codes::FORWARD_REF]
        );
        assert_eq!(
            codes_of("f: () -> Int = v\nv: Int = 1\n"),
            vec![codes::FORWARD_REF]
        );
        assert_eq!(codes_of("a: Int = a\n"), vec![codes::FORWARD_REF]);
        assert!(codes_of("f: () -> Int = g()\ng: () -> Int = 1\n").is_empty());
        assert!(codes_of("v: Int = 1\nf: () -> Int = v\n").is_empty());
        let (_, r) = resolved("a: Int = b\nb: Int = 1\n");
        assert_eq!(r.diagnostics[0].span, Some(Span::new(9, 10)));
    }

    #[test]
    fn sum_types_and_constructors_register() {
        let src = "\nShape: type =\n    | Circle Int\n    | Rect {w: Int, h: Int}\n    | Horse\nshow: (s: Shape) -> Str =\n    case s:\n        Circle r -> \"r\"\n        Rect {w, h} -> \"wh\"\n        Horse -> \"horse\"\nmain: () -> Str = show(Circle 1) ++ show(Rect {w: 1, h: 2}) ++ show(Horse)\n";
        let (program, r) = resolved(src);
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        // 内建的 7 个构造器在前，用户的随后
        assert_eq!(r.ctors.len() as u32, builtin_ctor::COUNT + 3);
        let circle = r.ctor_names["Circle"];
        assert_eq!(circle, CtorId(builtin_ctor::COUNT));
        assert_eq!(
            r.ctors[circle.0 as usize],
            CtorDecl {
                name: "Circle".into(),
                span: Span::new(21, 27),
                owner: TypeOwner::User(DefId(0)),
                index: 0,
                transparent: false,
                payload: Some(Type {
                    kind: TypeKind::Name(Ident {
                        name: "Int".into(),
                        span: Span::new(28, 31)
                    }),
                    span: Span::new(28, 31)
                }),
                fields: None,
            }
        );
        assert_eq!(r.types["Shape"], TypeOwner::User(DefId(0)));
        assert_eq!(r.types["Option"], TypeOwner::Option);
        assert_eq!(r.ctor_names["None"], builtin_ctor::NONE);
        assert!(r.ctors[builtin_ctor::SOME.0 as usize].takes_positional_arg());
        assert!(r.ctors[circle.0 as usize].takes_positional_arg());
        assert!(r.ctors[r.ctor_names["Rect"].0 as usize].takes_record());
        assert!(!r.ctors[r.ctor_names["Horse"].0 as usize].takes_positional_arg());
        // 表达式位与模式位的构造器都解析成 Var::Ctor / CtorPattern.ctor
        let DeclKind::Func(show) = &program.decls[1].kind else {
            panic!()
        };
        let [BlockItem::Expr(e)] = &show.body.items[..] else {
            panic!("{:#?}", show.body)
        };
        let ExprKind::Case(case) = &e.kind else {
            panic!("{:#?}", show.body)
        };
        let [a, b, c] = &case.branches[..] else {
            panic!()
        };
        let PatternKind::Ctor(circle_pat) = &a.pattern.kind else {
            panic!()
        };
        assert_eq!(circle_pat.ctor, Some(circle));
        let r_local = match &circle_pat.args[0].kind {
            PatternKind::Binding { local, .. } => local.unwrap(),
            other => panic!("{other:?}"),
        };
        assert_eq!(r.locals[r_local.0].kind, LocalKind::Pattern);
        // 记录模式的简写字段是绑定
        let PatternKind::Ctor(rect) = &b.pattern.kind else {
            panic!()
        };
        assert_eq!(rect.ctor, r.ctor_names.get("Rect").copied());
        assert_eq!(rect.fields.len(), 2);
        assert!(rect
            .fields
            .iter()
            .all(|f| matches!(f.pattern.kind, PatternKind::Binding { local: Some(_), .. })));
        // 分支体引用模式绑定
        let mut found = Vec::new();
        vars(b.body.items[0].expr(), &mut found);
        assert!(found.iter().all(|v| matches!(v, Var::Local(_))));
        let PatternKind::Ctor(horse) = &c.pattern.kind else {
            panic!()
        };
        assert_eq!(horse.ctor, r.ctor_names.get("Horse").copied());
        assert!(horse.args.is_empty() && horse.fields.is_empty());

        // 类型可以先于函数体被引用（类型是静态的）；内建构造器与用户构造器同名报 E2001
        let (_, r) = resolved("f: (s: Shape) -> Int = 1\nShape: type =\n    | A\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        assert_eq!(
            codes_of("T: type =\n    | Some Int\n"),
            vec![codes::DUPLICATE_DEF]
        );
        assert_eq!(
            codes_of("T: type =\n    | A\nA: () -> Int = 1\n"),
            vec![codes::DUPLICATE_DEF]
        );
        assert_eq!(
            codes_of("IntErr: type =\n    | X\n"),
            vec![codes::DUPLICATE_DEF]
        );
        let (_, r) = resolved("T: type =\n    | A\nU: type =\n    | A\n");
        assert_eq!(r.diagnostics.len(), 1, "{:#?}", r.diagnostics);
        assert_eq!(r.diagnostics[0].code, codes::DUPLICATE_DEF);
        assert!(r.diagnostics[0].message.contains("另一个构造器"));
        // 类型名与构造器同名可以（类型位与表达式位不混）
        assert!(codes_of("Foo: type =\n    | Foo\nf: () -> Foo = Foo\n").is_empty());
    }

    #[test]
    fn builtins_resolve_after_user_declarations() {
        // 内建函数：没有同名声明时才解析成 Builtin；用户的 length 优先
        let (program, r) = resolved(
            "f: (xs: [Int]) -> Int = length(xs)\nlength: (xs: [Int]) -> Int = 0\ng: (s: Str) -> Int = length(s)\n",
        );
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let mut found = Vec::new();
        vars(f.body.items[0].expr(), &mut found);
        assert_eq!(found, vec![Var::Top(DefId(1)), Var::Local(LocalId(0))]);
        let DeclKind::Func(g) = &program.decls[2].kind else {
            panic!()
        };
        let mut found = Vec::new();
        vars(g.body.items[0].expr(), &mut found);
        assert_eq!(found, vec![Var::Top(DefId(1)), Var::Local(LocalId(2))]);
        // Int.div / Int.rem 落到内建；Int 作为普通名字是未定义的类型名
        let (program, r) = resolved(
            "safe: (a: Int, b: Int) -> Result<Int, IntErr> = Int.div(a, b)\nmain: () -> Int = 1\n",
        );
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Func(safe) = &program.decls[0].kind else {
            panic!()
        };
        let [BlockItem::Expr(e)] = &safe.body.items[..] else {
            panic!()
        };
        let ExprKind::Call { callee, args } = &e.kind else {
            panic!()
        };
        assert!(matches!(
            callee.kind,
            ExprKind::Var(Var::Builtin(Builtin::IntDiv))
        ));
        assert_eq!(args.len(), 2);
        // abort / assert 是内建
        let (_, r) = resolved("f: () ~> () =\n    assert(True)\n    abort(\"x\")\n");
        assert!(r.diagnostics.is_empty());
        let (_, r) = resolved("f: () -> Int = Int\n");
        assert_eq!(r.diagnostics[0].code, codes::UNDEFINED_NAME);
        assert!(r.diagnostics[0].help.as_deref().unwrap().contains("类型名"));
    }

    #[test]
    fn early_return_items_bind_locals() {
        let (program, r) = resolved(
            "f: (xs: [Int]) -> Option<Int> =\n    x <- get(xs, 0)\n    _ <- get(xs, 1)\n    Some x\n",
        );
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let [BlockItem::EarlyReturn(x), BlockItem::EarlyReturn(discard), BlockItem::Expr(last)] =
            &f.body.items[..]
        else {
            panic!()
        };
        assert_eq!(r.locals[x.local.unwrap().0].kind, LocalKind::Let);
        assert!(discard.local.is_none());
        let mut found = Vec::new();
        vars(last, &mut found);
        assert_eq!(
            found,
            vec![Var::Ctor(builtin_ctor::SOME), Var::Local(x.local.unwrap())]
        );
        // `<-` 绑定与已有名字重名同样是 E2001
        assert_eq!(
            codes_of("f: (x: Int) -> Option<Int> =\n    x <- Some 1\n    Some x\n"),
            vec![codes::DUPLICATE_DEF]
        );
    }

    // ---- M5：`:=`、可省略返回类型的函数、用户泛型 ----

    #[test]
    fn inference_bindings_follow_the_same_name_rules() {
        // 顶层 `:=` 是普通值绑定：后面的函数照常引用它，前向引用与求值环规则不变
        let (program, r) = resolved("n := 1\nf: () -> Int = n * 2\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Binding(b) = &program.decls[0].kind else {
            panic!("got {:?}", program.decls[0].kind)
        };
        assert!(b.ty.is_none());
        let DeclKind::Func(f) = &program.decls[1].kind else {
            panic!()
        };
        let mut found = Vec::new();
        vars(f.body.items[0].expr(), &mut found);
        assert_eq!(found, vec![Var::Top(DefId(0))]);
        assert_eq!(codes_of("a := b\nb := 1\n"), vec![codes::FORWARD_REF]);
        let (_, r) = resolved("a := f()\nf: () -> Int = a\n");
        assert_eq!(r.diagnostics.len(), 1, "{:#?}", r.diagnostics);
        assert_eq!(r.diagnostics[0].code, codes::FORWARD_REF);
        assert!(r.diagnostics[0].message.contains("a → f → a"));
        // 重名
        let (_, r) = resolved("x := 1\nx := 2\n");
        assert_eq!(r.diagnostics.len(), 1, "{:#?}", r.diagnostics);
        assert_eq!(r.diagnostics[0].code, codes::DUPLICATE_DEF);
        assert_eq!(r.diagnostics[0].span, Some(Span::new(7, 8)));
        // `:=` 右边的缩进块有自己的作用域
        let (program, r) =
            resolved("total :=\n    y: Int = 1\n    y + 1\nmain: () -> Int = total\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Binding(b) = &program.decls[0].kind else {
            panic!()
        };
        let [BlockItem::Let(y), BlockItem::Expr(result)] = &b.init.items[..] else {
            panic!()
        };
        assert!(y.ty.is_some());
        assert_eq!(r.locals[y.local.unwrap().0].kind, LocalKind::Let);
        let mut found = Vec::new();
        vars(result, &mut found);
        assert_eq!(found, vec![Var::Local(y.local.unwrap())]);

        // 局部 `:=`：LocalKind::Let，按顺序编号，重名规则与注解绑定相同
        let (program, r) =
            resolved("f: (n: Int) -> Int =\n    a := n\n    b := a\n    c: Int = b\n    c\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let n = f.params[0].local.unwrap();
        let [a, b, c, last] = &f.body.items[..] else {
            panic!()
        };
        let (BlockItem::Let(a), BlockItem::Let(b), BlockItem::Let(c), BlockItem::Expr(e)) =
            (a, b, c, last)
        else {
            panic!()
        };
        assert!(a.ty.is_none() && b.ty.is_none() && c.ty.is_some());
        assert_eq!(
            (a.local, b.local, c.local),
            (Some(LocalId(1)), Some(LocalId(2)), Some(LocalId(3)))
        );
        let mut found = Vec::new();
        vars(e, &mut found);
        assert_eq!(found, vec![Var::Local(LocalId(3))]);
        assert_eq!(n, LocalId(0));
        assert_eq!(
            codes_of("f: (x: Int) -> Int =\n    x := 1\n    x\n"),
            vec![codes::DUPLICATE_DEF]
        );
        assert_eq!(
            codes_of("f: () -> Int =\n    x := 1\n    x := 2\n    x\n"),
            vec![codes::DUPLICATE_DEF]
        );
        // lambda 里的 `:=` 同样不能遮蔽外层名字
        assert_eq!(
            codes_of("f: (x: Int) -> Int =\n    g := (y):\n        x := y\n        x\n    g(1)\n"),
            vec![codes::DUPLICATE_DEF]
        );
    }

    #[test]
    fn omitted_return_type_functions_resolve_like_other_functions() {
        // 类型变量 `a` 留在类型里，不当成值名解析；参数照常拿 LocalId
        let (program, r) = resolved("id<a>: (x: a) = x\nmain: () -> Int = id(1)\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Func(id) = &program.decls[0].kind else {
            panic!("got {:?}", program.decls[0].kind)
        };
        assert!(id.ret.is_none());
        let x = id.params[0].local.unwrap();
        assert_eq!(
            r.locals[x.0],
            LocalDecl {
                name: "x".into(),
                span: Span::new(8, 9),
                kind: LocalKind::Param {
                    decl: DefId(0),
                    index: 0
                }
            }
        );
        // 参数类型原样保留：小写名字 `a` 没有被改名，也没有 E2002
        assert!(matches!(
            &id.params[0].ty.kind,
            TypeKind::Name(i) if i.name == "a" && i.span == Span::new(11, 12)
        ));
        let DeclKind::Func(main) = &program.decls[1].kind else {
            panic!()
        };
        let mut found = Vec::new();
        vars(main.body.items[0].expr(), &mut found);
        assert_eq!(found, vec![Var::Top(DefId(0))]);
        // 函数可以前向引用，省略返回类型不改变这一点
        let (_, r) = resolved("main: () -> Int = double(1)\ndouble: (x: Int) = x * 2\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        // 递归也一样；局部名字遮蔽顶层函数仍是允许的
        let (_, r) = resolved("fact: (n: Int) =\n    if n <= 1: 1 else: n * fact(n - 1)\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        // 顶层值不能前向引用：省略返回类型的函数是函数，不是值
        assert!(codes_of("main: () -> Int = v\nv := 1\n") == vec![codes::FORWARD_REF]);
        assert!(codes_of("v := f()\nf: (x: Int) = x\n").is_empty());
        // 未定义名字照常报，不会被当成类型变量放过去
        assert_eq!(codes_of("f: (x: Int) = y\n"), vec![codes::UNDEFINED_NAME]);
    }

    #[test]
    fn generic_type_declarations_register_params_and_ctors() {
        let src = "Tree<a>: type =\n    | Leaf\n    | Node {left: Tree<a>, value: a, right: Tree<a>}\nsize<a>: (t: Tree<a>) -> Int =\n    case t:\n        Leaf -> 0\n        Node {left, _, right} -> size(left) + size(right)\nmain: () -> Int = size(Leaf)\n";
        let (program, r) = resolved(src);
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        // 类型参数保存在声明里，顺序不变
        let DeclKind::Type(tree) = &program.decls[0].kind else {
            panic!()
        };
        assert_eq!(
            tree.params
                .iter()
                .map(|p| p.name.as_str())
                .collect::<Vec<_>>(),
            vec!["a"]
        );
        // 构造器编号紧接内建的 7 个，按声明顺序；载荷里的表面类型原样登记
        assert_eq!(r.ctors.len() as u32, builtin_ctor::COUNT + 2);
        let leaf = r.ctor_names["Leaf"];
        let node = r.ctor_names["Node"];
        assert_eq!(
            (leaf, node),
            (CtorId(builtin_ctor::COUNT), CtorId(builtin_ctor::COUNT + 1))
        );
        assert_eq!(r.types["Tree"], TypeOwner::User(DefId(0)));
        assert!(!r.top.contains_key("Tree"), "类型名不进值名字表");
        let node_decl = &r.ctors[node.0 as usize];
        assert_eq!(node_decl.owner, TypeOwner::User(DefId(0)));
        assert_eq!(node_decl.index, 1);
        let Some(fields) = &node_decl.fields else {
            panic!()
        };
        assert_eq!(
            fields
                .iter()
                .map(|f| f.name.name.as_str())
                .collect::<Vec<_>>(),
            vec!["left", "value", "right"]
        );
        assert!(
            matches!(&fields[0].ty.kind, TypeKind::App { head, args } if head.name == "Tree" && args.len() == 1)
        );
        assert!(matches!(&fields[1].ty.kind, TypeKind::Name(i) if i.name == "a"));
        assert!(r.ctors[leaf.0 as usize].fields.is_none());
        // DefId 稳定：size / main 紧随类型声明；模式绑定与局部编号不受影响
        let DeclKind::Func(size) = &program.decls[1].kind else {
            panic!()
        };
        let t = size.params[0].local.unwrap();
        assert_eq!(
            r.locals[t.0].kind,
            LocalKind::Param {
                decl: DefId(1),
                index: 0
            }
        );
        let [BlockItem::Expr(e)] = &size.body.items[..] else {
            panic!()
        };
        let ExprKind::Case(case) = &e.kind else {
            panic!()
        };
        let [leaf_branch, node_branch] = &case.branches[..] else {
            panic!()
        };
        let PatternKind::Ctor(leaf_pat) = &leaf_branch.pattern.kind else {
            panic!()
        };
        assert_eq!(leaf_pat.ctor, Some(leaf));
        let PatternKind::Ctor(node_pat) = &node_branch.pattern.kind else {
            panic!()
        };
        assert_eq!(node_pat.ctor, Some(node));
        assert_eq!(
            node_pat
                .fields
                .iter()
                .filter(|f| f.name.is_some())
                .map(|f| match &f.pattern.kind {
                    PatternKind::Binding { local, .. } => local.unwrap(),
                    other => panic!("{other:?}"),
                })
                .collect::<Vec<_>>(),
            vec![LocalId(1), LocalId(2)]
        );
        assert_eq!(node_pat.fields.len(), 3, "`_` 字段按位置保留");
        let mut found = Vec::new();
        vars(node_branch.body.items[0].expr(), &mut found);
        assert_eq!(
            found,
            vec![
                Var::Top(DefId(1)),
                Var::Local(LocalId(1)),
                Var::Top(DefId(1)),
                Var::Local(LocalId(2))
            ]
        );
        let DeclKind::Func(main) = &program.decls[2].kind else {
            panic!()
        };
        let mut found = Vec::new();
        vars(main.body.items[0].expr(), &mut found);
        assert_eq!(found, vec![Var::Top(DefId(1)), Var::Ctor(leaf)]);

        // 类型参数与值名字互不相干：参数名可以和顶层绑定 / 参数同名
        let (_, r) = resolved(
            "a: Int = 1\nT<a>: type =\n    | A a\nf: (a: Int) -> Int =\n    b: T = A a\n    case b:\n        A v -> v\n",
        );
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        // 多个类型参数按顺序保存
        let (program, r) = resolved("Pair<a, b>: type =\n    | Pair {first: a, second: b}\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Type(pair) = &program.decls[0].kind else {
            panic!()
        };
        assert_eq!(
            pair.params
                .iter()
                .map(|p| p.name.as_str())
                .collect::<Vec<_>>(),
            vec!["a", "b"]
        );
        assert!(r.ctor_names.contains_key("Pair"));
        // 构造器与顶层 `:=` 绑定重名照旧拒绝
        assert_eq!(
            codes_of("X := 1\nT<a>: type =\n    | X\n"),
            vec![codes::DUPLICATE_DEF]
        );
        // 泛型类型与内建类型 / 其他类型重名
        assert_eq!(
            codes_of("Option<a>: type =\n    | A\n"),
            vec![codes::DUPLICATE_DEF]
        );
        // 两个泛型类型的构造器重名：与非泛型同一条规则
        let (_, r) = resolved("T<a>: type =\n    | A\nU<b>: type =\n    | A\n");
        assert_eq!(r.diagnostics.len(), 1, "{:#?}", r.diagnostics);
        assert_eq!(r.diagnostics[0].code, codes::DUPLICATE_DEF);
        assert!(r.diagnostics[0].message.contains("另一个构造器"));
    }
}
