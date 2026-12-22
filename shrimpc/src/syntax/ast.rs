//! Синтаксическое дерево: типы, выражения, паттерны и элементы программы.

/// Позиция в исходнике; номер файла закодирован в `line` (`file*1_000_000 + line`).
#[derive(Clone, Copy, Debug, Default)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
}

#[derive(Clone, Debug)]
pub enum TypeExpr {
    Name(String, Vec<TypeExpr>, Pos),
    Array(Box<TypeExpr>, Box<Expr>, Pos),
    Ref(Box<TypeExpr>, bool, Pos),
    Unit,
    Slice(Box<TypeExpr>, Pos),
    Range(Box<Expr>, Box<Expr>, Pos),
    Const(Box<Expr>),
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub k: EK,
    pub pos: Pos,
}

#[derive(Clone, Debug)]
pub enum EK {
    Int(i128),
    Float(f64),
    Bool(bool),
    Str(String),
    Unit,
    Path(Vec<String>),
    Unary(&'static str, Box<Expr>),
    Binary(&'static str, Box<Expr>, Box<Expr>),
    Assign(Option<&'static str>, Box<Expr>, Box<Expr>),
    Call(Vec<String>, Vec<TypeExpr>, Vec<Expr>),
    Field(Box<Expr>, String),
    Index(Box<Expr>, Box<Expr>),
    Slice(Box<Expr>, Option<Box<Expr>>, Option<Box<Expr>>),
    Deref(Box<Expr>),
    AddrOf(Box<Expr>, bool),
    StructLit(String, Vec<TypeExpr>, Vec<(String, Expr)>),
    ArrayLit(Vec<Expr>),
    ArrayRepeat(Box<Expr>, Box<Expr>),
    If(Box<Expr>, Block, Option<Box<Expr>>),
    Match(Box<Expr>, Vec<Arm>),
    Block(Block),
    While(Box<Expr>, Block),
    Loop(Block),
    For(String, Box<Expr>, Box<Expr>, bool, Block),
    /// `par for i in lo..hi { ... }`: итерации выполняются параллельно (компилятор доказывает отсутствие гонок)
    ParFor(String, Box<Expr>, Box<Expr>, Block),
    Break,
    Continue,
    Return(Option<Box<Expr>>),
    Cast(Box<Expr>, TypeExpr),
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Let { name: String, mutable: bool, ty: Option<TypeExpr>, init: Option<Expr>, pos: Pos },
    Expr(Expr),
}

#[derive(Clone, Debug)]
pub enum Pat {
    Wild,
    Bind(String),
    Int(i128),
    IntRange(i128, i128),
    Bool(bool),
    Variant(String, String, Vec<Pat>),
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub pat: Pat,
    pub body: Expr,
    pub pos: Pos,
}

#[derive(Clone, Debug)]
pub struct Generic {
    pub name: String,
    #[allow(dead_code)] // зарезервировано для сообщений о generic-параметрах
    pub is_const: bool,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: String,
    pub ty: TypeExpr,
    pub mutable: bool,
}

#[derive(Clone, Debug)]
pub struct FnDef {
    pub name: String,
    pub generics: Vec<Generic>,
    pub params: Vec<Param>,
    pub ret: Option<TypeExpr>,
    pub body: Block,
    pub attrs: Vec<String>,
    pub pos: Pos,
    /// контракты: `where a < b, r > a` (условия с именем результата — постусловия)
    pub wheres: Vec<Expr>,
    pub ret_name: Option<String>,
    /// `extern fn` — объявление внешней (C) функции без тела
    pub ext: bool,
}

#[derive(Clone, Debug)]
pub struct StructDef {
    pub name: String,
    pub generics: Vec<Generic>,
    pub fields: Vec<(String, TypeExpr)>,
    pub pos: Pos,
}

#[derive(Clone, Debug)]
pub struct EnumDef {
    pub name: String,
    pub generics: Vec<Generic>,
    pub variants: Vec<(String, Vec<TypeExpr>)>,
    pub pos: Pos,
}

#[derive(Clone, Debug)]
pub struct ConstDef {
    pub name: String,
    pub ty: TypeExpr,
    pub val: Expr,
    pub pos: Pos,
}

#[derive(Clone, Debug)]
pub struct StaticDef {
    pub name: String,
    pub ty: TypeExpr,
    pub pos: Pos,
}

#[derive(Clone, Debug)]
pub struct AliasDef {
    pub name: String,
    pub ty: TypeExpr,
    pub pos: Pos,
    /// `type Port = u16 where 1 <= self;`
    pub pred: Option<Expr>,
    pub pred_pos: Pos,
    pub pred_len: usize,
}

/// `mod name { ... }` или `mod name;` (тогда `external`, содержимое подгружает main.rs из файла).
pub struct ModDef {
    pub name: String,
    pub prog: Program,
    #[allow(dead_code)] // видимость модуля проверяется в `modules`
    pub public: bool,
    pub external: bool,
    pub pos: Pos,
}

/// Одна импортируемая сущность: `use a::b::c as d;` (для `use a::*;` glob = true).
#[derive(Clone, Debug)]
pub struct UseDecl {
    pub path: Vec<String>,
    pub alias: String,
    pub glob: bool,
    pub public: bool,
    pub pos: Pos,
}

#[derive(Default)]
pub struct Program {
    pub mods: Vec<ModDef>,
    pub uses: Vec<UseDecl>,
    pub public: std::collections::HashSet<String>,
    pub fns: Vec<FnDef>,
    pub structs: Vec<StructDef>,
    pub enums: Vec<EnumDef>,
    pub consts: Vec<ConstDef>,
    pub statics: Vec<StaticDef>,
    pub aliases: Vec<AliasDef>,
}
