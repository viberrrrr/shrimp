//! Типизированное промежуточное представление (typed IR, TIR).
//!
//! Это граница между двумя фазами компилятора:
//!
//! ```text
//! AST ──► typeck (типы, диапазоны, контракты, доказательства) ──► TIR ──► codegen ──► текст LLVM IR
//! ```
//!
//! TIR — граф потока управления из базовых блоков в SSA-форме. Каждая инструкция несёт типы
//! операндов (`LTy`), а все решения уже приняты фазой `typeck`: какие проверки остались
//! (они явно выражены сравнением и переходом на блок с вызовом `trap`), какие арифметические
//! операции без переполнения (флаги `nsw`/`nuw`), какие ссылки `noalias`. В TIR нет ни строк с
//! синтаксисом LLVM, ни знания о диапазонах значений: `codegen` только печатает его.

/// Номер базового блока внутри функции.
pub type BlockId = usize;

/// LLVM-тип значения.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LTy {
    Void,
    /// целое заданной ширины (`I(1)` — булево)
    I(u32),
    Ptr,
    F64,
    /// пустой агрегат `{}` (тип `()` и `Never`)
    Unit,
    /// заголовок `Vec`: `{ ptr, i64, i64 }`
    VecHdr,
    /// массив `[n x T]`
    Array(Box<LTy>, u64),
    /// анонимная структура `{ a, b }` (окружение `par for`)
    Struct(Vec<LTy>),
    /// именованная структура/enum программы (номер в `Module::adts`)
    Adt(u32),
}

/// Операнд инструкции.
#[derive(Clone, Debug, PartialEq)]
pub enum Opd {
    /// временное значение `%tN`
    Tmp(u32),
    /// слот `alloca` (`%aN`) или временное, которому присвоено имя `%tN` в `Alloca`
    Slot(u32),
    /// параметр функции `%p.имя`
    Param(String),
    /// произвольное имя регистра без префикса (`%имя`): служебные параметры `par for`
    Named(String),
    /// глобальный символ `@имя`
    Global(String),
    /// целая константа; ширину задаёт инструкция
    Int(i128),
    /// константа `f64` (битовое представление)
    Float(u64),
    Bool(bool),
    Undef,
    /// `zeroinitializer`
    Zero,
    Null,
    /// `inttoptr (i64 N to ptr)`
    IntToPtr(u64),
    /// пара «указатель, длина» для среза
    Fat(Box<Opd>, Box<Opd>),
}

impl Opd {
    /// Целая константа, если операнд — она.
    pub fn as_int(&self) -> Option<i128> {
        if let Opd::Int(c) = self {
            Some(*c)
        } else {
            None
        }
    }
    /// Разбирает пару среза на указатель и длину.
    pub fn fat(&self) -> (Opd, Opd) {
        match self {
            Opd::Fat(p, l) => ((**p).clone(), (**l).clone()),
            other => panic!("internal error: slice operand expected, got {:?}", other),
        }
    }
}

/// Флаги целочисленной арифметики.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Flags {
    pub nuw: bool,
    pub nsw: bool,
}

impl Flags {
    pub const NONE: Flags = Flags { nuw: false, nsw: false };
    pub const NSW: Flags = Flags { nuw: false, nsw: true };
    pub const NUW: Flags = Flags { nuw: true, nsw: false };
    pub const NUW_NSW: Flags = Flags { nuw: true, nsw: true };
}

/// Целочисленные бинарные операции.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    SDiv,
    UDiv,
    SRem,
    URem,
    And,
    Or,
    Xor,
    Shl,
    AShr,
    LShr,
}

/// Бинарные операции над `f64`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum FBinOp {
    Add,
    Sub,
    Mul,
    Div,
}

/// Предикаты целочисленного сравнения.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum IPred {
    Eq,
    Ne,
    Slt,
    Sle,
    Sgt,
    Sge,
    Ult,
    Ule,
    Ugt,
    Uge,
}

/// Предикаты сравнения `f64` (упорядоченные).
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum FPred {
    Oeq,
    /// неупорядоченное «не равно» (истинно и для NaN)
    Une,
    Olt,
    Ole,
    Ogt,
    Oge,
}

/// Преобразования значений.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum CastOp {
    SExt,
    ZExt,
    Trunc,
    SiToFp,
    UiToFp,
}

/// Функции рантайма Shrimp (`rt.rs`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Rt {
    Trap,
    PrintI64,
    PrintU64,
    PrintF64,
    PrintBool,
    PrintStr,
    PrintNl,
    ClockNs,
    Alloc,
    Free,
    VecGrow,
    ParFor,
}

/// Встроенные функции LLVM.
#[derive(Clone, Debug, PartialEq)]
pub enum Intr {
    Memcpy,
    Memmove,
    Memset,
    /// `llvm.<имя>.f64(double)`: `sqrt`, `fabs`, `floor`, `ceil`
    F64Un(&'static str, bool),
    /// `llvm.<minnum|maxnum>.f64(double, double)`
    F64Bin(&'static str),
    /// `llvm.<fptosi|fptoui>.sat.i<w>.f64`
    FpToIntSat { signed: bool, w: u32 },
}

/// Вызываемая функция.
#[derive(Clone, Debug, PartialEq)]
pub enum Callee {
    /// функция программы (имя без `@`)
    Func(String),
    Rt(Rt),
    Intr(Intr),
}

/// Атрибут аргумента вызова.
#[derive(Clone, Debug, PartialEq)]
pub enum ArgAttr {
    None,
    /// `sret(T) align A`
    Sret(LTy, u64),
}

/// Аргумент вызова.
#[derive(Clone, Debug, PartialEq)]
pub struct Arg {
    pub ty: LTy,
    pub v: Opd,
    pub attr: ArgAttr,
}

impl Arg {
    pub fn new(ty: LTy, v: Opd) -> Arg {
        Arg { ty, v, attr: ArgAttr::None }
    }
}

/// Инструкция. Результат (если есть) записывается в `dst`.
#[derive(Clone, Debug)]
pub enum Inst {
    Bin { dst: Opd, op: BinOp, fl: Flags, w: u32, a: Opd, b: Opd },
    FBin { dst: Opd, op: FBinOp, fast: bool, a: Opd, b: Opd },
    FNeg { dst: Opd, fast: bool, a: Opd },
    ICmp { dst: Opd, pred: IPred, w: u32, a: Opd, b: Opd },
    FCmp { dst: Opd, pred: FPred, fast: bool, a: Opd, b: Opd },
    Cast { dst: Opd, op: CastOp, from: LTy, v: Opd, to: LTy },
    Select { dst: Opd, cond: Opd, ty: LTy, a: Opd, b: Opd },
    Phi { dst: Opd, ty: LTy, inc: Vec<(Opd, BlockId)> },
    Load { dst: Opd, ty: LTy, ptr: Opd },
    Store { ty: LTy, val: Opd, ptr: Opd },
    /// `getelementptr inbounds` с индексами `(ширина, значение)`
    Gep { dst: Opd, ty: LTy, ptr: Opd, idx: Vec<(u32, Opd)> },
    Call { dst: Option<Opd>, ret: LTy, callee: Callee, args: Vec<Arg>, fast: bool },
}

/// Завершающая инструкция блока.
#[derive(Clone, Debug)]
pub enum Term {
    Br(BlockId),
    CondBr(Opd, BlockId, BlockId),
    /// `switch i32 v, label default [ i32 c, label b ... ]`
    Switch { v: Opd, default: BlockId, cases: Vec<(i128, BlockId)> },
    Ret(Option<(LTy, Opd)>),
    Unreachable,
}

/// Базовый блок.
#[derive(Clone, Debug)]
pub struct Block {
    pub label: String,
    pub ins: Vec<Inst>,
    pub term: Option<Term>,
}

/// Слот на стеке: инструкция `alloca` в начале функции.
#[derive(Clone, Debug)]
pub struct Alloca {
    pub dst: Opd,
    pub ty: LTy,
    pub align: u64,
}

/// Атрибуты параметра.
#[derive(Clone, Debug, Default)]
pub struct ParamAttrs {
    pub noalias: bool,
    pub sret: Option<LTy>,
    pub nonnull: bool,
    pub align: Option<u64>,
    pub deref: Option<u64>,
    pub readonly: bool,
}

/// Параметр функции.
#[derive(Clone, Debug)]
pub struct Param {
    pub ty: LTy,
    pub name: Opd,
    pub attrs: ParamAttrs,
}

/// Функция.
#[derive(Clone, Debug)]
pub struct Func {
    pub name: String,
    pub ret: LTy,
    pub params: Vec<Param>,
    pub allocas: Vec<Alloca>,
    pub blocks: Vec<Block>,
}

/// Определение структуры или enum программы.
#[derive(Clone, Debug)]
pub struct AdtDef {
    /// имя типа в тексте LLVM, например `S.Point.3`
    pub name: String,
    pub body: AdtBody,
}

#[derive(Clone, Debug)]
pub enum AdtBody {
    Struct(Vec<LTy>),
    /// `{ i32 }` или `{ i32, [words x i64] }`
    Enum { words: u64 },
}

/// Глобальное определение.
#[derive(Clone, Debug)]
pub enum Global {
    /// строковый литерал (`@str.N`)
    Str { name: String, bytes: Vec<u8> },
    /// статический массив (`@static.имя`), заполненный нулями
    Static { name: String, ty: LTy, align: u64 },
}

/// Точка входа: как `main` программы вызывается из `@main` рантайма.
#[derive(Clone, Debug)]
pub struct Entry {
    pub callee: String,
    /// `None` — `main` возвращает `()`; иначе ширина и знаковость целого результата
    pub ret: Option<(u32, bool)>,
}

/// Внешняя (C) функция: `declare ret @name(params)`.
#[derive(Clone, Debug)]
pub struct Extern {
    pub name: String,
    pub ret: LTy,
    pub params: Vec<LTy>,
}

/// Вся программа в виде TIR.
#[derive(Clone, Debug, Default)]
pub struct Module {
    pub externs: Vec<Extern>,
    pub adts: Vec<AdtDef>,
    pub globals: Vec<Global>,
    pub funcs: Vec<Func>,
    pub entry: Option<Entry>,
    pub cpu: String,
}
