//! Состояние компилятора: значения (`V`), переменные, блоки, состояние функции (`FnState`),
//! описания ADT, статистика и сам `Compiler`.
//!
//! `Compiler` — состояние фазы `typeck`: она проверяет программу и строит TIR (`tir::Module`).

use crate::prelude::*;

pub type R<T> = Result<T, String>;

pub type Bind = HashMap<String, Ty>;

/// Ошибка компиляции с позицией; сообщение может содержать служебные строки `= label:` / `= help:` / `= fix:` для красивого вывода.
pub fn err<T>(pos: Pos, msg: impl AsRef<str>) -> R<T> {
    Err(format!("{}:{}: error: {}", pos.line, pos.col, msg.as_ref()))
}

/// Значение времени компиляции/выполнения.
/// Скаляры — SSA-операнд; агрегаты — указатель на память, где значение лежит.
#[derive(Clone, Debug)]
pub struct V {
    pub op: Opd,
    pub ty: Ty,
    /// ширина регистра для целых
    pub bits: u32,
    /// знаковая ли трактовка регистра
    pub sg: bool,
    /// настоящий литерал: подстраивается под тип второго операнда
    pub lit: bool,
}

impl V {
    pub fn unit() -> V {
        V { op: Opd::Zero, ty: Ty::Unit, bits: 0, sg: false, lit: false }
    }
    pub fn never() -> V {
        V { op: Opd::Undef, ty: Ty::Never, bits: 0, sg: false, lit: false }
    }
    pub fn plain(op: Opd, ty: Ty) -> V {
        V { op, ty, bits: 0, sg: false, lit: false }
    }
    pub fn int(op: Opd, r: Rg, bits: u32) -> V {
        V { op, ty: Ty::Int(r.0, r.1), bits, sg: r.0 < 0, lit: false }
    }
    pub fn konst(v: i128) -> V {
        let mut x = V::int(Opd::Int(v), (v, v), fit(v, v));
        x.lit = true;
        x
    }
    pub fn is_const(&self) -> Option<i128> {
        if let Ty::Int(..) = self.ty {
            self.op.as_int()
        } else {
            None
        }
    }
}

/// Где хранится переменная: в памяти (`alloca`), в SSA-регистре или как ссылка-алиас на чужую память.
#[derive(Clone)]
pub enum Kind {
    Mem(Opd),
    Ssa(V),
    Alias(Opd, bool),
}

/// Переменная в области видимости функции.
#[derive(Clone)]
pub struct Var {
    pub name: String,
    pub kind: Kind,
    pub ty: Ty,
    pub mutable: bool,
    pub depth: usize,
}

/// Адресуемое место (lvalue) с путём доступа для проверки ссылок.
#[derive(Clone)]
pub struct Place {
    pub ptr: Opd,
    pub ty: Ty,
    pub mutable: bool,
    pub root: Option<usize>,
    pub path: Vec<String>,
    pub var: Option<usize>,
}

/// Контекст цикла для `break`/`continue`.
pub struct LoopCtx {
    pub brk: usize,
    pub cont: usize,
    pub broke: bool,
    pub depth: usize,
}

/// Состояние компиляции текущей функции: блоки, переменные, диапазоны, drop-флаги, контракты.
pub struct FnState {
    pub blocks: Vec<tir::Block>,
    pub cur: usize,
    pub allocas: Vec<tir::Alloca>,
    pub reg: u32,
    pub lblc: usize,
    pub scopes: Vec<HashMap<String, usize>>,
    pub vars: Vec<Var>,
    pub ranges: Rs,
    pub vec_flags: HashMap<usize, Opd>,
    pub moved_at: HashMap<usize, Pos>,
    pub vec_scopes: Vec<Vec<usize>>,
    pub ret: Ty,
    pub sret: Option<Opd>,
    pub loops: Vec<LoopCtx>,
    pub bind: Bind,
    pub fast: bool,
    pub is_main: bool,
    /// постусловия текущей функции и имя результата
    pub posts: Vec<Expr>,
    pub ret_name: String,
    pub fn_name: String,
    /// временная переменная результата последнего вызова (для связи с `let`)
    pub last_post: Option<usize>,
    /// решение последнего сравнения в cond(): Some(true/false), если доказано
    pub last_decision: Option<bool>,
    /// `var + const`-форма возвращаемого выражения (для постусловий)
    pub tail_lin: Option<(Option<usize>, i128)>,
    /// внутри вынесенного тела `par for`: (имя параметра hi, имя среза/Vec, чья длина является верхней границей)
    pub par_hi: Option<(String, String)>,
}

impl FnState {
    pub fn new() -> FnState {
        FnState {
            blocks: vec![tir::Block { label: "entry".into(), ins: vec![], term: None }],
            cur: 0,
            allocas: vec![],
            reg: 0,
            lblc: 0,
            scopes: vec![HashMap::new()],
            vars: vec![],
            ranges: Rs::default(),
            vec_flags: HashMap::new(),
            moved_at: HashMap::new(),
            vec_scopes: vec![vec![]],
            ret: Ty::Unit,
            sret: None,
            loops: vec![],
            bind: HashMap::new(),
            fast: false,
            is_main: false,
            posts: vec![],
            ret_name: "result".into(),
            fn_name: String::new(),
            last_post: None,
            last_decision: None,
            tail_lin: None,
            par_hi: None,
        }
    }
}

/// Структура (поля) или enum (варианты с полезной нагрузкой).
pub enum AdtKind {
    Struct(Vec<(String, Ty)>),
    Enum(Vec<(String, Vec<Ty>)>),
}

/// Раскладка зарегистрированной структуры или enum.
pub struct AdtInfo {
    pub kind: AdtKind,
    /// LLVM-тип: ссылка на определение в `tir::Module::adts`
    pub ll: LTy,
    pub size: u64,
    pub align: u64,
}

/// Экземпляр функции в очереди на компиляцию.
pub struct Inst {
    pub def: Rc<FnDef>,
    pub bind: Bind,
    pub ll: String,
}

/// Счётчики для `--stats`: что доказано, что проверяется во время выполнения.
#[derive(Default)]
pub struct Stats {
    pub idx_proven: u32,
    pub idx_checked: u32,
    pub range_proven: u32,
    pub range_checked: u32,
    pub div_checked: u32,
    pub contracts_proven: u32,
    pub contracts_checked: u32,
}

/// Одна оставшаяся проверка для `--audit`.
#[derive(Clone)]
pub struct AuditItem {
    pub pos: Pos,
    pub code: u32,
    pub what: String,
    pub fix: String,
    pub func: String,
}

/// Компилятор: таблицы объявлений, накопленный текст IR и состояние текущей функции.
pub struct Compiler {
    pub audit: Vec<AuditItem>,
    pub npar: usize,
    pub fns: HashMap<String, Rc<FnDef>>,
    pub structs: HashMap<String, Rc<StructDef>>,
    pub enums: HashMap<String, Rc<EnumDef>>,
    pub consts: HashMap<String, Rc<ConstDef>>,
    /// константы, вычисляемые прямо сейчас (для обнаружения циклов `const A = B; const B = A;`)
    pub const_stack: Vec<String>,
    pub statics: Vec<StaticDef>,
    pub aliases: HashMap<String, TypeExpr>,
    /// `type T = u16 where ...`: предикат (разбирается в интервал при раскрытии алиаса)
    pub alias_pred: HashMap<String, AliasDef>,
    /// получившийся интервал -> имя уточнённого типа (для сообщений «0 is not a Port»)
    pub refined: HashMap<Rg, AliasDef>,
    pub adts: HashMap<Ty, AdtInfo>,
    pub adt_progress: HashSet<Ty>,
    /// результат фазы: TIR-модуль, который заполняется по мере проверки функций
    pub module: tir::Module,
    pub nstr: usize,
    pub nadt: usize,
    pub instances: HashMap<(String, Vec<Ty>), String>,
    pub queue: VecDeque<Inst>,
    pub ninst: usize,
    pub f: FnState,
    pub stats: Stats,
}

/// Округляет `x` вверх до кратного `a`.
pub fn align_up(x: u64, a: u64) -> u64 {
    (x + a - 1) / a * a
}

/// Что известно о ссылке-аргументе: корень, путь и изменяемость (для проверки исключительности).
pub struct RefInfo {
    pub root: Option<usize>,
    pub path: Vec<String>,
    pub m: bool,
}
