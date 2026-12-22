// Типы Shrimp. Целые числа — это *интервальные типы*: int<lo, hi>.
// i32 == int<-2147483648, 2147483647>, u8 == int<0, 255> и т.д.
pub type Rg = (i128, i128);

/// Тип Shrimp. Целые — интервальные типы `Int(lo, hi)`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Ty {
    Int(i128, i128),
    Bool,
    F64,
    Unit,
    Never,
    Array(Box<Ty>, u64),
    Adt(String, Vec<Ty>),
    Ref(Box<Ty>, bool),
    Slice(Box<Ty>), // [T], только за ссылкой: (ptr, len)
    Vec(Box<Ty>),   // Vec<T>: {ptr, len, cap}, владеющий буфер в куче
    Const(i128), // значение const-generic параметра
}

pub const I64: Ty = Ty::Int(-(1 << 63), (1 << 63) - 1);
pub const U64: Ty = Ty::Int(0, (1i128 << 64) - 1);

impl Ty {
    /// Хранится ли значение в памяти (массив, структура/enum, Vec), а не в регистре.
    pub fn is_agg(&self) -> bool {
        matches!(self, Ty::Array(..) | Ty::Adt(..) | Ty::Vec(..))
    }
    /// Диапазон значений для целого типа.
    pub fn range(&self) -> Option<Rg> {
        if let Ty::Int(l, h) = self {
            Some((*l, *h))
        } else {
            None
        }
    }
    /// Имя типа для сообщений об ошибках.
    pub fn name(&self) -> String {
        match self {
            Ty::Int(l, h) => {
                for (n, a, b) in canon_list() {
                    if *l == a && *h == b {
                        return n.to_string();
                    }
                }
                format!("int<{}, {}>", l, h)
            }
            Ty::Bool => "bool".into(),
            Ty::F64 => "f64".into(),
            Ty::Unit => "()".into(),
            Ty::Never => "!".into(),
            Ty::Array(t, n) => format!("[{}; {}]", t.name(), n),
            Ty::Adt(n, a) => {
                if a.is_empty() {
                    n.clone()
                } else {
                    format!("{}<{}>", n, a.iter().map(|t| t.name()).collect::<Vec<_>>().join(", "))
                }
            }
            Ty::Ref(t, m) => format!("&{}{}", if *m { "mut " } else { "" }, t.name()),
            Ty::Slice(t) => format!("[{}]", t.name()),
            Ty::Vec(t) => format!("Vec<{}>", t.name()),
            Ty::Const(v) => v.to_string(),
        }
    }
    // имя для LLVM-идентификаторов
}

/// Канонические целые типы: `i8…u64`.
pub fn canon_list() -> [(&'static str, i128, i128); 8] {
    [
        ("i8", -128, 127),
        ("i16", -32768, 32767),
        ("i32", -(1 << 31), (1 << 31) - 1),
        ("i64", -(1 << 63), (1 << 63) - 1),
        ("u8", 0, 255),
        ("u16", 0, 65535),
        ("u32", 0, (1 << 32) - 1),
        ("u64", 0, (1i128 << 64) - 1),
    ]
}

/// Примитивный тип по имени (`i32`, `bool`, `f64`…).
pub fn prim_ty(name: &str) -> Option<Ty> {
    for (n, a, b) in canon_list() {
        if n == name {
            return Some(Ty::Int(a, b));
        }
    }
    match name {
        "usize" => Some(U64),
        "isize" | "int" => Some(I64),
        "bool" => Some(Ty::Bool),
        "f64" => Some(Ty::F64),
        _ => None,
    }
}

/// Минимальная ширина регистра, в которой помещается диапазон (знаковая или беззнаковая трактовка по lo).
pub fn fit(lo: i128, hi: i128) -> u32 {
    if lo >= 0 {
        for w in [8u32, 16, 32, 64] {
            if hi < (1i128 << w) {
                return w;
            }
        }
        128
    } else {
        for w in [8u32, 16, 32, 64] {
            let m = 1i128 << (w - 1);
            if lo >= -m && hi < m {
                return w;
            }
        }
        128
    }
}

/// Ширина при знаковой трактовке (для sdiv/srem и т.п.)
pub fn fit_signed(lo: i128, hi: i128) -> u32 {
    for w in [8u32, 16, 32, 64] {
        let m = 1i128 << (w - 1);
        if lo >= -m && hi < m {
            return w;
        }
    }
    128
}

/// Полный диапазон целого заданной ширины.
pub fn bits_full(bits: u32, signed: bool) -> Rg {
    if bits >= 128 {
        return (i128::MIN, i128::MAX);
    }
    if signed {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    } else {
        (0, (1i128 << bits) - 1)
    }
}

/// Контейнерный тип i32/u32/i64/u64 для выведения типа `let mut`.
pub fn canon32(lo: i128, hi: i128) -> Result<Ty, String> {
    for (a, b) in [(-(1i128 << 31), (1i128 << 31) - 1), (0, (1i128 << 32) - 1), (-(1i128 << 63), (1i128 << 63) - 1), (0, (1i128 << 64) - 1)] {
        if lo >= a && hi <= b {
            return Ok(Ty::Int(a, b));
        }
    }
    Err(format!("value range [{}, {}] does not fit into 64 bits", lo, hi))
}

/// Контейнер по ширине регистра и знаковости.
pub fn hull(a: Rg, b: Rg) -> Rg {
    (a.0.min(b.0), a.1.max(b.1))
}
/// Пересечение интервалов (`None`, если пусто).
pub fn inter(a: Rg, b: Rg) -> Option<Rg> {
    let l = a.0.max(b.0);
    let h = a.1.min(b.1);
    if l <= h {
        Some((l, h))
    } else {
        None
    }
}
/// `a` целиком внутри `b`.
pub fn subset(a: Rg, b: Rg) -> bool {
    a.0 >= b.0 && a.1 <= b.1
}

/// Содержит ли тип кучу/срез (такие типы нельзя класть внутрь агрегатов).
pub fn has_heap(t: &Ty) -> bool {
    match t {
        Ty::Vec(_) | Ty::Slice(_) | Ty::Ref(..) => true,
        Ty::Array(e, _) => has_heap(e),
        _ => false,
    }
}
