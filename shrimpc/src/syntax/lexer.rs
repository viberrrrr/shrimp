//! Лексер языка Shrimp: текст -> токены с позициями.

/// Токен: идентификатор/ключевое слово, числа, строка, символ-оператор, конец.
#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Id(String),
    Int(i128),
    Flt(f64),
    Str(String),
    Sym(&'static str),
    Eof,
}

/// Токен с позицией (номер файла закодирован в номере строки).
#[derive(Clone, Debug)]
pub struct Token {
    pub t: Tok,
    pub line: u32,
    pub col: u32,
    pub start: usize,
}

const SYMS: &[&str] = &[
    "..=", "+%=", "-%=", "*%=", "<<=", "..", "::", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "+%", "-%",
    "*%", "<<", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "+", "-", "*", "/", "%", "&", "|", "^", "!", "<",
    ">", "=", "(", ")", "{", "}", "[", "]", ",", ";", ":", ".", "@",
];

/// `file` кодируется в номер строки (file * 1_000_000 + строка): так `Pos` остаётся маленьким,
/// а diag.rs знает, в каком файле искать сниппет.
pub fn lex(src: &str, file: u32) -> Result<Vec<Token>, String> {
    let b = src.as_bytes();
    let mut i = 0usize;
    let (mut line, mut col) = (file * 1_000_000 + 1, 1u32);
    let mut out = Vec::new();
    macro_rules! adv {
        () => {{
            if b[i] == b'\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
            i += 1;
        }};
    }
    while i < b.len() {
        let c = b[i];
        if c.is_ascii_whitespace() {
            adv!();
            continue;
        }
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' {
                adv!();
            }
            continue;
        }
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
            adv!();
            adv!();
            while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                adv!();
            }
            if i + 1 >= b.len() {
                return Err(format!("{}:{}: error: unterminated comment", line, col));
            }
            adv!();
            adv!();
            continue;
        }
        let (sl, sc, ss) = (line, col, i);
        if c.is_ascii_alphabetic() || c == b'_' {
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                adv!();
            }
            out.push(Token { t: Tok::Id(src[ss..i].to_string()), line: sl, col: sc, start: ss });
            continue;
        }
        if c.is_ascii_digit() {
            if c == b'0' && i + 1 < b.len() && (b[i + 1] == b'x' || b[i + 1] == b'X') {
                adv!();
                adv!();
                let s0 = i;
                while i < b.len() && (b[i].is_ascii_hexdigit() || b[i] == b'_') {
                    adv!();
                }
                let txt: String = src[s0..i].chars().filter(|&c| c != '_').collect();
                let v = i128::from_str_radix(&txt, 16).map_err(|_| format!("{}:{}: error: bad hex literal", sl, sc))?;
                out.push(Token { t: Tok::Int(v), line: sl, col: sc, start: ss });
                continue;
            }
            while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'_') {
                adv!();
            }
            let mut is_float = false;
            if i + 1 < b.len() && b[i] == b'.' && b[i + 1].is_ascii_digit() {
                is_float = true;
                adv!();
                while i < b.len() && (b[i].is_ascii_digit() || b[i] == b'_') {
                    adv!();
                }
            }
            if i < b.len() && (b[i] == b'e' || b[i] == b'E') {
                let mut j = i + 1;
                if j < b.len() && (b[j] == b'+' || b[j] == b'-') {
                    j += 1;
                }
                if j < b.len() && b[j].is_ascii_digit() {
                    is_float = true;
                    while i < j {
                        adv!();
                    }
                    while i < b.len() && b[i].is_ascii_digit() {
                        adv!();
                    }
                }
            }
            let txt: String = src[ss..i].chars().filter(|&c| c != '_').collect();
            if is_float {
                let v: f64 = txt.parse().map_err(|_| format!("{}:{}: error: bad float literal", sl, sc))?;
                out.push(Token { t: Tok::Flt(v), line: sl, col: sc, start: ss });
            } else {
                let v: i128 = txt.parse().map_err(|_| format!("{}:{}: error: integer literal too large", sl, sc))?;
                out.push(Token { t: Tok::Int(v), line: sl, col: sc, start: ss });
            }
            continue;
        }
        if c == b'"' {
            adv!();
            let mut s = String::new();
            loop {
                if i >= b.len() {
                    return Err(format!("{}:{}: error: unterminated string", sl, sc));
                }
                let ch = b[i];
                if ch == b'"' {
                    adv!();
                    break;
                }
                if ch == b'\\' && i + 1 < b.len() {
                    adv!();
                    let e = b[i];
                    s.push(match e {
                        b'n' => '\n',
                        b't' => '\t',
                        b'\\' => '\\',
                        b'"' => '"',
                        _ => return Err(format!("{}:{}: error: bad escape", line, col)),
                    });
                    adv!();
                    continue;
                }
                // UTF-8 safe: copy full char
                let chs = src[i..].chars().next().unwrap();
                s.push(chs);
                for _ in 0..chs.len_utf8() {
                    adv!();
                }
            }
            out.push(Token { t: Tok::Str(s), line: sl, col: sc, start: ss });
            continue;
        }
        let mut matched = None;
        for s in SYMS {
            if src[i..].starts_with(s) {
                matched = Some(*s);
                break;
            }
        }
        match matched {
            Some(s) => {
                for _ in 0..s.len() {
                    adv!();
                }
                out.push(Token { t: Tok::Sym(s), line: sl, col: sc, start: ss });
            }
            None => return Err(format!("{}:{}: error: unexpected character '{}'", sl, sc, c as char)),
        }
    }
    out.push(Token { t: Tok::Eof, line, col, start: src.len() });
    Ok(out)
}
