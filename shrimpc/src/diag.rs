//! Красивый вывод ошибок.
//!
//! Компилятор по-прежнему возвращает ошибки строкой `L:C: error: сообщение`.
//! После первой строки могут идти служебные строки, которые разбирает этот модуль:
//!   `= label: текст`   подпись под основным подчёркиванием
//!   `= at L:C: текст`  дополнительная метка в другом месте (например, «moved here»)
//!   `= help: текст`    пояснение
//!   `= note: текст`    замечание
//!   `= fix: текст`     готовое исправление

use std::io::IsTerminal;

struct Style {
    on: bool,
}
impl Style {
    fn p(&self, code: &str, s: &str) -> String {
        if self.on {
            format!("\x1b[{}m{}\x1b[0m", code, s)
        } else {
            s.to_string()
        }
    }
    fn red(&self, s: &str) -> String {
        self.p("1;31", s)
    }
    fn blue(&self, s: &str) -> String {
        self.p("1;36", s)
    }
    fn dim(&self, s: &str) -> String {
        self.p("2", s)
    }
    fn green(&self, s: &str) -> String {
        self.p("1;32", s)
    }
    fn yellow(&self, s: &str) -> String {
        self.p("1;33", s)
    }
    fn bold(&self, s: &str) -> String {
        self.p("1", s)
    }
    fn badge(&self, s: &str) -> String {
        if self.on {
            format!("\x1b[1;97;41m {} \x1b[0m", s)
        } else {
            format!("[{}]", s)
        }
    }
    fn badge_check(&self, s: &str) -> String {
        if self.on {
            format!("\x1b[1;30;43m {} \x1b[0m", s)
        } else {
            format!("[{}]", s)
        }
    }
    fn tag(&self, s: &str) -> String {
        if self.on {
            format!("\x1b[33;48;5;236m {} \x1b[0m", s)
        } else {
            format!("({})", s)
        }
    }
}

#[cfg(windows)]
fn enable_vt() -> bool {
    extern "system" {
        fn GetStdHandle(n: u32) -> *mut core::ffi::c_void;
        fn GetConsoleMode(h: *mut core::ffi::c_void, m: *mut u32) -> i32;
        fn SetConsoleMode(h: *mut core::ffi::c_void, m: u32) -> i32;
    }
    unsafe {
        let h = GetStdHandle(-12i32 as u32); // STD_ERROR_HANDLE
        let mut m = 0u32;
        if GetConsoleMode(h, &mut m) == 0 {
            return false;
        }
        SetConsoleMode(h, m | 0x0004) != 0
    }
}
#[cfg(not(windows))]
fn enable_vt() -> bool {
    true
}

fn want_color() -> bool {
    if std::env::var_os("NO_COLOR").is_some() {
        return false;
    }
    if std::env::var_os("FORCE_COLOR").is_some() {
        enable_vt();
        return true;
    }
    std::io::stderr().is_terminal() && enable_vt()
}

struct Ann {
    line: usize,
    col: usize,
    len: usize,
    text: String,
    primary: bool,
}

/// Длина «слова» под курсором: идентификатор/число/путь, вызов до `)`, либо оператор.
fn span_len(line: &[char], col: usize) -> usize {
    let i = col.saturating_sub(1);
    if i >= line.len() {
        return 1;
    }
    let w = |c: char| c.is_alphanumeric() || c == '_';
    let c = line[i];
    if w(c) || c == '"' {
        if c == '"' {
            let mut j = i + 1;
            while j < line.len() && line[j] != '"' {
                j += 1;
            }
            return (j + 1).min(line.len()) - i;
        }
        let mut j = i;
        loop {
            while j < line.len() && (w(line[j]) || line[j] == '.' && j + 1 < line.len() && w(line[j + 1]) && !(line[j + 1] == '.')) {
                j += 1;
            }
            if j + 1 < line.len() && line[j] == ':' && line[j + 1] == ':' {
                j += 2;
                continue;
            }
            break;
        }
        if j < line.len() && (line[j] == '(' || line[j] == '[') {
            let (o, cl) = if line[j] == '(' { ('(', ')') } else { ('[', ']') };
            let mut d = 0;
            let mut k = j;
            while k < line.len() {
                if line[k] == o {
                    d += 1;
                } else if line[k] == cl {
                    d -= 1;
                    if d == 0 {
                        return k + 1 - i;
                    }
                }
                k += 1;
            }
        }
        return (j - i).max(1);
    }
    if c == '&' || c == '*' || c == '-' || c == '!' {
        // унарный префикс: захватываем и операнд, если он сразу следует
        let mut j = i + 1;
        if line[i] == '&' && line[j..].starts_with(&['m', 'u', 't', ' ']) {
            j += 4;
        }
        if j < line.len() && (w(line[j])) {
            return j - i + span_len(line, j + 1);
        }
    }
    // операторы из нескольких символов
    let mut j = i + 1;
    while j < line.len() && "+-*/%<>=!&|.".contains(line[j]) && "+-*/%<>=!&|.".contains(c) && j - i < 3 {
        j += 1;
    }
    j - i
}

/// Номер строки кодирует файл: file * 1_000_000 + строка (см. lexer::lex).
fn split_line(l: usize) -> (usize, usize) {
    (l / 1_000_000, l % 1_000_000)
}

/// `geo.vec.dot` → `geo::vec::dot` внутри `...` (имена элементов вложенных модулей).
fn unmangle(msg: &str) -> String {
    let mut out = String::new();
    let mut in_tick = false;
    let mut cur = String::new();
    for ch in msg.chars() {
        if ch == '`' {
            if in_tick {
                let dotted = cur.contains('.')
                    && cur.split('.').all(|p| !p.is_empty() && p.chars().next().map_or(false, |c| c.is_alphabetic() || c == '_') && p.chars().all(|c| c.is_alphanumeric() || c == '_'));
                out.push_str(&if dotted { cur.replace('.', "::") } else { cur.clone() });
                cur.clear();
            }
            in_tick = !in_tick;
            out.push('`');
        } else if in_tick {
            cur.push(ch);
        } else {
            out.push(ch);
        }
    }
    out.push_str(&cur);
    out
}

pub fn render(files: &[(String, String)], raw: &str) -> String {
    let raw = &unmangle(raw);
    let st = Style { on: want_color() };
    let mut lines = raw.lines();
    let first = lines.next().unwrap_or("");
    // "L:C: error: msg"
    let mut it = first.splitn(3, ':');
    let (l, c, rest) = (it.next(), it.next(), it.next());
    let (line_enc, col, msg) = match (l.and_then(|x| x.trim().parse::<usize>().ok()), c.and_then(|x| x.trim().parse::<usize>().ok()), rest) {
        (Some(l), Some(c), Some(r)) => (l, c, r.trim().strip_prefix("error:").or(r.trim().strip_prefix("check:")).unwrap_or(r.trim()).trim().to_string()),
        _ => return raw.to_string(),
    };

    let (fid, line) = split_line(line_enc);
    let (file, src) = match files.get(fid) {
        Some((f, s)) => (f.as_str(), s.as_str()),
        None => return raw.to_string(),
    };
    let src_lines: Vec<Vec<char>> = src.lines().map(|s| s.chars().collect()).collect();
    let get = |ln: usize| -> Vec<char> { src_lines.get(ln.wrapping_sub(1)).cloned().unwrap_or_default() };

    let mut label = String::new();
    let mut anns: Vec<Ann> = vec![];
    let mut tail: Vec<(String, String)> = vec![];
    for ex in lines {
        let ex = ex.trim_start();
        let ex = match ex.strip_prefix("= ") {
            Some(e) => e,
            None => continue,
        };
        if let Some(t) = ex.strip_prefix("label:") {
            label = t.trim().to_string();
        } else if let Some(t) = ex.strip_prefix("at ") {
            if let Some((pos, text)) = t.split_once(' ') {
                if let Some((l2, c2)) = pos.split_once(':') {
                    let (c2, forced) = match c2.split_once('+') {
                        Some((a, n)) => (a, n.parse::<usize>().ok()),
                        None => (c2, None),
                    };
                    if let (Ok(l2), Ok(c2)) = (l2.parse::<usize>(), c2.parse::<usize>()) {
                        let (f2, l2) = split_line(l2);
                        if f2 != fid {
                            continue;
                        }
                        let len = forced.unwrap_or_else(|| span_len(&get(l2), c2));
                        anns.push(Ann { line: l2, col: c2, len, text: text.trim().to_string(), primary: false });
                    }
                }
            }
        } else if let Some((k, t)) = ex.split_once(':') {
            tail.push((k.trim().to_string(), t.trim().to_string()));
        }
    }
    let plen = span_len(&get(line), col);
    anns.push(Ann { line, col, len: plen, text: label, primary: true });
    anns.sort_by_key(|a| (a.line, a.col));

    let ptext: String = get(line).iter().skip(col.saturating_sub(1)).take(plen).collect();
    let badge_txt: String = if ptext.chars().count() > 28 { ptext.chars().take(27).collect::<String>() + "…" } else { ptext };

    let is_check = first.splitn(3, ':').nth(2).map_or(false, |r| r.trim().starts_with("check:"));
    let mut out = String::new();
    // заголовок
    let loc = format!("{}:{}:{}", file, line, col);
    let head_plain = format!("{} {}", badge_txt.chars().count() + 2, msg.chars().count());
    let _ = head_plain;
    let used = badge_txt.chars().count() + 2 + 1 + msg.chars().count() + 1 + 1 + loc.chars().count() + 1;
    let fill = if used < 78 { 78 - used } else { 2 };
    out.push_str(&format!(
        "{} {} {} {} {}\n",
        if is_check { st.badge_check(&badge_txt) } else { st.badge(&badge_txt) },
        st.bold(&msg),
        st.dim(&"─".repeat(fill)),
        st.dim(&loc),
        ""
    ));
    out.push('\n');

    let maxln = anns.iter().map(|a| a.line).max().unwrap_or(line);
    let gw = maxln.to_string().len().max(2);
    let gutter = |n: Option<usize>| -> String {
        match n {
            Some(n) => format!("  {}  {} ", st.dim(&format!("{:>w$}", n, w = gw)), st.dim("│")),
            None => format!("  {}  {} ", " ".repeat(gw), st.dim("│")),
        }
    };

    let mut i = 0;
    let mut prev_line: Option<usize> = None;
    while i < anns.len() {
        let ln = anns[i].line;
        let mut group: Vec<&Ann> = vec![];
        while i < anns.len() && anns[i].line == ln {
            group.push(&anns[i]);
            i += 1;
        }
        if let Some(p) = prev_line {
            if ln > p + 1 {
                out.push_str(&format!("  {}  {}\n", " ".repeat(gw), st.dim("⋮")));
            }
        }
        prev_line = Some(ln);
        let text = get(ln);
        // подсветка исходной строки: подчёркнутые куски цветные
        let mut colored = String::new();
        let mut pos = 0;
        for a in &group {
            let s = a.col.saturating_sub(1).min(text.len());
            let e = (s + a.len).min(text.len());
            if s < pos {
                continue;
            }
            colored.push_str(&text[pos..s].iter().collect::<String>());
            let seg: String = text[s..e].iter().collect();
            colored.push_str(&if a.primary { st.red(&seg) } else { st.blue(&seg) });
            pos = e;
        }
        colored.push_str(&text[pos.min(text.len())..].iter().collect::<String>());
        out.push_str(&format!("{}{}\n", gutter(Some(ln)), colored));

        // линия подчёркиваний
        let mut under = String::new();
        let mut at = 0usize; // текущая колонка (0-based)
        for a in &group {
            let s = a.col.saturating_sub(1);
            if s < at {
                continue;
            }
            under.push_str(&" ".repeat(s - at));
            let bar = "─".repeat(a.len.max(1));
            under.push_str(&if a.primary { st.red(&bar) } else { st.blue(&bar) });
            at = s + a.len.max(1);
        }
        out.push_str(&format!("{}{}\n", gutter(None), under));
        // подписи: самую правую рисуем первой строкой, остальные — ниже с коннекторами
        let labelled: Vec<&&Ann> = group.iter().filter(|a| !a.text.is_empty()).collect();
        for (k, a) in labelled.iter().enumerate().rev() {
            let mut l = String::new();
            let mut at = 0usize;
            // вертикальные хвосты левых подписей
            for b in labelled.iter().take(k) {
                let s = b.col.saturating_sub(1);
                if s >= at {
                    l.push_str(&" ".repeat(s - at));
                    l.push_str(&if b.primary { st.red("│") } else { st.blue("│") });
                    at = s + 1;
                }
            }
            let s = a.col.saturating_sub(1);
            if s >= at {
                l.push_str(&" ".repeat(s - at));
            }
            let conn = if a.primary { st.red("╰──") } else { st.blue("╰──") };
            l.push_str(&format!("{} {}", conn, if a.primary { st.red(&a.text) } else { st.blue(&a.text) }));
            out.push_str(&format!("{}{}\n", gutter(None), l));
        }
    }
    out.push('\n');
    for (k, t) in &tail {
        let tag = match k.as_str() {
            "fix" => st.green("fix "),
            "help" => st.green("help"),
            "note" => st.yellow("note"),
            o => st.dim(o),
        };
        out.push_str(&format!("  {} {}\n", tag, t));
    }
    let _ = st.tag("");
    out
}
