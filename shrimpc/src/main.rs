//! `shrimpc` — компилятор языка Shrimp: исходник -> TIR -> LLVM IR -> `opt` -> `llc` -> исполняемый файл.
//!
//! Конвейер:
//! 1. `syntax` — лексер, парсер, раскрытие модулей;
//! 2. `sema` + `typeck` — проверка типов/диапазонов/контрактов, результат — `tir::Module`
//! 3. `codegen` — печать TIR в текстовый LLVM IR
//! 4. внешние инструменты: `opt -O3`, `llc`, а компоновку делает `rustc` вместе с рантаймом `rt.rs`.
//!
//! `diag` печатает ошибки в красивом виде.

mod codegen;
mod diag;
mod prelude;
mod sema;
mod syntax;
mod tir;
mod typeck;

use std::path::{Path, PathBuf};
use std::process::Command;

const RT_SRC: &str = include_str!("runtime/rt.rs");

/// Запускает программу и возвращает её вывод; при ошибке — текст stdout+stderr.
fn run_capture(cmd: &mut Command) -> Result<String, String> {
    let out = cmd.output().map_err(|e| format!("failed to run {:?}: {}", cmd.get_program(), e))?;
    if !out.status.success() {
        return Err(format!(
            "{:?} failed:\n{}{}",
            cmd.get_program(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr))
}

/// Каталог с `opt`/`llc`: `SHRIMP_LLVM_BIN` или `llvm-tools` из rustup.
fn llvm_bin() -> Result<PathBuf, String> {
    if let Ok(p) = std::env::var("SHRIMP_LLVM_BIN") {
        return Ok(PathBuf::from(p));
    }
    let sysroot = run_capture(Command::new("rustc").arg("--print").arg("sysroot"))?;
    let vv = run_capture(Command::new("rustc").arg("-vV"))?;
    let host = vv.lines().find_map(|l| l.strip_prefix("host: ")).ok_or("cannot determine rustc host")?.trim().to_string();
    let p = Path::new(sysroot.trim()).join("lib").join("rustlib").join(host).join("bin");
    if !p.join(if cfg!(windows) { "llc.exe" } else { "llc" }).exists() {
        return Err("llc not found: run `rustup component add llvm-tools` (or set SHRIMP_LLVM_BIN)".into());
    }
    Ok(p)
}

/// Путь к исполняемому файлу утилиты с учётом `.exe` на Windows.
fn exe(p: &Path, name: &str) -> PathBuf {
    p.join(if cfg!(windows) { format!("{}.exe", name) } else { name.to_string() })
}

/// Берёт `target datalayout`/`triple` у `rustc`, чтобы IR соответствовал целевой платформе.
fn header(work: &Path) -> Result<String, String> {
    let empty = work.join("empty.rs");
    std::fs::write(&empty, "#![no_std]\n").map_err(|e| e.to_string())?;
    let ll = work.join("empty.ll");
    run_capture(Command::new("rustc").args(["--crate-type=lib", "--emit=llvm-ir", "-o"]).arg(&ll).arg(&empty))?;
    let txt = std::fs::read_to_string(&ll).map_err(|e| e.to_string())?;
    let mut h = String::new();
    for l in txt.lines() {
        if l.starts_with("target datalayout") || l.starts_with("target triple") {
            h.push_str(l);
            h.push('\n');
        }
    }
    Ok(h)
}

/// Каталог стандартной библиотеки (в нём лежит `mod.shr`): `SHRIMP_STD`, затем `std/` рядом с исполняемым
/// файлом или в одном из его родительских каталогов (так находится `std/` в репозитории), затем `./std`.
fn find_std() -> Option<PathBuf> {
    if let Ok(d) = std::env::var("SHRIMP_STD") {
        let p = PathBuf::from(d);
        if p.join("mod.shr").is_file() {
            return Some(p);
        }
    }
    if let Ok(exe) = std::env::current_exe() {
        let mut cur = exe.parent().map(|p| p.to_path_buf());
        for _ in 0..6 {
            match cur {
                Some(d) => {
                    if d.join("std").join("mod.shr").is_file() {
                        return Some(d.join("std"));
                    }
                    cur = d.parent().map(|p| p.to_path_buf());
                }
                None => break,
            }
        }
    }
    let p = PathBuf::from("std");
    if p.join("mod.shr").is_file() {
        return Some(p);
    }
    None
}

/// Если какая-нибудь часть программы обращается к `std::`, подключает стандартную библиотеку как модуль `std` корня.
fn inject_std(prog: &mut syntax::ast::Program, files: &std::cell::RefCell<Vec<(String, String)>>) -> Result<(), String> {
    if prog.mods.iter().any(|m| m.name == "std") || !files.borrow().iter().any(|(_, t)| t.contains("std::")) {
        return Ok(());
    }
    let dir = find_std().ok_or("error: the standard library is used (`std::`), but its directory was not found\n= fix: set SHRIMP_STD to the folder that contains std/mod.shr")?;
    let path = dir.join("mod.shr");
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {}", path.display(), e))?;
    let id = {
        let mut f = files.borrow_mut();
        f.push((path.display().to_string(), text.clone()));
        (f.len() - 1) as u32
    };
    let mut inner = syntax::parser::parse(syntax::lexer::lex(&text, id)?)?;
    load_modules(&mut inner, &dir, true, files)?;
    prog.mods.push(syntax::ast::ModDef { name: "std".into(), prog: inner, public: true, external: false, pos: Default::default() });
    Ok(())
}

/// `mod foo;` → читает `foo.shr` или `foo/mod.shr` рядом с файлом-родителем.
/// Файл `a.shr` ищет свои подмодули в `a/`, корневой файл и `mod.shr` — рядом с собой.
fn load_modules(
    prog: &mut syntax::ast::Program,
    dir: &Path,
    owns_dir: bool,
    files: &std::cell::RefCell<Vec<(String, String)>>,
) -> Result<(), String> {
    let _ = owns_dir;
    for md in prog.mods.iter_mut() {
        if md.external {
            let a = dir.join(format!("{}.shr", md.name));
            let b = dir.join(&md.name).join("mod.shr");
            let (path, sub) = if a.is_file() {
                (a, dir.join(&md.name))
            } else if b.is_file() {
                (b, dir.join(&md.name))
            } else {
                return Err(format!(
                    "{}:{}: error: file for module `{}` not found\n= label: module declared here\n= help: looked for `{}` and `{}`\n= fix: create `{}`",
                    md.pos.line,
                    md.pos.col,
                    md.name,
                    a.display(),
                    b.display(),
                    a.display()
                ));
            };
            let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {}", path.display(), e))?;
            let id = {
                let mut f = files.borrow_mut();
                f.push((path.display().to_string(), text.clone()));
                (f.len() - 1) as u32
            };
            let toks = syntax::lexer::lex(&text, id)?;
            md.prog = syntax::parser::parse(toks)?;
            md.external = false;
            load_modules(&mut md.prog, &sub, false, files)?;
        } else {
            load_modules(&mut md.prog, &dir.join(&md.name), false, files)?;
        }
    }
    Ok(())
}

/// Служебный режим `--dump-types` (сверка `selfhost/types.shr`): таблица типов после `resolve`, `consteval` и раскладки.
fn dump_types_of(prog: syntax::ast::Program) -> String {
    use std::collections::HashMap;
    use std::fmt::Write;
    use syntax::ast::TypeExpr;
    let mut c = match typeck::ctx::Compiler::new(prog, "generic".into()) {
        Ok(c) => c,
        Err(e) => return format!("ERR {}\n", e),
    };
    let mut out = String::new();
    let none = HashMap::new();
    let mut cnames: Vec<String> = c.consts.keys().cloned().collect();
    cnames.sort();
    // A: каждая целая константа отдельно, без проверки диапазона
    for n in &cnames {
        let k = c.consts[n].clone();
        if let Ok(sema::types::Ty::Int(..)) = c.resolve(&k.ty, &none, false) {
            c.const_stack = vec![n.clone()];
            let r = c.ceval(&k.val, &none);
            c.const_stack.clear();
            match r {
                Ok(v) => { let _ = writeln!(out, "eval {} = {}", n, v); }
                Err(e) => { let _ = writeln!(out, "eval {} = ERR {}", n, e); }
            }
        }
    }
    macro_rules! tr {
        ($e:expr) => {
            match $e {
                Ok(v) => v,
                Err(e) => {
                    let _ = writeln!(out, "ERR {}", e);
                    return out;
                }
            }
        };
    }
    tr!(c.check_consts());
    for n in &cnames {
        let k = c.consts[n].clone();
        let t = tr!(c.resolve(&k.ty, &none, false));
        if let sema::types::Ty::Int(..) = t {
            c.const_stack = vec![n.clone()];
            let v = tr!(c.ceval(&k.val, &none));
            c.const_stack.clear();
            let _ = writeln!(out, "const {}: {} = {}", n, t.name(), v);
        } else {
            let _ = writeln!(out, "const {}: {}", n, t.name());
        }
    }
    let mut anames: Vec<String> = c.aliases.keys().cloned().collect();
    anames.sort();
    for n in &anames {
        let t = tr!(c.resolve(&TypeExpr::Name(n.clone(), vec![], Default::default()), &none, false));
        let _ = writeln!(out, "alias {} = {}", n, t.name());
    }
    let mut fnames: Vec<String> = c.fns.keys().cloned().collect();
    fnames.sort();
    for n in &fnames {
        let f = c.fns[n].clone();
        if !f.generics.is_empty() {
            continue;
        }
        let (ps, r) = tr!(c.fn_sig(&f, &none));
        let _ = writeln!(out, "fn {}({}) -> {}", n, ps.iter().map(|t| t.name()).collect::<Vec<_>>().join(", "), r.name());
    }
    let mut snames: Vec<String> = c.structs.keys().cloned().collect();
    snames.extend(c.enums.keys().cloned());
    snames.sort();
    for n in &snames {
        let ngen = c.structs.get(n).map(|s| s.generics.len()).or_else(|| c.enums.get(n).map(|e| e.generics.len())).unwrap_or(0);
        if ngen != 0 {
            continue;
        }
        let t = tr!(c.resolve(&TypeExpr::Name(n.clone(), vec![], Default::default()), &none, false));
        let (sz, al) = c.size_align(&t);
        let _ = writeln!(out, "adt {} size={} align={}", n, sz, al);
        match &c.adts[&t].kind {
            typeck::ctx::AdtKind::Struct(fs) => {
                for (f, ft) in fs {
                    let _ = writeln!(out, "  field {}: {}", f, ft.name());
                }
            }
            typeck::ctx::AdtKind::Enum(vs) => {
                for (v, ts) in vs {
                    let _ = writeln!(out, "  variant {}({})", v, ts.iter().map(|t| t.name()).collect::<Vec<_>>().join(", "));
                }
            }
        }
    }
    fn lty(t: &tir::LTy, m: &tir::Module) -> String {
        use tir::LTy::*;
        match t {
            Void => "void".into(),
            I(w) => format!("i{}", w),
            Ptr => "ptr".into(),
            F64 => "double".into(),
            Unit => "{}".into(),
            VecHdr => "{ ptr, i64, i64 }".into(),
            Array(e, n) => format!("[{} x {}]", n, lty(e, m)),
            Struct(fs) if fs.is_empty() => "{}".into(),
            Struct(fs) => format!("{{ {} }}", fs.iter().map(|f| lty(f, m)).collect::<Vec<_>>().join(", ")),
            Adt(i) => format!("%\"{}\"", m.adts[*i as usize].name),
        }
    }
    for a in &c.module.adts {
        match &a.body {
            tir::AdtBody::Struct(fs) => {
                let _ = writeln!(out, "llvm %\"{}\" = type {{ {} }}", a.name, fs.iter().map(|t| lty(t, &c.module)).collect::<Vec<_>>().join(", "));
            }
            tir::AdtBody::Enum { words: 0 } => {
                let _ = writeln!(out, "llvm %\"{}\" = type {{ i32 }}", a.name);
            }
            tir::AdtBody::Enum { words } => {
                let _ = writeln!(out, "llvm %\"{}\" = type {{ i32, [{} x i64] }}", a.name, words);
            }
        }
    }
    let mut rf: Vec<_> = c.refined.iter().collect();
    rf.sort_by_key(|(r, _)| **r);
    for (r, a) in rf {
        let _ = writeln!(out, "refined [{}, {}] = {} @{}:{}+{}", r.0, r.1, a.name, a.pred_pos.line, a.pred_pos.col, a.pred_len);
    }
    out
}

/// `--audit`: каждая проверка, которая осталась в программе, и что с ней сделать.
fn print_audit(files: &[(String, String)], comp: &typeck::ctx::Compiler) {
    let mut items = comp.audit.clone();
    items.sort_by_key(|a| (a.pos.line, a.pos.col, a.code));
    let kind = |c: u32| match c {
        1 => "range / overflow",
        2 => "bounds",
        3 => "division by zero",
        4 => "assert",
        6 => "precondition",
        7 => "postcondition",
        _ => "check",
    };
    for a in &items {
        let raw = format!(
            "{}:{}: check: {}\n= label: runtime check stays here ({}, trap {})\n= note: in `{}`\n= fix: {}",
            a.pos.line, a.pos.col, a.what, kind(a.code), a.code, if a.func.is_empty() { "?" } else { &a.func }, a.fix
        );
        eprintln!("{}", diag::render(files, &raw));
    }
    let s = &comp.stats;
    let proven = s.idx_proven + s.range_proven + s.contracts_proven;
    eprintln!(
        "audit: {} runtime check(s) remain in the compiled code, {} proven away at compile time",
        items.len(),
        proven
    );
    eprintln!("(LLVM may still remove some remaining checks; the audit lists what Shrimp itself could not prove.)");
}

/// Точка входа: запускает `real_main` и печатает ошибку с кодом возврата 1.
fn main() {
    if let Err(e) = real_main() {
        eprintln!("{}", e);
        std::process::exit(1);
    }
}

/// Разбор аргументов командной строки и конвейер: разбор -> модули -> кодогенерация -> `opt` -> `llc` -> линковка.
fn real_main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut input = None;
    let mut output = None;
    let (mut emit_ll, mut emit_opt, mut run, mut stats, mut opt_level) = (false, false, false, false, "3".to_string());
    let mut audit = false;
    let mut dump_tokens = false;
    let mut dump_ast = false;
    let mut dump_flat = false;
    let mut dump_types = false;
    let mut link_args: Vec<String> = vec![];
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" => {
                i += 1;
                output = Some(args.get(i).ok_or("-o needs a path")?.clone());
            }
            "--emit-ll" => emit_ll = true,
            "--emit-opt-ll" => emit_opt = true,
            "--run" => run = true,
            "--stats" => stats = true,
            "--audit" => audit = true,
            "--dump-tokens" => dump_tokens = true,
            "--dump-ast" => dump_ast = true,
            "--dump-flat" => dump_flat = true,
            "--dump-types" => dump_types = true,
            "-l" | "-L" => {
                let flag = args[i].clone();
                i += 1;
                link_args.push(flag);
                link_args.push(args.get(i).ok_or("-l/-L need an argument")?.clone());
            }
            "-O0" | "-O1" | "-O2" | "-O3" => opt_level = args[i][2..].to_string(),
            "-h" | "--help" => {
                println!("usage: shrimpc <file.shr> [-o out] [--run] [--emit-ll] [--emit-opt-ll] [--stats] [--audit] [-l lib] [-L dir] [-O0..-O3]");
                return Ok(());
            }
            a if a.starts_with('-') => return Err(format!("unknown option {}", a)),
            a => input = Some(a.to_string()),
        }
        i += 1;
    }
    let input = input.ok_or("no input file (try --help)")?;
    let src = std::fs::read_to_string(&input).map_err(|e| format!("{}: {}", input, e))?;
    if dump_ast {
        // служебный режим для сверки самохост-парсера (`selfhost/parser.shr`), формат — `syntax/dump.rs`
        let toks = match syntax::lexer::lex(&src, 0) {
            Ok(t) => t,
            Err(e) => {
                let mut it = e.split(':');
                println!("ERR {}:{}", it.next().unwrap_or("0"), it.next().unwrap_or("0"));
                return Ok(());
            }
        };
        match syntax::parser::parse(toks) {
            Ok(p) => print!("{}", syntax::dump::dump(&p)),
            Err(e) => println!("ERR {}", e.split(" (found ").next().unwrap_or("")),
        }
        return Ok(());
    }
    if dump_flat || dump_types {
        // служебный режим для сверки самохост-модулей (`selfhost/modules.shr`): плоская программа после `resolve`
        let files = std::cell::RefCell::new(vec![(input.clone(), src.clone())]);
        let fail = |e: String| {
            let first = e.split(" (found ").next().unwrap_or("").to_string();
            let lexer_msgs = ["unterminated comment", "bad hex literal", "bad float literal", "integer literal too large", "unterminated string", "bad escape", "unexpected character"];
            if lexer_msgs.iter().any(|m| e.contains(&format!("error: {}", m))) {
                let mut it = e.split(':');
                println!("ERR {}:{}", it.next().unwrap_or("0"), it.next().unwrap_or("0"));
            } else {
                println!("ERR {}", first);
            }
        };
        let toks = match syntax::lexer::lex(&src, 0) {
            Ok(t) => t,
            Err(e) => return Ok(fail(e)),
        };
        let mut prog = match syntax::parser::parse(toks) {
            Ok(p) => p,
            Err(e) => return Ok(fail(e)),
        };
        let root_dir = Path::new(&input).parent().map(|p| p.to_path_buf()).unwrap_or_default();
        if let Err(e) = load_modules(&mut prog, &root_dir, true, &files) {
            return Ok(fail(e));
        }
        let prog = match syntax::modules::resolve(prog) {
            Ok(p) => p,
            Err(e) => return Ok(fail(e)),
        };
        if dump_flat {
            print!("{}", syntax::dump::dump(&prog));
        } else {
            print!("{}", dump_types_of(prog));
        }
        return Ok(());
    }
    if dump_tokens {
        // служебный режим для сверки самохост-лексера (`selfhost/`): `ВИД строка столбец смещение текст`
        use syntax::lexer::Tok;
        let toks = match syntax::lexer::lex(&src, 0) {
            Ok(t) => t,
            Err(e) => {
                let mut it = e.split(':');
                println!("ERR {} {}", it.next().unwrap_or("0"), it.next().unwrap_or("0"));
                return Ok(());
            }
        };
        for t in toks {
            let (k, txt) = match &t.t {
                Tok::Id(s) => ("ID", s.clone()),
                Tok::Int(v) => ("INT", v.to_string()),
                Tok::Flt(v) => ("FLT", format!("{}", v)),
                Tok::Str(s) => ("STR", s.clone()),
                Tok::Sym(s) => ("SYM", s.to_string()),
                Tok::Eof => ("EOF", String::new()),
            };
            println!("{} {} {} {} {}", k, t.line, t.col, t.start, txt);
        }
        return Ok(());
    }
    let stem = Path::new(&input).file_stem().unwrap().to_string_lossy().to_string();
    let out_path = PathBuf::from(output.unwrap_or_else(|| if cfg!(windows) { format!("{}.exe", stem) } else { stem.clone() }));
    let work = out_path.with_extension("build");
    std::fs::create_dir_all(&work).map_err(|e| e.to_string())?;

    let files = std::cell::RefCell::new(vec![(input.clone(), src.clone())]);
    let pretty = |e: String| diag::render(&files.borrow(), &e);
    let toks = syntax::lexer::lex(&src, 0).map_err(&pretty)?;
    let mut prog = syntax::parser::parse(toks).map_err(&pretty)?;
    let root_dir = Path::new(&input).parent().map(|p| p.to_path_buf()).unwrap_or_default();
    load_modules(&mut prog, &root_dir, true, &files).map_err(&pretty)?;
    inject_std(&mut prog, &files).map_err(&pretty)?;
    let prog = syntax::modules::resolve(prog).map_err(&pretty)?;
    let bin = llvm_bin()?;
    let llc = exe(&bin, "llc");
    let opt = exe(&bin, "opt");
    let cpu = run_capture(Command::new(&llc).arg("--version"))
        .ok()
        .and_then(|s| s.lines().find_map(|l| l.trim().strip_prefix("Host CPU:").map(|x| x.trim().to_string())))
        .unwrap_or_else(|| "generic".into());
    let hdr = header(&work)?;
    let mut comp = typeck::ctx::Compiler::new(prog, cpu)?;
    let module = comp.compile_program().map_err(&pretty)?;
    let ir = codegen::emit_module(&module, &hdr);
    let ll_path = work.join(format!("{}.ll", stem));
    std::fs::write(&ll_path, &ir).map_err(|e| e.to_string())?;
    if emit_ll {
        println!("{}", ir);
    }
    if audit {
        print_audit(&files.borrow(), &comp);
    }
    if stats {
        let s = &comp.stats;
        eprintln!(
            "[shrimp] array indexing: {} proven in-bounds (no check), {} runtime-checked | integer narrowing: {} proven, {} runtime-checked | div-by-zero checks: {}",
            s.idx_proven, s.idx_checked, s.range_proven, s.range_checked, s.div_checked
        );
        if s.contracts_proven + s.contracts_checked > 0 {
            eprintln!("[shrimp] contracts: {} proven at compile time, {} runtime-checked", s.contracts_proven, s.contracts_checked);
        }
    }
    let bc = work.join(format!("{}.bc", stem));
    run_capture(Command::new(&opt).arg(format!("-O{}", opt_level)).arg(&ll_path).arg("-o").arg(&bc))?;
    if emit_opt {
        let opt_ll = work.join(format!("{}.opt.ll", stem));
        run_capture(Command::new(&opt).arg(format!("-O{}", opt_level)).arg("-S").arg(&ll_path).arg("-o").arg(&opt_ll))?;
        println!("{}", std::fs::read_to_string(&opt_ll).map_err(|e| e.to_string())?);
    }
    let obj = work.join(format!("{}.obj", stem));
    run_capture(Command::new(&llc).arg(format!("-O{}", opt_level)).arg("-filetype=obj").arg(&bc).arg("-o").arg(&obj))?;
    let rt = work.join("rt.rs");
    std::fs::write(&rt, RT_SRC).map_err(|e| e.to_string())?;
    run_capture(
        Command::new("rustc")
            .args(["--edition", "2021", "-C", "opt-level=2", "-C", "panic=abort", "-C"])
            .arg(format!("link-arg={}", obj.display()))
            .arg(&rt)
            .args(&link_args)
            .arg("-o")
            .arg(&out_path),
    )?;
    eprintln!("[shrimp] built {}", out_path.display());
    if run {
        let abs = std::fs::canonicalize(&out_path).map_err(|e| e.to_string())?;
        let st = Command::new(&abs).status().map_err(|e| e.to_string())?;
        std::process::exit(st.code().unwrap_or(1));
    }
    Ok(())
}
