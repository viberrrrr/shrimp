//! Печать TIR в синтаксисе LLVM IR.

use crate::tir::*;
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Текст целого литерала LLVM: значение приводится к знаковому представлению заданной ширины.
fn lit(c: i128, bits: u32) -> String {
    if bits >= 128 {
        return c.to_string();
    }
    let m = 1i128 << bits;
    let r = c.rem_euclid(m);
    (if r >= m / 2 { r - m } else { r }).to_string()
}

/// Контекст печати модуля: имена типов программы и метки блоков текущей функции.
struct Pr<'a> {
    m: &'a Module,
    labels: Vec<&'a str>,
    /// `declare` встроенных функций и `par_for`, найденные по вызовам (отсортированы, без дублей)
    decls: BTreeSet<String>,
}

impl<'a> Pr<'a> {
    pub fn ty(&self, t: &LTy) -> String {
        match t {
            LTy::Void => "void".into(),
            LTy::I(w) => format!("i{}", w),
            LTy::Ptr => "ptr".into(),
            LTy::F64 => "double".into(),
            LTy::Unit => "{}".into(),
            LTy::VecHdr => "{ ptr, i64, i64 }".into(),
            LTy::Array(e, n) => format!("[{} x {}]", n, self.ty(e)),
            LTy::Struct(fs) if fs.is_empty() => "{}".into(),
            LTy::Struct(fs) => format!("{{ {} }}", fs.iter().map(|f| self.ty(f)).collect::<Vec<_>>().join(", ")),
            LTy::Adt(i) => format!("%\"{}\"", self.m.adts[*i as usize].name),
        }
    }

    /// Операнд; `w` — ширина целого, если операнд — константа.
    fn opd(&self, o: &Opd, w: u32) -> String {
        match o {
            Opd::Tmp(n) => format!("%t{}", n),
            Opd::Slot(n) => format!("%a{}", n),
            Opd::Param(s) => format!("%p.{}", s),
            Opd::Named(s) => format!("%{}", s),
            Opd::Global(s) => format!("@{}", s),
            Opd::Int(c) => lit(*c, w),
            Opd::Float(b) => format!("0x{:016X}", b),
            Opd::Bool(b) => b.to_string(),
            Opd::Undef => "undef".into(),
            Opd::Zero => "zeroinitializer".into(),
            Opd::Null => "null".into(),
            Opd::IntToPtr(n) => format!("inttoptr (i64 {} to ptr)", n),
            Opd::Fat(..) => panic!("internal error: slice operand must be split before printing"),
        }
    }

    /// Операнд по типу значения.
    fn opd_t(&self, o: &Opd, t: &LTy) -> String {
        match t {
            LTy::I(w) => self.opd(o, *w),
            _ => self.opd(o, 64),
        }
    }

    fn label(&self, b: BlockId) -> &str {
        self.labels[b]
    }

    fn callee(&mut self, c: &Callee) -> String {
        match c {
            Callee::Func(n) => format!("@{}", n),
            Callee::Rt(r) => {
                let (name, decl) = rt_info(*r);
                if let Some(d) = decl {
                    self.decls.insert(d.to_string());
                }
                format!("@{}", name)
            }
            Callee::Intr(i) => match i {
                Intr::Memcpy => {
                    self.decls.insert("declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)".into());
                    "@llvm.memcpy.p0.p0.i64".into()
                }
                Intr::Memmove => {
                    self.decls.insert("declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)".into());
                    "@llvm.memmove.p0.p0.i64".into()
                }
                Intr::Memset => {
                    self.decls.insert("declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)".into());
                    "@llvm.memset.p0.i64".into()
                }
                Intr::F64Un(n, _) => {
                    self.decls.insert(format!("declare double @llvm.{}.f64(double)", n));
                    format!("@llvm.{}.f64", n)
                }
                Intr::F64Bin(n) => {
                    self.decls.insert(format!("declare double @llvm.{}.f64(double, double)", n));
                    format!("@llvm.{}.f64", n)
                }
                Intr::FpToIntSat { signed, w } => {
                    let name = if *signed { "fptosi" } else { "fptoui" };
                    self.decls.insert(format!("declare i{} @llvm.{}.sat.i{}.f64(double)", w, name, w));
                    format!("@llvm.{}.sat.i{}.f64", name, w)
                }
            },
        }
    }

    fn inst(&mut self, i: &Inst) -> String {
        match i {
            Inst::Bin { dst, op, fl, w, a, b } => {
                let mut f = String::new();
                if fl.nuw {
                    f.push_str(" nuw");
                }
                if fl.nsw {
                    f.push_str(" nsw");
                }
                format!("{} = {}{} i{} {}, {}", self.opd(dst, 0), bin_name(*op), f, w, self.opd(a, *w), self.opd(b, *w))
            }
            Inst::FBin { dst, op, fast, a, b } => {
                format!("{} = {} {}double {}, {}", self.opd(dst, 0), fbin_name(*op), fast_s(*fast), self.opd(a, 64), self.opd(b, 64))
            }
            Inst::FNeg { dst, fast, a } => format!("{} = fneg {}double {}", self.opd(dst, 0), fast_s(*fast), self.opd(a, 64)),
            Inst::ICmp { dst, pred, w, a, b } => {
                format!("{} = icmp {} i{} {}, {}", self.opd(dst, 0), ipred_name(*pred), w, self.opd(a, *w), self.opd(b, *w))
            }
            Inst::FCmp { dst, pred, fast, a, b } => {
                format!("{} = fcmp {}{} double {}, {}", self.opd(dst, 0), fast_s(*fast), fpred_name(*pred), self.opd(a, 64), self.opd(b, 64))
            }
            Inst::Cast { dst, op, from, v, to } => {
                format!("{} = {} {} {} to {}", self.opd(dst, 0), cast_name(*op), self.ty(from), self.opd_t(v, from), self.ty(to))
            }
            Inst::Select { dst, cond, ty, a, b } => {
                let t = self.ty(ty);
                format!("{} = select i1 {}, {} {}, {} {}", self.opd(dst, 0), self.opd(cond, 1), t, self.opd_t(a, ty), t, self.opd_t(b, ty))
            }
            Inst::Phi { dst, ty, inc } => {
                let parts: Vec<String> = inc.iter().map(|(o, b)| format!("[ {}, %{} ]", self.opd_t(o, ty), self.label(*b))).collect();
                format!("{} = phi {} {}", self.opd(dst, 0), self.ty(ty), parts.join(", "))
            }
            Inst::Load { dst, ty, ptr } => format!("{} = load {}, ptr {}", self.opd(dst, 0), self.ty(ty), self.opd(ptr, 64)),
            Inst::Store { ty, val, ptr } => format!("store {} {}, ptr {}", self.ty(ty), self.opd_t(val, ty), self.opd(ptr, 64)),
            Inst::Gep { dst, ty, ptr, idx } => {
                let mut s = format!("{} = getelementptr inbounds {}, ptr {}", self.opd(dst, 0), self.ty(ty), self.opd(ptr, 64));
                for (w, o) in idx {
                    let _ = write!(s, ", i{} {}", w, self.opd(o, *w));
                }
                s
            }
            Inst::Call { dst, ret, callee, args, fast } => {
                let f = self.callee(callee);
                let mut parts = vec![];
                for a in args {
                    let t = self.ty(&a.ty);
                    let v = self.opd_t(&a.v, &a.ty);
                    parts.push(match &a.attr {
                        ArgAttr::None => format!("{} {}", t, v),
                        ArgAttr::Sret(st, al) => format!("ptr sret({}) align {} {}", self.ty(st), al, v),
                    });
                }
                let head = match dst {
                    Some(d) => format!("{} = call ", self.opd(d, 0)),
                    None => "call ".to_string(),
                };
                format!("{}{}{} {}({})", head, fast_s(*fast), self.ty(ret), f, parts.join(", "))
            }
        }
    }

    fn term(&self, t: &Option<Term>) -> String {
        match t {
            None | Some(Term::Unreachable) => "unreachable".into(),
            Some(Term::Br(b)) => format!("br label %{}", self.label(*b)),
            Some(Term::CondBr(c, a, b)) => format!("br i1 {}, label %{}, label %{}", self.opd(c, 1), self.label(*a), self.label(*b)),
            Some(Term::Switch { v, default, cases }) => {
                let mut s = format!("switch i32 {}, label %{} [", self.opd(v, 32), self.label(*default));
                for (c, b) in cases {
                    let _ = write!(s, " i32 {}, label %{}", c, self.label(*b));
                }
                s.push_str(" ]");
                s
            }
            Some(Term::Ret(None)) => "ret void".into(),
            Some(Term::Ret(Some((t, o)))) => format!("ret {} {}", self.ty(t), self.opd_t(o, t)),
        }
    }

    fn func(&mut self, f: &'a Func, out: &mut String) {
        self.labels = f.blocks.iter().map(|b| b.label.as_str()).collect();
        let mut ps = vec![];
        for p in &f.params {
            let mut s = self.ty(&p.ty);
            if p.attrs.noalias {
                s.push_str(" noalias");
            }
            if let Some(t) = &p.attrs.sret {
                let _ = write!(s, " sret({})", self.ty(t));
            }
            if p.attrs.nonnull {
                s.push_str(" nonnull");
            }
            if let Some(a) = p.attrs.align {
                let _ = write!(s, " align {}", a);
            }
            if let Some(d) = p.attrs.deref {
                let _ = write!(s, " dereferenceable({})", d);
            }
            if p.attrs.readonly {
                s.push_str(" readonly");
            }
            let _ = write!(s, " {}", self.opd(&p.name, 0));
            ps.push(s);
        }
        let _ = writeln!(out, "define internal {} @{}({}) #0 {{", self.ty(&f.ret), f.name, ps.join(", "));
        for (i, b) in f.blocks.iter().enumerate() {
            let _ = writeln!(out, "{}:", b.label);
            if i == 0 {
                for a in &f.allocas {
                    let _ = writeln!(out, "  {} = alloca {}, align {}", self.opd(&a.dst, 0), self.ty(&a.ty), a.align);
                }
            }
            for ins in &b.ins {
                let t = self.inst(ins);
                let _ = writeln!(out, "  {}", t);
            }
            let _ = writeln!(out, "  {}", self.term(&b.term));
        }
        out.push_str("}\n\n");
    }
}

/// Имя функции рантайма и (для динамически объявляемых) её `declare`.
fn rt_info(r: Rt) -> (&'static str, Option<&'static str>) {
    match r {
        Rt::Trap => ("__shrimp_trap", None),
        Rt::PrintI64 => ("__shrimp_print_i64", None),
        Rt::PrintU64 => ("__shrimp_print_u64", None),
        Rt::PrintF64 => ("__shrimp_print_f64", None),
        Rt::PrintBool => ("__shrimp_print_bool", None),
        Rt::PrintStr => ("__shrimp_print_str", None),
        Rt::PrintNl => ("__shrimp_print_nl", None),
        Rt::ClockNs => ("__shrimp_clock_ns", None),
        Rt::Alloc => ("__shrimp_alloc", None),
        Rt::Free => ("__shrimp_free", None),
        Rt::VecGrow => ("__shrimp_vec_grow", None),
        Rt::ParFor => ("__shrimp_par_for", Some("declare void @__shrimp_par_for(ptr, ptr, i64, i64) nounwind")),
    }
}

fn fast_s(f: bool) -> &'static str {
    if f {
        "fast "
    } else {
        ""
    }
}

fn bin_name(o: BinOp) -> &'static str {
    match o {
        BinOp::Add => "add",
        BinOp::Sub => "sub",
        BinOp::Mul => "mul",
        BinOp::SDiv => "sdiv",
        BinOp::UDiv => "udiv",
        BinOp::SRem => "srem",
        BinOp::URem => "urem",
        BinOp::And => "and",
        BinOp::Or => "or",
        BinOp::Xor => "xor",
        BinOp::Shl => "shl",
        BinOp::AShr => "ashr",
        BinOp::LShr => "lshr",
    }
}

fn fbin_name(o: FBinOp) -> &'static str {
    match o {
        FBinOp::Add => "fadd",
        FBinOp::Sub => "fsub",
        FBinOp::Mul => "fmul",
        FBinOp::Div => "fdiv",
    }
}

fn ipred_name(p: IPred) -> &'static str {
    match p {
        IPred::Eq => "eq",
        IPred::Ne => "ne",
        IPred::Slt => "slt",
        IPred::Sle => "sle",
        IPred::Sgt => "sgt",
        IPred::Sge => "sge",
        IPred::Ult => "ult",
        IPred::Ule => "ule",
        IPred::Ugt => "ugt",
        IPred::Uge => "uge",
    }
}

fn fpred_name(p: FPred) -> &'static str {
    match p {
        FPred::Oeq => "oeq",
        FPred::Une => "une",
        FPred::Olt => "olt",
        FPred::Ole => "ole",
        FPred::Ogt => "ogt",
        FPred::Oge => "oge",
    }
}

fn cast_name(c: CastOp) -> &'static str {
    match c {
        CastOp::SExt => "sext",
        CastOp::ZExt => "zext",
        CastOp::Trunc => "trunc",
        CastOp::SiToFp => "sitofp",
        CastOp::UiToFp => "uitofp",
    }
}

/// Печатает весь модуль: заголовок цели, типы, глобальные определения, функции, точку входа и объявления рантайма.
pub fn emit_module(m: &Module, header: &str) -> String {
    let mut p = Pr { m, labels: vec![], decls: BTreeSet::new() };
    let mut out = String::new();
    out.push_str(header);
    out.push('\n');
    for a in &m.adts {
        match &a.body {
            AdtBody::Struct(fs) => {
                let fields: Vec<String> = fs.iter().map(|t| p.ty(t)).collect();
                let _ = writeln!(out, "%\"{}\" = type {{ {} }}", a.name, fields.join(", "));
            }
            AdtBody::Enum { words: 0 } => {
                let _ = writeln!(out, "%\"{}\" = type {{ i32 }}", a.name);
            }
            AdtBody::Enum { words } => {
                let _ = writeln!(out, "%\"{}\" = type {{ i32, [{} x i64] }}", a.name, words);
            }
        }
    }
    out.push('\n');
    for g in &m.globals {
        match g {
            Global::Str { name, bytes } => {
                let mut enc = String::new();
                for &b in bytes {
                    if b.is_ascii_graphic() && b != b'"' && b != b'\\' || b == b' ' {
                        enc.push(b as char);
                    } else {
                        let _ = write!(enc, "\\{:02X}", b);
                    }
                }
                let _ = writeln!(out, "@{} = private unnamed_addr constant [{} x i8] c\"{}\"", name, bytes.len(), enc);
            }
            Global::Static { name, ty, align } => {
                let _ = writeln!(out, "@{} = internal global {} zeroinitializer, align {}", name, p.ty(ty), align);
            }
        }
    }
    out.push('\n');
    for f in &m.funcs {
        p.func(f, &mut out);
    }
    if let Some(e) = &m.entry {
        let _ = writeln!(out, "define i32 @main() nounwind {{");
        match e.ret {
            Some((w, signed)) => {
                let _ = writeln!(out, "  %r = call i{} @{}()", w, e.callee);
                let _ = writeln!(out, "  call void @__shrimp_flush()");
                if w == 32 {
                    let _ = writeln!(out, "  ret i32 %r");
                } else if w < 32 {
                    let _ = writeln!(out, "  %e = {} i{} %r to i32\n  ret i32 %e", if signed { "sext" } else { "zext" }, w);
                } else {
                    let _ = writeln!(out, "  %e = trunc i{} %r to i32\n  ret i32 %e", w);
                }
            }
            None => {
                let _ = writeln!(out, "  call void @{}()", e.callee);
                let _ = writeln!(out, "  call void @__shrimp_flush()");
                let _ = writeln!(out, "  ret i32 0");
            }
        }
        out.push_str("}\n\n");
    }
    out.push_str("declare void @__shrimp_flush() nounwind\n");
    out.push_str("declare void @__shrimp_trap(i32) cold noreturn nounwind\n");
    out.push_str("declare void @__shrimp_print_i64(i64) nounwind\n");
    out.push_str("declare void @__shrimp_print_u64(i64) nounwind\n");
    out.push_str("declare void @__shrimp_print_f64(double) nounwind\n");
    out.push_str("declare void @__shrimp_print_bool(i32) nounwind\n");
    out.push_str("declare void @__shrimp_print_str(ptr, i64) nounwind\n");
    out.push_str("declare void @__shrimp_print_nl() nounwind\n");
    out.push_str("declare i64 @__shrimp_clock_ns() nounwind\n");
    out.push_str("declare ptr @__shrimp_alloc(i64, i64) nounwind\n");
    out.push_str("declare void @__shrimp_free(ptr, i64, i64) nounwind\n");
    out.push_str("declare void @__shrimp_vec_grow(ptr, i64, i64) nounwind\n");
    for d in &p.decls {
        out.push_str(d);
        out.push('\n');
    }
    for e in &m.externs {
        let ps: Vec<String> = e.params.iter().map(|t| p.ty(t)).collect();
        let _ = writeln!(out, "declare {} @{}({})", p.ty(&e.ret), e.name, ps.join(", "));
    }
    let _ = writeln!(out, "\nattributes #0 = {{ nounwind \"target-cpu\"=\"{}\" }}", m.cpu);
    out
}
