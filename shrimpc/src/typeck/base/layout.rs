//! Раскладка типов в памяти: размер и выравнивание, LLVM-типы, регистрация структур и enum
//! (`ensure_adt`). Размер и выравнивание считаются по тем же правилам, что в `rustc`/LLVM.

use crate::prelude::*;

impl Compiler {
    /// Регистрирует структуру/enum (и вложенные типы): считает раскладку и выпускает определение LLVM-типа. Находит рекурсивные типы.
    pub fn ensure_adt(&mut self, ty: &Ty, pos: Pos) -> R<()> {
        if self.adts.contains_key(ty) {
            return Ok(());
        }
        if self.adt_progress.contains(ty) {
            return err(pos, format!("recursive type `{}` has infinite size\n= label: `{}` contains itself\n= help: break the cycle with an enum variant that carries no `{}`", ty.name(), ty.name(), ty.name()));
        }
        self.adt_progress.insert(ty.clone());
        let (name, args) = if let Ty::Adt(n, a) = ty { (n.clone(), a.clone()) } else { unreachable!() };
        self.nadt += 1;
        let id = self.nadt;
        let info;
        if let Some(sd) = self.structs.get(&name).cloned() {
            let mut b = Bind::new();
            for (g, a) in sd.generics.iter().zip(args.iter()) {
                b.insert(g.name.clone(), a.clone());
            }
            let mut fields = vec![];
            for (fname, fte) in &sd.fields {
                let t = self.resolve(fte, &b, false)?;
                if has_heap(&t) {
                    return err(pos, format!("field `{}` has type `{}`: Vec cannot be stored inside structs yet", fname, t.name()));
                }
                fields.push((fname.clone(), t));
            }
            let (mut off, mut al) = (0u64, 1u64);
            let mut lls: Vec<LTy> = vec![];
            for (_, t) in &fields {
                let (s, a) = self.size_align(t);
                off = align_up(off, a) + s;
                al = al.max(a);
                lls.push(self.lty(t));
            }
            let ll = LTy::Adt(self.module.adts.len() as u32);
            self.module.adts.push(tir::AdtDef { name: format!("S.{}.{}", name, id), body: tir::AdtBody::Struct(lls) });
            info = AdtInfo { kind: AdtKind::Struct(fields), ll, size: align_up(off, al), align: al };
        } else {
            let ed = self.enums.get(&name).cloned().unwrap();
            let mut b = Bind::new();
            for (g, a) in ed.generics.iter().zip(args.iter()) {
                b.insert(g.name.clone(), a.clone());
            }
            let mut variants = vec![];
            let mut maxp = 0u64;
            for (vn, ftes) in &ed.variants {
                let mut ts = vec![];
                let mut off = 0u64;
                for fte in ftes {
                    let t = self.resolve(fte, &b, false)?;
                    if has_heap(&t) {
                        return err(pos, format!("variant `{}` has type `{}`: Vec cannot be stored inside enums yet", vn, t.name()));
                    }
                    let (s, a) = self.size_align(&t);
                    off = align_up(off, a) + s;
                    ts.push(t);
                }
                maxp = maxp.max(off);
                variants.push((vn.clone(), ts));
            }
            let words = (maxp + 7) / 8;
            let ll = LTy::Adt(self.module.adts.len() as u32);
            self.module.adts.push(tir::AdtDef { name: format!("E.{}.{}", name, id), body: tir::AdtBody::Enum { words } });
            let size = if words == 0 { 4 } else { 8 + words * 8 };
            info = AdtInfo { kind: AdtKind::Enum(variants), ll, size, align: if words == 0 { 4 } else { 8 } };
        }
        self.adt_progress.remove(ty);
        self.adts.insert(ty.clone(), info);
        Ok(())
    }

    /// Размер и выравнивание типа в байтах.
    pub fn size_align(&self, t: &Ty) -> (u64, u64) {
        match t {
            Ty::Int(l, h) => {
                let b = (fit(*l, *h) / 8) as u64;
                (b, b)
            }
            Ty::Bool => (1, 1),
            Ty::F64 => (8, 8),
            Ty::Unit | Ty::Never | Ty::Const(_) => (0, 1),
            Ty::Ref(..) => (8, 8),
            Ty::Vec(_) => (24, 8),
            Ty::Slice(_) => (0, 1),
            Ty::Array(e, n) => {
                let (s, a) = self.size_align(e);
                (s * n, a)
            }
            Ty::Adt(..) => {
                let i = &self.adts[t];
                (i.size, i.align)
            }
        }
    }

    /// LLVM-тип значения.
    pub fn lty(&self, t: &Ty) -> LTy {
        match t {
            Ty::Int(l, h) => LTy::I(fit(*l, *h)),
            Ty::Bool => LTy::I(1),
            Ty::F64 => LTy::F64,
            Ty::Unit | Ty::Never | Ty::Const(_) => LTy::Unit,
            Ty::Ref(..) => LTy::Ptr,
            Ty::Vec(_) => LTy::VecHdr,
            Ty::Slice(_) => LTy::Struct(vec![LTy::Ptr, LTy::I(64)]),
            Ty::Array(e, n) => LTy::Array(Box::new(self.lty(e)), *n),
            Ty::Adt(..) => self.adts[t].ll.clone(),
        }
    }

    /// Можно ли заполнить значение нулями (для `[0; N]`, `Vec::with_len`): нельзя, если 0 вне диапазона.
    pub fn zero_ok(&self, t: &Ty) -> bool {
        match t {
            Ty::Int(l, h) => *l <= 0 && *h >= 0,
            Ty::Vec(_) => false,
            Ty::Array(e, _) => self.zero_ok(e),
            Ty::Adt(..) => match &self.adts[t].kind {
                AdtKind::Struct(fs) => fs.iter().all(|(_, t)| self.zero_ok(t)),
                AdtKind::Enum(_) => true,
            },
            _ => true,
        }
    }
}
