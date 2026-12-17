import FreeOrder.FullInfo.PackedCases

/-! Affine correction for the two storage polynomials. The inverse of a
vanishing weight is skipped by substituting one in the inactive branch. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

structure Correction where
  Y : Batch
  v : Batch
  a : Batch
  w : Batch
  sy : Interval
  sv : Interval
  sa : Interval
  sw : Interval

structure Correction.Good (d : Correction) (n : Nat) (s : Nat → Local) (x : Nat → Vars) : Prop where
  Y : Batch.Models n d.Y (fun i => (x i).Y)
  v : Batch.Models n d.v (fun i => (x i).v)
  a : Batch.Models n d.a (fun i => (x i).a)
  w : Batch.Models n d.w (fun i => (x i).w)
  sy : Interval.Represents n d.sy (fun i => (s i).Y)
  sv : Interval.Represents n d.sv (fun i => (s i).v)
  sa : Interval.Represents n d.sa (fun i => (s i).box.a)
  sw : Interval.Represents n d.sw (fun i => (s i).w)

structure Correction.Seeds where
  a : Batch.InverseHint
  w : Batch.InverseHint
  l : Nat
  u : Nat

namespace Correction
open Batch
def floorArg (n : Nat) (d : Correction) :=
  Interval.positive n (Interval.sub n (Interval.add n d.sy d.sw) (Interval.lit n (C 1)))

def rho (n : Nat) (d : Correction) (r : Seeds) :=
  let g := d.floorArg n
  Interval.choose n g.u (Number.lit n 0) (Interval.lit n (C 0))
    (Interval.share n g d.sw r.l r.u)

def correction0 (n : Nat) (d : Correction) (p : Panel) (r : Seeds) :=
  let m := Interval.mul n
  let b := m d.sv (Interval.flip n d.sa r.a.lower r.a.upper)
  Interval.ball n (m (m (m (Interval.derivQ n p d.sy) (d.floorArg n)) (d.rho n r)) b)

def inactive (n : Nat) (d : Correction) (p : Panel) (r : Seeds) :=
  let m := Interval.mul n
  let b := m d.sv (Interval.flip n d.sa r.a.lower r.a.upper)
  let one := Interval.lit n (C 1)
  let z := Interval.sub n one (d.rho n r)
  Interval.ball n (m (m (Interval.polyQ n p d.sy) b)
    (Interval.enclosure n (Interval.sub n one (Interval.positive n (m z z)))))

def vi (n : Nat) (d : Correction) (r : Seeds) := Batch.mul n d.v (Batch.inverse n d.a d.sa r.a)

def correction1 (n : Nat) (d : Correction) (p : Panel) (r : Seeds) :=
  let g := d.floorArg n
  let t := Number.lo n d.sw.l g.l
  let o := Number.lit n 1
  let b := Batch.literal n unit
  let y := Batch.choose n o t d.w b
  let q := Interval.choose n o t d.sw (Interval.lit n (C 1))
  let u := Batch.mul n (Batch.sub n b d.Y) (Batch.inverse n y q r.w)
  let f := Batch.mul n (Batch.mul n (Batch.polyQ n p d.Y) (d.vi n r)) (Batch.sub n b (Batch.mul n u u))
  Batch.choose n o t f (d.inactive n p r)

def finish (n : Nat) (d : Correction) (p : Panel) (j : Kind) (r : Seeds) (b c : Batch) :=
  if j.pre then (Batch.sub n b (d.correction0 n p r),Batch.sub n c (d.correction1 n p r))
  else
    let q := Batch.mul n (Batch.polyQ n p d.Y) (d.vi n r)
    (Batch.add n b (Batch.add n q q),Batch.sub n c q)

variable {n : Nat} {d : Correction} {s : Nat → Local} {x : Nat → Vars}
def G (s : Local) := (s.Y+s.w-C 1).pos
def R (s : Local) := if (G s).hi ≤ 0 then C 0 else (G s).share s.w

theorem Good.floorArg (h : d.Good n s x) :
    Interval.Represents n (d.floorArg n) (fun i => G (s i)) :=
  ((h.sy.add h.sw).sub (Interval.constant n (C 1))).positive

theorem Good.rho (h : d.Good n s x) (r : Seeds) :
    Interval.Represents n (d.rho n r) (fun i => R (s i)) :=
  (Interval.constant n (C 0)).choose (h.floorArg.share h.sw r.l r.u) h.floorArg.2 (Number.literal n 0)

theorem Good.correction0 (h : d.Good n s x) (p : Panel) (r : Seeds) :
    Models n (d.correction0 n p r)
      (fun i => A.ball (p.qD (s i).Y*G (s i)*R (s i)*((s i).v*(s i).box.a.flip))) :=
  ((((h.sy.derivQ p).mul h.floorArg).mul (h.rho r)).mul
    (h.sv.mul (h.sa.flip r.a.lower r.a.upper))).ball

theorem Good.inactive (h : d.Good n s x) (p : Panel) (r : Seeds) :
    Models n (d.inactive n p r)
      (fun i => A.ball (p.qB (s i).Y*((s i).v*(s i).box.a.flip)*(C 1-(C 1-R (s i)).sec).pct)) := by
  have one := Interval.constant n (C 1)
  have z := one.sub (h.rho r)
  exact (((h.sy.polyQ p).mul (h.sv.mul (h.sa.flip r.a.lower r.a.upper))).mul
    (one.sub (z.mul z).positive).enclosure).ball

theorem Good.vi (h : d.Good n s x) (r : Seeds) :
    Models n (d.vi n r) (fun i => (x i).v*(x i).a.inverse (s i).box.a) :=
  h.v.mul (h.a.inverse h.sa r.a)

theorem Good.correction1 (h : d.Good n s x) (p : Panel) (r : Seeds) :
    Models n (d.correction1 n p r) (fun i =>
      if 0 < (s i).w.lo && 0 < (G (s i)).lo then
        let u := (A.C 1-(x i).Y)*(x i).w.inverse (s i).w
        p.q (x i).Y*((x i).v*(x i).a.inverse (s i).box.a)*(A.C 1-u*u)
      else A.ball (p.qB (s i).Y*((s i).v*(s i).box.a.flip)*(C 1-(C 1-R (s i)).sec).pct)) := by
  have ht := h.sw.1.lo h.floorArg.1
  have ho := Number.literal n 1
  have hb := lit n unit
  have hy := h.w.choose hb ho ht
  have hq := h.sw.choose (Interval.constant n (C 1)) ho ht
  have hu := (hb.sub h.Y).mul (hy.inverse hq r.w)
  have hf := ((h.Y.polyQ p).mul (h.vi r)).mul (hb.sub (hu.mul hu))
  have he := hf.choose (h.inactive p r) ho ht
  intro H i hi
  refine (he H i hi).trans ?_
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  by_cases hl : 1 ≤ min (s i).w.lo (G (s i)).lo
  · simp only [if_pos hl,if_pos (show 0 < (s i).w.lo ∧ 0 < (G (s i)).lo by omega)]
    rfl
  · rw [if_neg hl,if_neg (by omega)]

theorem Good.finish {b c : Batch} {f g : Nat → A} (h : d.Good n s x) (p : Panel)
    (j : Kind) (r : Seeds) (hb : Models n b f) (hc : Models n c g) :
    Models n (d.finish n p j r b c).1 (fun i => (residualPart p j (s i) (x i) (f i,g i)).1) ∧
    Models n (d.finish n p j r b c).2 (fun i => (residualPart p j (s i) (x i) (f i,g i)).2) := by
  have hq := (h.Y.polyQ p).mul (h.vi r)
  cases j with
  | small | long => exact ⟨hb.sub (h.correction0 p r),hc.sub (h.correction1 p r)⟩
  | post => exact ⟨hb.add hq.twice,hc.sub hq⟩

end Correction
end FreeOrder.FullInfo.Packed
