import FreeOrder.FullInfo.PackedTest
import FreeOrder.FullInfo.FastPositive

/-! Building the remaining columns used by packed queries. This proof
computes formulas row by row, including the special cases at zero and
the nonpositive lower endpoint of the logarithmic correction. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

variable {n : Nat} {a : Interval} {f : Nat → B}
def series (n : Nat) (z : Interval) (j : Nat) : Nat → Interval
  | 0 => Interval.lit n (C 0)
  | m+1 => Interval.add n (Interval.lit n (rat 1 (2*(j:Int)+1)))
    (Interval.posMul n z (series n z (j+1) m))

theorem series_correct (h : Interval.Represents n a f) (j m : Nat) :
    Interval.Represents n (series n a j m) (fun i => logCore (f i) j m) := by
  induction m generalizing j with
  | zero => exact Interval.constant n (C 0)
  | succ m ih =>
    rw [series]
    exact (Interval.constant n (rat 1 (2*(j:Int)+1))).add (h.posMul (ih (j+1)))

def logarithm (n : Nat) (s : Interval) (r : Recips) :=
  let one := Interval.lit n (C 1)
  let t := Interval.mul n (Interval.sub n one s) (Interval.flip n (Interval.add n one s) r.l r.u)
  Interval.add n (Interval.mul n (Interval.mul n (Interval.lit n two) t)
    (series n (Interval.mul n t t) 0 128)) (Interval.lit n ⟨0,(rat 1 10000000).hi⟩)

theorem logarithm_correct (h : Interval.Represents n a f) (r : Recips) :
    Interval.Represents n (logarithm n a r) (fun i => logBound (f i)) := by
  have u := Interval.constant n (C 1)
  have t := (u.sub h).mul ((u.add h).flip r.l r.u)
  exact (((Interval.constant n two).mul t).mul (series_correct (t.mul t) 0 128)).add
    (Interval.constant n ⟨0,(rat 1 10000000).hi⟩)

def psiFormula (h s l : B) :=
  if 0 < l.lo then (((C 1+l)*(h-logBound s)*l.flip)-C 1).meet ⟨0,(Cert.Large.half*l).hi⟩
  else ⟨0,(Cert.Large.half*l).hi⟩

def psiColumn (n : Nat) (h s l : Interval) (q r : Recips) :=
  let one := Interval.lit n (C 1)
  let edge := Interval.mk (Number.lit n 0) (Interval.mul n (Interval.lit n Cert.Large.half) l).u
  let x := Interval.sub n h (logarithm n s q)
  let y := Interval.mul n (Interval.mul n (Interval.add n one l) x) (Interval.recip n l r.l r.u)
  Interval.choose n (Number.lit n 1) l.l (Interval.meet n (Interval.sub n y one) edge) edge

theorem pairEnds {l u : Number} {g k : Nat → Int} (hl : Number.Models n l g)
    (hu : Number.Models n u k) :
    Interval.Represents n ⟨l,u⟩ (fun i => ⟨g i,k i⟩) := ⟨hl,hu⟩

theorem psiColumn_correct {h s l : Interval} {g k d : Nat → B}
    (hh : Interval.Represents n h g) (hs : Interval.Represents n s k)
    (hl : Interval.Represents n l d) (q r : Recips) :
    Interval.Represents n (psiColumn n h s l q r) (fun i => psiFormula (g i) (k i) (d i)) := by
  have one := Interval.constant n (C 1)
  have edge := pairEnds (Number.literal n 0) ((Interval.constant n Cert.Large.half).mul hl).2
  have x := hh.sub (logarithm_correct hs q)
  have y := ((one.add hl).mul x).mul (hl.recip r.l r.u)
  refine (((y.sub one).meet edge).choose edge (Number.literal n 1) hl.1).change ?_
  intro i _
  dsimp only [psiFormula]
  by_cases hc : 0 < (d i).lo
  · rw [if_pos hc,if_pos (by omega),B.recip,if_pos hc]
  · rw [if_neg hc,if_neg (by omega)]

structure Cell where
  phi : Interval
  dphi : Interval
  psi : Interval
  sinc : Interval
  th : Interval

structure Cell.Valid (c : Cell) (n : Nat) (g : Nat → Sample) : Prop where
  phi : Interval.Represents n c.phi (fun i => (g i).phi)
  dphi : Interval.Represents n c.dphi (fun i => (g i).dphi)
  psi : Interval.Represents n c.psi (fun i => (g i).psi)
  sinc : Interval.Represents n c.sinc (fun i => (g i).sinc)
  th : Interval.Represents n c.th (fun i => (g i).th)

structure Cell.Seeds where
  inv : Recips
  den : Recips
  log : Recips
  psi : Recips

def cell (n : Nat) (k : Number) (e v : Interval) (r : Cell.Seeds) : Cell :=
  let one := Interval.lit n (C 1)
  let select := Interval.choose n k (Number.lit n 0)
  let h := k.point
  let ih := Interval.flip n (select one h) r.inv.l r.inv.u
  let sinc := Interval.enclosure n (Interval.mul n (Interval.sub n one v) ih)
  let th := Interval.mul n sinc (Interval.flip n (Interval.add n one v) r.den.l r.den.u)
  let g := Interval.sub n (Interval.sub n e one) h
  let f := Interval.mul n (Interval.mul n g ih) ih
  let d := Interval.mul n (Interval.add n one
    (Interval.mul n (Interval.sub n h (Interval.lit n two)) f)) ih
  let a := Interval.lit n (rat 1 3)
  let t := Interval.meet n d ⟨(Interval.mul n a f).l,(Interval.mul n (Interval.add n a h) f).u⟩
  let p := psiColumn n h sinc (Interval.mul n h f) r.log r.psi
  let b := Interval.lit n Cert.Large.half
  ⟨select b f,select (Interval.lit n (rat 1 6)) t,select (Interval.lit n (C 0)) p,
    select one sinc,select b th⟩

theorem knot_nonpos_iff (m : Nat) : knot m ≤ 0 ↔ m = 0 := by
  unfold knot unit steps
  omega

theorem cell_correct {k : Number} {e v : Interval} {ix : Nat → Nat} {g t : Nat → B}
    (hk : Number.Models n k (fun i => knot (ix i))) (he : Interval.Represents n e g)
    (hv : Interval.Represents n v (fun i => (g i).flip.pct)) (r : Cell.Seeds) :
    (cell n k e v r).Valid n (fun i => cook (ix i) (g i) (t i)) := by
  have one := Interval.constant n (C 1)
  have z := Number.literal n 0
  have h := hk.point
  have ih := (one.choose h hk z).flip r.inv.l r.inv.u
  have sinc := ((one.sub hv).mul ih).enclosure
  have th := sinc.mul ((one.add hv).flip r.den.l r.den.u)
  have f := (((he.sub one).sub h).mul ih).mul ih
  have d := (one.add ((h.sub (Interval.constant n two)).mul f)).mul ih
  have a := Interval.constant n (rat 1 3)
  have df := d.meet (joinEnds (a.mul f) ((a.add h).mul f))
  have p := psiColumn_correct h sinc (h.mul f) r.log r.psi
  have b := Interval.constant n Cert.Large.half
  constructor
  · refine (b.choose f hk z).change ?_
    intro i _
    simp only [cook,knot_nonpos_iff]
    split <;> rfl
  · refine ((Interval.constant n (rat 1 6)).choose df hk z).change ?_
    intro i _
    simp only [cook,knot_nonpos_iff]
    split <;> rfl
  · refine ((Interval.constant n (C 0)).choose p hk z).change ?_
    intro i _
    simp only [cook,knot_nonpos_iff]
    split <;> rfl
  · refine (one.choose sinc hk z).change ?_
    intro i _
    simp only [cook,knot_nonpos_iff]
    split <;> rfl
  · refine (b.choose th hk z).change ?_
    intro i _
    simp only [cook,knot_nonpos_iff]
    split <;> rfl

end FreeOrder.FullInfo.Packed
