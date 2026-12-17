import FreeOrder.FullInfo.PackedPay

/-! Linearization of each interpolated field. The table lookup first
clips the center to the admissible range. Only the chosen branch
affects the final value. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

def nonnegative (n : Nat) (v : Batch) := Number.hi n v.centerField (Number.lit n 0)

def restricted (n : Nat) (v : Batch) := Number.lo n (nonnegative n v) (Number.lit n (24*unit))
def clip (x : A) := min (max x.c 0) (24*unit)
def spanAt (x : A) (b : B) := b.hull (pt (clip x))
def rangeAt (x : A) (b : B) := b.hull (pt (max x.c 0))
variable {n : Nat} {x : Nat → A} {g : Nat → B} {v : Batch} {b : Interval}

theorem Batch.Models.nonnegative (hv : v.Models n x) :
    Number.Models n (Packed.nonnegative n v) (fun i => max (x i).c 0) :=
  hv.centerField.hi (Number.literal n 0)

theorem Batch.Models.restricted (hv : v.Models n x) :
    Number.Models n (Packed.restricted n v) (fun i => clip (x i)) :=
  hv.nonnegative.lo (Number.literal n (24*unit))

def linearV (n : Nat) (v : Batch) (p t f : Interval) :=
  Batch.choose n (Number.lit n 0) v.centerField
    (Batch.approximate n v p (Interval.neg n t)) (Interval.ball n f)

def linearF (n : Nat) (v : Batch) (b p t f : Interval) :=
  let q := Interval.hull n b (nonnegative n v).point
  Batch.choose n (Number.lit n 0) v.centerField
    (Batch.approximate n v p (Interval.mul n q t)) (Interval.ball n f)

theorem linearV_correct {p t f : Interval} (hv : v.Models n x)
    (hp : Interval.Represents n p (fun i => evalvPoint table (max (x i).c 0)))
    (ht : Interval.Represents n t (fun i => evalvRange table (rangeAt (x i) (g i))))
    (hf : Interval.Represents n f (fun i => evalvRange table (g i))) :
    Batch.Models n (linearV n v p t f) (fun i => evalvLinear table (x i) (g i)) := by
  refine ((hv.approximate hp ht.neg).choose hf.ball (Number.literal n 0) hv.centerField).change ?_
  intro i _
  simp only [evalvLinear,rangeAt]
  split
  · rename_i h; rw [Int.max_eq_left h]
  · rfl

theorem linearF_correct {p t f : Interval} (hv : v.Models n x) (hb : Interval.Represents n b g)
    (hp : Interval.Represents n p (fun i => evalFPoint table (max (x i).c 0)))
    (ht : Interval.Represents n t (fun i => evalvRange table (rangeAt (x i) (g i))))
    (hf : Interval.Represents n f (fun i => Oracle.FRange table (g i))) :
    Batch.Models n (linearF n v b p t f) (fun i => evalFLinear table (x i) (g i)) := by
  have q := hb.hull hv.nonnegative.point
  refine ((hv.approximate hp (q.mul ht)).choose hf.ball (Number.literal n 0) hv.centerField).change ?_
  intro i _
  simp only [evalFLinear,rangeAt]
  split
  · rename_i h; rw [Int.max_eq_left h]
  · rfl

def onDomain (n : Nat) (v a b : Batch) :=
  Batch.choose n (Number.lit n 0) v.centerField
    (Batch.choose n v.centerField (Number.lit n (24*unit)) a b) b

theorem onDomain_correct {a b : Batch} {p q : Nat → A} (hv : v.Models n x)
    (ha : a.Models n p) (hb : b.Models n q) :
    Batch.Models n (onDomain n v a b) (fun i =>
      if 0 ≤ (x i).c && (x i).c ≤ 24*unit then p i else q i) := by
  have h := ha.choose hb hv.centerField (Number.literal n (24*unit))
  refine (h.choose hb (Number.literal n 0) hv.centerField).change ?_
  intro i _
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  split <;> simp_all only [true_and,false_and,ite_false]

def linearPhi (n : Nat) (v : Batch) (p t f : Interval) :=
  onDomain n v (Batch.approximate n v p t) (Interval.ball n f)

theorem linearPhi_correct {p t f : Interval} (hv : v.Models n x)
    (hp : Interval.Represents n p (fun i => evalfPoint table (clip (x i))))
    (ht : Interval.Represents n t (fun i => evalinc table Sample.dphi (spanAt (x i) (g i))))
    (hf : Interval.Represents n f (fun i => Oracle.fRange table (g i))) :
    Batch.Models n (linearPhi n v p t f) (fun i => evalphiLinear table (x i) (g i)) := by
  refine (onDomain_correct hv (hv.approximate hp ht) hf.ball).change ?_
  intro i _
  simp only [evalphiLinear,clip,spanAt,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i h; rw [Int.max_eq_left h.1,Int.min_eq_left h.2]
  · rfl

def linearPsi (n : Nat) (v : Batch) (b p t f P : Interval) (r : Recips) :=
  let q := Interval.hull n b (restricted n v).point
  let l := Interval.mul n q f
  let h := Interval.lit n Cert.Large.half
  let z := Interval.flip n (Interval.add n (Interval.lit n (C 1)) (Interval.positive n l)) r.l r.u
  let slope := Interval.mk (Interval.mul n h z).l h.u
  let deriv := Interval.mul n slope (Interval.add n f (Interval.mul n q t))
  onDomain n v (Batch.thin n (Batch.approximate n v p deriv) P) (Interval.ball n P)

theorem linearPsi_correct {p t f P : Interval} (hv : v.Models n x) (hb : Interval.Represents n b g)
    (hp : Interval.Represents n p (fun i => evalinc table Sample.psi (pt (clip (x i)))))
    (ht : Interval.Represents n t (fun i => evalinc table Sample.dphi (spanAt (x i) (g i))))
    (hf : Interval.Represents n f (fun i => Oracle.fRange table (spanAt (x i) (g i))))
    (hP : Interval.Represents n P (fun i => evalinc table Sample.psi (g i))) (r : Recips) :
    Batch.Models n (linearPsi n v b p t f P r) (fun i => evalpsiLinear table (x i) (g i)) := by
  have q := hb.hull hv.restricted.point
  have h := Interval.constant n Cert.Large.half
  have hl := q.mul hf
  have z := ((Interval.constant n (C 1)).add hl.positive).flip r.l r.u
  have slope := joinEnds (h.mul z) h
  have deriv := slope.mul (hf.add (q.mul ht))
  refine (onDomain_correct hv ((hv.approximate hp deriv).thin hP) hP.ball).change ?_
  intro i _
  simp only [evalpsiLinear,clip,spanAt,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i hh; rw [Int.max_eq_left hh.1,Int.min_eq_left hh.2]
  · rfl

end FreeOrder.FullInfo.Packed
