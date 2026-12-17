import FreeOrder.FullInfo.PackedVars
/-! Conditional bounds in the large-weight tests. All branch decisions are
made separately in each lane. A positive surrogate denominator is used in
the inactive branch of a reciprocal. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle
namespace Number
variable {n : Nat} {a b u v : Number} {f g x y : Nat → Int}

def choose (n : Nat) (u v a b : Number) : Number :=
  ⟨pick n u.bits v.bits a.bits b.bits,
    u.ok && v.ok && a.ok && b.ok && pickOK n u.bits v.bits b.bits⟩

theorem Models.choose (ha : Models n a f) (hb : Models n b g)
    (hu : Models n u x) (hv : Models n v y) :
    Models n (choose n u v a b) (fun i => if x i ≤ y i then f i else g i) := by
  intro H i hi
  simp only [Number.choose,Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨hu',hv'⟩,ha'⟩,hb'⟩,h⟩ := H
  dsimp only
  rw [← hu hu' i hi,← hv hv' i hi,← ha ha' i hi,← hb hb' i hi]
  simp only [get,Number.choose,signed,pick_lane hi h]
  split <;> split <;> omega

end Number
namespace Interval
variable {n : Nat} {a b : Interval} {f g : Nat → B}

def choose (n : Nat) (u v : Number) (a b : Interval) :=
  Interval.mk (Number.choose n u v a.l b.l) (Number.choose n u v a.u b.u)

theorem Represents.choose {u v : Number} {x y : Nat → Int} (ha : Represents n a f)
    (hb : Represents n b g) (hu : Number.Models n u x) (hv : Number.Models n v y) :
    Represents n (choose n u v a b) (fun i => if x i ≤ y i then f i else g i) := by
  constructor
  · intro H i hi
    refine (ha.1.choose hb.1 hu hv H i hi).trans ?_
    dsimp only
    split <;> rfl
  · intro H i hi
    refine (ha.2.choose hb.2 hu hv H i hi).trans ?_
    dsimp only
    split <;> rfl

def positive (n : Nat) (a : Interval) :=
  Interval.mk (Number.hi n (Number.lit n 0) a.l) (Number.hi n (Number.lit n 0) a.u)
theorem Represents.positive (h : Represents n a f) :
    Represents n (positive n a) (fun i => (f i).pos) :=
  ⟨(Number.literal n 0).hi h.1,(Number.literal n 0).hi h.2⟩

def minimum (n : Nat) (a b : Interval) :=
  Interval.mk (Number.lo n a.l b.l) (Number.lo n a.u b.u)
theorem Represents.minimum (h : Represents n a f) (k : Represents n b g) :
    Represents n (minimum n a b) (fun i => infB (f i) (g i)) := ⟨h.1.lo k.1,h.2.lo k.2⟩

def maximum (n : Nat) (a b : Interval) :=
  Interval.mk (Number.hi n a.l b.l) (Number.hi n a.u b.u)
theorem Represents.maximum (h : Represents n a f) (k : Represents n b g) :
    Represents n (maximum n a b) (fun i => supB (f i) (g i)) := ⟨h.1.hi k.1,h.2.hi k.2⟩

def enclosure (n : Nat) (a : Interval) := meet n (lit n ⟨0,unit⟩) a
theorem Represents.enclosure (h : Represents n a f) :
    Represents n (enclosure n a) (fun i => (f i).pct) :=
  (constant n ⟨0,unit⟩).meet h

def safe (n : Nat) (a : Interval) :=
  choose n (Number.lit n 1) a.l a (lit n (C 1))

def recip (n : Nat) (a : Interval) (l u : Nat) := choose n (Number.lit n 1) a.l
  (flip n (safe n a) l u) (lit n ⟨0,16*unit⟩)

theorem Represents.safe (h : Represents n a f) :
    Represents n (safe n a) (fun i => if 1 ≤ (f i).lo then f i else C 1) :=
  h.choose (constant n (C 1)) (Number.literal n 1) h.1

theorem Represents.recip (h : Represents n a f) (l u : Nat) :
    Represents n (recip n a l u) (fun i => (f i).recip) := by
  have hv := (h.safe.flip l u).choose (constant n ⟨0,16*unit⟩) (Number.literal n 1) h.1
  have eq (i : Nat) : (if 1 ≤ (f i).lo then (if 1 ≤ (f i).lo then f i else C 1).flip
      else ⟨0,16*unit⟩) = (f i).recip := by
    rw [B.recip]
    by_cases hh : 1 ≤ (f i).lo
    · rw [if_pos hh,if_pos hh,if_pos (by omega)]
    · rw [if_neg hh,if_neg (by omega)]
  exact ⟨fun H i hi => (hv.1 H i hi).trans (congrArg B.lo (eq i)),
    fun H i hi => (hv.2 H i hi).trans (congrArg B.hi (eq i))⟩

def share (n : Nat) (a b : Interval) (l u : Nat) :=
  choose n (Number.lit n 1) b.l (enclosure n (mul n a (recip n b l u))) (lit n ⟨0,unit⟩)

theorem Represents.share (h : Represents n a f) (k : Represents n b g) (l u : Nat) :
    Represents n (share n a b l u) (fun i => (f i).share (g i)) := by
  have hv := (h.mul (k.recip l u)).enclosure.choose (constant n ⟨0,unit⟩) (Number.literal n 1) k.1
  have eq (i : Nat) : (if 1 ≤ (g i).lo then (f i*(g i).recip).pct
      else ⟨0,unit⟩) = (f i).share (g i) := by
    rw [B.share,B.recip]
    split
    · rw [if_pos (by omega),if_pos (by omega)]
    · rw [if_neg (by omega)]
  exact ⟨fun H i hi => (hv.1 H i hi).trans (congrArg B.lo (eq i)),
    fun H i hi => (hv.2 H i hi).trans (congrArg B.hi (eq i))⟩

def polyQ (n : Nat) (p : Panel) (y : Interval) :=
  let step := fun k a => add n (lit n (pt k)) (mul n y a)
  step p.q0 (step p.q1 (step p.q2 (lit n (pt p.q3))))

theorem Represents.polyQ (h : Represents n a f) (p : Panel) :
    Represents n (polyQ n p a) (fun i => p.qB (f i)) :=
  (constant n (pt p.q0)).add (h.mul ((constant n (pt p.q1)).add
    (h.mul ((constant n (pt p.q2)).add (h.mul (constant n (pt p.q3)))))))

def derivQ (n : Nat) (p : Panel) (y : Interval) :=
  let step := fun k a => add n (lit n (pt k)) (mul n y a)
  step p.q1 (step (2*p.q2) (lit n (pt (3*p.q3))))

theorem Represents.derivQ (h : Represents n a f) (p : Panel) :
    Represents n (derivQ n p a) (fun i => p.qD (f i)) :=
  (constant n (pt p.q1)).add (h.mul ((constant n (pt (2*p.q2))).add
    (h.mul (constant n (pt (3*p.q3))))))

end Interval

namespace Batch
variable {n : Nat} {a : Batch} {f : Nat → A}

def scale (n : Nat) (x : Int) (a : Batch) := mul n (literal n x) a
theorem Models.scale (h : Models n a f) (x : Int) :
    Models n (scale n x a) (fun i => A.scale x (f i)) :=
  fun H i hi => ((lit n x).mul h H i hi).trans (scalar_mul_aff x (f i))

theorem Models.twice (h : Models n a f) :
    Models n (Batch.add n a a) (fun i => A.times 2 (f i)) := by
  intro H i hi
  refine (h.add h H i hi).trans ?_
  change A.add (f i) (f i) = _
  simp only [A.add,A.times,mag,A.mk.injEq]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by split <;> omega⟩

def positive (n : Nat) (a : Batch) :=
  let b := box n a
  let z := Number.lit n 0
  choose n z b.l a (choose n b.u z (literal n 0) (Interval.ball n (Interval.positive n b)))

theorem Models.positive (h : Models n a f) :
    Models n (positive n a) (fun i => (f i).positive) :=
  h.choose ((lit n 0).choose h.box.positive.ball h.box.2 (Number.literal n 0))
    (Number.literal n 0) h.box.1

def polyQ (n : Nat) (p : Panel) (y : Batch) :=
  let step := fun k a => add n (literal n k) (mul n y a)
  step p.q0 (step p.q1 (step p.q2 (literal n p.q3)))

theorem Models.polyQ (h : Models n a f) (p : Panel) :
    Models n (polyQ n p a) (fun i => p.q (f i)) :=
  (lit n p.q0).add (h.mul ((lit n p.q1).add
    (h.mul ((lit n p.q2).add (h.mul (lit n p.q3))))))

end Batch
end FreeOrder.FullInfo.Packed
