import FreeOrder.FullInfo.PackedSign
namespace FreeOrder.FullInfo.Packed
open Cert

namespace Number
def two (n : Nat) := lit n (unit/2)
def midpoint (n : Nat) (x y : Number) := mul n (add n x y) (two n)
def radius (n : Nat) (x y : Number) :=
  let m := midpoint n x y
  hi n (sub n m x) (sub n y m)

variable {n : Nat} {a b : Number} {f g : Nat → Int}

theorem Models.midpoint (h : Models n a f) (k : Models n b g) :
    Models n (midpoint n a b) (fun i => (f i+g i)/2) := by
  intro H i hi
  refine ((h.add k).mul (literal n (unit/2)) H i hi).trans ?_
  dsimp only
  unfold unit
  omega

theorem Models.radius (h : Models n a f) (k : Models n b g) :
    Models n (radius n a b) (fun i => (B.mk (f i) (g i)).radius) :=
  ((h.midpoint k).sub h).hi (k.sub (h.midpoint k))

end Number

namespace Interval

variable {n : Nat} {a b : Interval} {f g : Nat → B}

def center (n : Nat) (x : Interval) := Number.midpoint n x.l x.u
def rad (n : Nat) (x : Interval) := Number.radius n x.l x.u
def span (n : Nat) (x : Interval) := Number.sub n x.u x.l

def ball (n : Nat) (a : Interval) : Batch :=
  let z := zeroVec n
  let c := center n a
  let e := rad n a
  ⟨⟨c.bits,z,z,z,z,e.bits⟩,c.ok && e.ok⟩

theorem Represents.ball (h : Represents n a f) :
    Batch.Models n (ball n a) (fun i => A.ball (f i)) := by
  intro H i hi
  obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp H
  have hz : signed (zeroVec n) i = 0 := valAt_get (a:=0) hi (by decide +kernel)
  simp only [Batch.projectAt,Interval.ball,Aff.get,hz,A.ball]
  exact A.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr
    ⟨h.1.midpoint h.2 hc i hi,rfl,rfl,rfl,rfl,h.1.radius h.2 hr i hi⟩

def varX (n : Nat) (a : Interval) : Batch :=
  let z := zeroVec n
  let c := center n a
  let e := rad n a
  ⟨⟨c.bits,e.bits,z,z,z,z⟩,c.ok && e.ok⟩

theorem Represents.varX (h : Represents n a f) :
    Batch.Models n (varX n a) (fun i => A.varX (f i)) := by
  intro H i hi
  obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp H
  have hz : signed (zeroVec n) i = 0 := valAt_get (a:=0) hi (by decide +kernel)
  simp only [Batch.projectAt,Interval.varX,Aff.get,hz,A.varX]
  exact A.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr
    ⟨h.1.midpoint h.2 hc i hi,h.1.radius h.2 hr i hi,rfl,rfl,rfl,rfl⟩

def varY (n : Nat) (a : Interval) : Batch :=
  let z := zeroVec n
  let c := center n a
  let e := rad n a
  ⟨⟨c.bits,z,e.bits,z,z,z⟩,c.ok && e.ok⟩

theorem Represents.varY (h : Represents n a f) :
    Batch.Models n (varY n a) (fun i => A.varY (f i)) := by
  intro H i hi
  obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp H
  have hz : signed (zeroVec n) i = 0 := valAt_get (a:=0) hi (by decide +kernel)
  simp only [Batch.projectAt,Interval.varY,Aff.get,hz,A.varY]
  exact A.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr
    ⟨h.1.midpoint h.2 hc i hi,rfl,h.1.radius h.2 hr i hi,rfl,rfl,rfl⟩

def varZ (n : Nat) (a : Interval) : Batch :=
  let z := zeroVec n
  let c := center n a
  let e := rad n a
  ⟨⟨c.bits,z,z,e.bits,z,z⟩,c.ok && e.ok⟩

theorem Represents.varZ (h : Represents n a f) :
    Batch.Models n (varZ n a) (fun i => A.varZ (f i)) := by
  intro H i hi
  obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp H
  have hz : signed (zeroVec n) i = 0 := valAt_get (a:=0) hi (by decide +kernel)
  simp only [Batch.projectAt,Interval.varZ,Aff.get,hz,A.varZ]
  exact A.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr
    ⟨h.1.midpoint h.2 hc i hi,rfl,rfl,h.1.radius h.2 hr i hi,rfl,rfl⟩

def varU (n : Nat) (a : Interval) : Batch :=
  let z := zeroVec n
  let c := center n a
  let e := rad n a
  ⟨⟨c.bits,z,z,z,e.bits,z⟩,c.ok && e.ok⟩

theorem Represents.varU (h : Represents n a f) :
    Batch.Models n (varU n a) (fun i => A.varU (f i)) := by
  intro H i hi
  obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp H
  have hz : signed (zeroVec n) i = 0 := valAt_get (a:=0) hi (by decide +kernel)
  simp only [Batch.projectAt,Interval.varU,Aff.get,hz,A.varU]
  exact A.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr
    ⟨h.1.midpoint h.2 hc i hi,rfl,rfl,rfl,h.1.radius h.2 hr i hi,rfl⟩

end Interval
namespace Batch
variable {a b : Batch} {n : Nat} {f g : Nat → A}
def centerField (a : Batch) := field a Aff.c
def radius (n : Nat) (a : Batch) : Number := ⟨Aff.radius n a.v,a.ok && Aff.radiusOK n a.v⟩
def box (n : Nat) (a : Batch) : Interval :=
  ⟨Number.sub n a.centerField (radius n a),Number.add n a.centerField (radius n a)⟩

theorem Models.centerField (h : Models n a f) :
    Number.Models n (centerField a) (fun i => (f i).c) :=
  fun hv i hi => congrArg A.c (h hv i hi)

theorem Models.radius (h : Models n a f) :
    Number.Models n (radius n a) (fun i => (f i).rad) := by
  intro H i hi
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp H
  exact (Aff.radius_get hi hb).trans (congrArg A.rad (h ha i hi))

theorem Models.box (h : Models n a f) : Interval.Represents n (box n a) (fun i => (f i).box) :=
  ⟨h.centerField.sub h.radius,h.centerField.add h.radius⟩

def choose (n : Nat) (u v : Number) (a b : Batch) : Batch :=
  let mask := bitsAt n (flag n u.bits v.bits) 127
  ⟨selectAff n mask a.v b.v, u.ok && v.ok && cmpOK n u.bits v.bits && a.ok && b.ok⟩

theorem Models.choose {u v : Number} {x y : Nat → Int}
    (ha : Models n a f) (hb : Models n b g) (hu : Number.Models n u x) (hv : Number.Models n v y) :
    Models n (choose n u v a b) (fun i => if x i ≤ y i then f i else g i) := by
  intro h i hi
  simp only [Batch.choose,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  have he (j : Nat) (hj : j < n) : lane (bitsAt n (flag n u.bits v.bits) 127) j =
      if decide (x j ≤ y j) then 1 else 0 := by
    rw [lane_bitsAt hj (by decide +kernel),flag_bit hj h3,← hu h1 j hj,← hv h2 j hj]
    simp only [Number.get,signed,decide_eq_true_eq]
    split <;> split <;> omega
  refine (selectAff_get (f:=fun j => decide (x j ≤ y j)) hi he a.v b.v).trans ?_
  simp only [decide_eq_true_eq]
  split
  · exact ha h4 i hi
  · exact hb h5 i hi

def approximate (n : Nat) (a : Batch) (q slope : Interval) :=
  add n (Interval.ball n q) (mul n (sub n a (scalarVec n a.centerField)) (Interval.ball n slope))

theorem Models.approximate {q slope : Interval} {v w : Nat → B} (h : Models n a f)
    (hq : Interval.Represents n q v) (hs : Interval.Represents n slope w) :
    Models n (approximate n a q slope) (fun i => (f i).approx (v i) (w i)) :=
  hq.ball.add ((h.sub (scalarVec_correct h.centerField)).mul hs.ball)

def thin (n : Nat) (a : Batch) (r : Interval) :=
  choose n (radius n a) (Interval.span n r) a (Interval.ball n r)

theorem Models.thin {r : Interval} {v : Nat → B} (h : Models n a f)
    (hr : Interval.Represents n r v) :
    Models n (thin n a r) (fun i => (f i).thin (v i)) := by
  intro H i hi
  refine (h.choose hr.ball h.radius (hr.2.sub hr.1) H i hi).trans ?_
  simp only [A.thin,B.width]
  split <;> split <;> first | rfl | omega

structure InverseHint where
  lower : Nat
  upper : Nat
  lc : Nat
  uc : Nat

def inverse (n : Nat) (a : Batch) (x : Interval) (r : InverseHint) :=
  let u := Interval.flip n x r.lower r.upper
  let t := Interval.mk a.centerField a.centerField
  let p := Interval.mk (Number.hi n t.l (Number.lit n 1)) (Number.hi n t.u (Number.lit n 1))
  let c := Interval.flip n p r.lc r.uc
  let v := approximate n a c (Interval.neg n (Interval.mul n c u))
  let s := Interval.ball n u
  let twice := Number.add n (radius n a) (radius n a)
  choose n (Number.lit n 1) a.centerField (choose n twice a.centerField v s) s

theorem Models.inverse {r : Interval} {v : Nat → B} (h : Models n a f)
    (hr : Interval.Represents n r v) (w : InverseHint) :
    Models n (inverse n a r w) (fun i => (f i).inverse (v i)) := by
  let p := Interval.mk (Number.hi n a.centerField (Number.lit n 1))
    (Number.hi n a.centerField (Number.lit n 1))
  have hp : Interval.Represents n p (fun i => B.pt (max (f i).c 1)) :=
    ⟨h.centerField.hi (Number.literal n _),h.centerField.hi (Number.literal n _)⟩
  have hu := hr.flip w.lower w.upper
  have hc := hp.flip w.lc w.uc
  have hv := h.approximate hc (hc.mul hu).neg
  have hm := hv.choose hu.ball (h.radius.add h.radius) h.centerField
  have hfull := hm.choose hu.ball (Number.literal n 1) h.centerField
  intro H i hi
  refine (hfull H i hi).trans ?_
  simp only [A.inverse,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hl : 1 ≤ (f i).c
  · rw [if_pos hl,Int.max_eq_left hl]
    split <;> split <;> first | rfl | omega
  · rw [if_neg hl,if_neg (by omega)]

def squash (n : Nat) (a : Batch) (x : Interval) (r : InverseHint) :=
  let one := literal n unit
  let t := Interval.mk (Number.hi n (Number.lit n 0) x.l) (Number.hi n (Number.lit n 0) x.u)
  sub n one (inverse n (add n one a) (Interval.add n (Interval.lit n (B.C 1)) t) r)

theorem Models.squash {r : Interval} {v : Nat → B} (h : Models n a f)
    (hr : Interval.Represents n r v) (w : InverseHint) :
    Models n (squash n a r w) (fun i => (f i).squash (v i)) := by
  let t := Interval.mk (Number.hi n (Number.lit n 0) r.l) (Number.hi n (Number.lit n 0) r.u)
  have hp : Interval.Represents n t (fun i => (v i).pos) :=
    ⟨(Number.literal n 0).hi hr.1,(Number.literal n 0).hi hr.2⟩
  have one := lit n unit
  exact one.sub ((one.add h).inverse ((Interval.constant n (B.C 1)).add hp) w)

end Batch
end FreeOrder.FullInfo.Packed
