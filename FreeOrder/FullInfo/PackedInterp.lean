import FreeOrder.FullInfo.PackedTable
/-! Point and range interpolation for the common discount and rank
coordinates. Each entry is checked against the already certified
discrete table using lane-wise permutations. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

def bias (n x : Nat) := x + zeroVec n

theorem bias_get {n x i : Nat} (hi : i < n) (h : bounded n 60 x = true) :
    signed (bias n x) i = (lane x i:Int) := by
  rw [signed,bias,lane_add,zeroVec,lane_shift hi (by decide +kernel)]
  · omega
  intro j hj
  have h' := Nat.lt_of_le_of_lt hj hi
  rw [zeroVec,lane_shift h' (by decide +kernel)]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt (lane_bounded h' (by decide +kernel) h)) _)
    (by decide +kernel)

theorem prices {n : Nat} {d : Columns} (h : d.Valid n)
    (hl : bounded n 60 d.lower = true) (hu : bounded n 60 d.upper = true) :
    Encodes n d.keys (bias n d.lower) (fun j => (row make j).U.lo) ∧
    Encodes n d.keys (bias n d.upper) (fun j => (row make j).U.hi) := by
  constructor <;> intro i hi <;> dsimp only
  · rw [(h i hi).2.1,bias_get hi hl]; rfl
  · rw [(h i hi).2.1,bias_get hi hu]; rfl

theorem discounts {n l u a b : Nat} {d : Columns} (h : d.Valid n)
    (hv : discountOK d n l u a b = true) :
    Encodes n d.keys (bias n l) (fun j => (row make j).v.lo) ∧
    Encodes n d.keys (bias n u) (fun j => (row make j).v.hi) := by
  have he {i : Nat} (hi : i < n) := discount_get h hv hi
  simp only [discountOK,vLo,vHi,Bool.and_eq_true] at hv
  constructor <;> intro i hi <;> dsimp only
  · rw [he hi,bias_get hi hv.1.1.1.2]; rfl
  · rw [he hi,bias_get hi hv.1.2.1.1.1.2]; rfl

namespace Number
def fractional (n : Nat) (x : Number) : Number :=
  ⟨bias n (keep n 28 x.bits), x.ok && leVec n (zeroVec n) x.bits &&
    bounded n 60 (keep n 28 x.bits)⟩

theorem Models.fractional {n : Nat} {x : Number} {f : Nat → Int} (h : Models n x f) :
    Models n (fractional n x) (fun i => f i - knot (index (f i))) := by
  intro H i hi
  simp only [Number.fractional,Bool.and_eq_true] at H
  obtain ⟨⟨hx,hn⟩,hb⟩ := H
  have hnn := lane_le hi hn
  rw [zeroVec,lane_shift hi (by decide +kernel)] at hnn
  have he := h hx i hi
  change signed (bias n (keep n 28 x.bits)) i = f i - knot (index (f i))
  rw [bias_get hi hb,lane_keep hi (by decide +kernel),← he]
  unfold get signed index segmentSize knot unit offset steps
  unfold offset at hnn
  omega

def point (x : Number) : Interval := ⟨x,x⟩
theorem Models.point {n : Nat} {x : Number} {f : Nat → Int} (h : Models n x f) :
    Interval.Represents n x.point (fun i => pt (f i)) := ⟨h,h⟩

end Number

def interpolate (n : Nat) (x : Number) (v : Interval) :=
  let u := (Number.fractional n x).point
  let q := Interval.mul n (Interval.mul n (Interval.lit n Cert.Large.half) u) u
  let g := Interval.add n (Interval.sub n (Interval.lit n (C 1)) u)
    ⟨Number.lit n 0,q.u⟩
  Interval.meet n (Interval.lit n ⟨0,unit⟩) (Interval.mul n v g)

variable {cache : Nat → Sample}

theorem interpolate_sound {n : Nat} {x : Number} {b : Interval} {f : Nat → Int}
    (hx : Number.Models n x f)
    (hb : Interval.Represents n b (fun i => (cache (index (f i))).v))
    (hr : ∀ i < n, 0 ≤ f i ∧ index (f i) ≤ emax) :
    Interval.Represents n (interpolate n x b) (fun i => evalvPoint cache (f i)) := by
  have u := (hx.fractional).point
  have q := ((Interval.constant n Cert.Large.half).mul u).mul u
  let g := fun i => (C 1 - pt (f i - knot (index (f i)))) +
    (⟨0,(Cert.Large.half * pt (f i-knot (index (f i))) * pt (f i-knot (index (f i)))).hi⟩ : B)
  have aux := ((Interval.constant n (C 1)).sub u)
  have hg := aux.add (b := ⟨Number.lit n 0,
    (Interval.mul n (Interval.mul n (Interval.lit n Cert.Large.half)
      (Number.fractional n x).point) (Number.fractional n x).point).u⟩)
    (g := fun i => ⟨0,(Cert.Large.half * pt (f i-knot (index (f i))) *
      pt (f i-knot (index (f i)))).hi⟩) ⟨Number.literal n 0,q.2⟩
  have hh := (Interval.constant n ⟨0,unit⟩).meet (hb.mul hg)
  have he (i : Nat) (hi : i < n) :
      evalvPoint cache (f i) = (B.mk 0 unit).meet ((cache (index (f i))).v * g i) := by
    rw [evalvPoint,if_neg (by simp [(hr i hi).1,(hr i hi).2])]
    rfl
  constructor
  · intro h i hi
    exact (hh.1 h i hi).trans (congrArg B.lo (he i hi).symm)
  · intro h i hi
    exact (hh.2 h i hi).trans (congrArg B.hi (he i hi).symm)


def cdfAt (n : Nat) (x : Number) (v : Interval) :=
  let one := Interval.lit n (C 1)
  Interval.meet n (Interval.lit n ⟨0,unit⟩)
    (Interval.sub n one (Interval.mul n (Interval.add n one x.point) (interpolate n x v)))

theorem cdfAt_sound {n : Nat} {x : Number} {b : Interval} {f : Nat → Int}
    (hx : Number.Models n x f)
    (hb : Interval.Represents n b (fun i => (cache (index (f i))).v))
    (hr : ∀ i < n, 0 ≤ f i ∧ index (f i) ≤ emax) :
    Interval.Represents n (cdfAt n x b) (fun i => evalFPoint cache (f i)) := by
  have one := Interval.constant n (C 1)
  have hi := interpolate_sound hx hb hr
  exact (Interval.constant n ⟨0,unit⟩).meet (one.sub ((one.add hx.point).mul hi))

def discRange (n : Nat) (x low high : Interval) :=
  Interval.mk (interpolate n x.u high).l (interpolate n x.l low).u

def coordRange (n : Nat) (x low high : Interval) :=
  Interval.mk (cdfAt n x.l low).l (cdfAt n x.u high).u

theorem joinEnds {n : Nat} {a b : Interval} {f g : Nat → B}
    (ha : Interval.Represents n a f) (hb : Interval.Represents n b g) :
    Interval.Represents n ⟨a.l,b.u⟩ (fun i => ⟨(f i).lo,(g i).hi⟩) := ⟨ha.1,hb.2⟩

theorem discRange_sound {n : Nat} {x low high : Interval} {f : Nat → B}
    (hx : Interval.Represents n x f)
    (hl : Interval.Represents n low (fun i => (cache (index (f i).lo)).v))
    (hu : Interval.Represents n high (fun i => (cache (index (f i).hi)).v))
    (hr : ∀ i < n, 0 ≤ (f i).lo ∧ index (f i).lo ≤ emax)
    (hs : ∀ i < n, 0 ≤ (f i).hi ∧ index (f i).hi ≤ emax) :
    Interval.Represents n (discRange n x low high) (fun i => evalvRange cache (f i)) ∧
    Interval.Represents n (coordRange n x low high) (fun i => Oracle.FRange cache (f i)) :=
  ⟨joinEnds (interpolate_sound hx.2 hu hs) (interpolate_sound hx.1 hl hr),
   joinEnds (cdfAt_sound hx.1 hl hr) (cdfAt_sound hx.2 hu hs)⟩

def keysAt (n : Nat) (x : Number) := down n 28 (natural n x.bits)
def keyOK (n : Nat) (x : Number) :=
  x.ok && bounded n 60 x.bits && leVec n (zeroVec n) x.bits && decide (zeroVec n ≤ x.bits) &&
    leVec n (keysAt n x) (shift n emax)

theorem keysAt_sound {n : Nat} {x : Number} {f : Nat → Int}
    (hx : Number.Models n x f) (h : keyOK n x = true) :
    ∀ i < n, lane (keysAt n x) i = index (f i) ∧ 0 ≤ f i ∧ index (f i) ≤ emax := by
  simp only [keyOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hv,_⟩,hl⟩,hm⟩,hs⟩ := h
  intro i hi
  have he := hx hv i hi
  have hn := lane_le hi hl
  rw [zeroVec,lane_shift hi (by decide +kernel)] at hn
  have hk : lane (keysAt n x) i = index (f i) := by
    rw [keysAt,lane_down hi (by decide +kernel),natural,lane_sub
      (fun j hj => lane_le (Nat.lt_of_le_of_lt hj hi) hl) hm,
      zeroVec,lane_shift hi (by decide +kernel),← he]
    unfold index segmentSize steps unit Number.get signed
    omega
  have hh := lane_le hi hs
  rw [hk,lane_shift hi (by decide +kernel)] at hh
  exact ⟨hk,he ▸ (show 0 ≤ x.get i by unfold Number.get signed;omega),hh⟩

end FreeOrder.FullInfo.Packed
