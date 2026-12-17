import FreeOrder.FullInfo.PackedSlope

/-! The two exponents in the survival bound are evaluated separately.
Both use the same verified value of the price integral. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

structure Recips where
  l : Nat
  u : Nat

def weight (n : Nat) (f : Number) (r : Recips) :=
  let a := Interval.sub n (Interval.lit n (C 1+alpha)) f.point
  Interval.sub n (Interval.recip n a r.l r.u) (Interval.mul n (Interval.lit n tau) f.point)

theorem weight_correct {n : Nat} {f : Number} {g : Nat → Int}
    (hf : Number.Models n f g) (r : Recips) :
    Interval.Represents n (weight n f r) (fun i => M (pt (g i))) :=
  (((Interval.constant n (C 1+alpha)).sub hf.point).recip r.l r.u).sub
    ((Interval.constant n tau).mul hf.point)

def weightRange (n : Nat) (f : Interval) (r t : Recips) :=
  Interval.mk (weight n f.l r).l (weight n f.u t).u

theorem weightRange_correct {n : Nat} {f : Interval} {g : Nat → B}
    (hf : Interval.Represents n f g) (r t : Recips) :
    Interval.Represents n (weightRange n f r t) (fun i => MRange (g i)) :=
  joinEnds (weight_correct hf.1 r) (weight_correct hf.2 t)

def integralW (n : Nat) (j : Kind) (w : Interval) :=
  let h := Interval.lit n Cert.Large.half
  if j.pre then Interval.mul n (Interval.mul n h w) w else Interval.sub n w h

def intW (j : Kind) (s : Local) :=
  if j.pre then Cert.Large.half*s.W*s.W else s.W-Cert.Large.half

theorem integralW_correct {n : Nat} {w : Interval} {s : Nat → Local}
    (hw : Interval.Represents n w (fun i => (s i).W)) (j : Kind) :
    Interval.Represents n (integralW n j w) (fun i => intW j (s i)) := by
  have h := Interval.constant n Cert.Large.half
  cases j with
  | small | long => exact (h.mul hw).mul hw
  | post => exact hw.sub h

def minRate (n : Nat) (v u : Interval) (r : Recips) :=
  let g := Number.lit n (C 1+alpha).recip.lo
  let m := Interval.sub n (Interval.lit n (C 1-rat 1 4*tau)) (Interval.mul n v u)
  let d := Interval.recip n (Interval.sub n (Interval.lit n (C 1)) v) r.l r.u
  Number.choose n v.u (Number.lit n (unit-1)) (Number.hi n g (Interval.mul n m d).l) g

def minRateAt (s : Local) : Int :=
  let g := (C 1+alpha).recip.lo
  let u := evalinc table Sample.U s.box.r
  if s.v.hi < unit then
    max g (((C 1-rat 1 4*tau-s.v*u)*(C 1-s.v).flip).lo) else g

theorem minRate_correct {n : Nat} {v u : Interval} {s : Nat → Local}
    (hv : Interval.Represents n v (fun i => (s i).v))
    (hu : Interval.Represents n u (fun i => evalinc table Sample.U (s i).box.r)) (r : Recips) :
    Number.Models n (minRate n v u r) (fun i => minRateAt (s i)) := by
  have g := Number.literal n (C 1+alpha).recip.lo
  have m := (Interval.constant n (C 1-rat 1 4*tau)).sub (hv.mul hu)
  have d := ((Interval.constant n (C 1)).sub hv).recip r.l r.u
  have a := (g.hi (m.mul d).1).choose g hv.2 (Number.literal n (unit-1))
  intro H i hi
  refine (a H i hi).trans ?_
  dsimp only [minRateAt]
  by_cases h : (s i).v.hi < unit
  · have e : (C 1-(s i).v).recip = (C 1-(s i).v).flip := by
      rw [B.recip,if_pos]
      change 0 < 1*unit-(s i).v.hi
      omega
    rw [if_pos h,if_pos (by omega),e]
  · rw [if_neg h,if_neg (by omega)]

def exponent (n : Nat) (j : Kind) (a w f : Interval) :=
  Interval.mul n a (Interval.add n (Interval.mul n f w)
    (Interval.mul n (Interval.lit n tau) (integralW n j w)))

def exponentAt (j : Kind) (s : Local) (f : B) := s.box.a*(f*s.W+tau*intW j s)

theorem exponent_correct {n : Nat} {w a f : Interval} {s : Nat → Local} {g : Nat → B}
    (hw : Interval.Represents n w (fun i => (s i).W))
    (ha : Interval.Represents n a (fun i => (s i).box.a))
    (hf : Interval.Represents n f g) (j : Kind) :
    Interval.Represents n (exponent n j a w f) (fun i => exponentAt j (s i) (g i)) :=
  ha.mul ((hf.mul hw).add ((Interval.constant n tau).mul (integralW_correct hw j)))

def survival (n : Nat) (x y : Number) (q r : Query) :=
  Interval.mk (interpolate n x q.value).l (interpolate n y r.value).u

theorem survival_correct {n : Nat} {x y : Number} {s : Nat → Local} {j : Kind}
    {w : Source} {q r : Query}
    (hx : Number.Models n x (fun i => (exponentAt j (s i) (MRange (s i).F)).hi))
    (hy : Number.Models n y (fun i => max 0 (exponentAt j (s i) (pt (minRateAt (s i)))).lo))
    (hw : w.Valid n Sample.v) (hq : q.checked n w x = true) (hr : r.checked n w y = true) :
    Interval.Represents n (survival n x y q r) (fun i => evalsurvival table j (s i)) :=
  joinEnds (Query.evaluation hw hx hq).1 (Query.evaluation hw hy hr).1

end FreeOrder.FullInfo.Packed
