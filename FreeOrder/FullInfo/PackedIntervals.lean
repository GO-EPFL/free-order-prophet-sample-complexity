import FreeOrder.FullInfo.PackedPrice
/-! Signed interval arithmetic for whole batches. The witnesses for
reciprocal fields are checked by multiplication. -/
namespace FreeOrder.FullInfo.Packed
open Cert
structure Interval where
  l : Number
  u : Number

namespace Interval
def get (x : Interval) (i : Nat) : B := ⟨x.l.get i,x.u.get i⟩
def ok (x : Interval) := x.l.ok && x.u.ok
def Models (n : Nat) (x : Interval) (f : Nat → B) :=
  x.ok = true → ∀ i < n, x.get i = f i

def lit (n : Nat) (x : B) := Interval.mk (Number.lit n x.lo) (Number.lit n x.hi)
def add (n : Nat) (x y : Interval) :=
  Interval.mk (Number.add n x.l y.l) (Number.add n x.u y.u)
def sub (n : Nat) (x y : Interval) :=
  Interval.mk (Number.sub n x.l y.u) (Number.sub n x.u y.l)
def neg (n : Nat) (x : Interval) := Interval.mk (Number.neg n x.u) (Number.neg n x.l)
def meet (n : Nat) (x y : Interval) :=
  Interval.mk (Number.hi n x.l y.l) (Number.lo n x.u y.u)
def hull (n : Nat) (x y : Interval) :=
  Interval.mk (Number.lo n x.l y.l) (Number.hi n x.u y.u)
def upperMul (n : Nat) (x y : Number) := Number.neg n (Number.mul n (Number.neg n x) y)
def mul (n : Nat) (x y : Interval) :=
  let l := Number.lo n
  let u := Number.hi n
  let m := Number.mul n
  let v := upperMul n
  Interval.mk (l (l (m x.l y.l) (m x.l y.u)) (l (m x.u y.l) (m x.u y.u)))
    (u (u (v x.l y.l) (v x.l y.u)) (u (v x.u y.l) (v x.u y.u)))

def flip (n : Nat) (x : Interval) (l u : Nat) :=
  Interval.mk ⟨l,x.u.ok && recipOK n x.u.bits l⟩ ⟨u,x.l.ok && upRecipOK n x.l.bits u⟩

variable {n : Nat} {a b : Interval} {f g : Nat → B}
theorem self (n : Nat) (a : Interval) : Models n a a.get := fun _ _ _ => rfl
theorem lift {l u : Number} (hl : Number.Models n l (fun i => (f i).lo))
    (hu : Number.Models n u (fun i => (f i).hi)) : Models n ⟨l,u⟩ f := by
  intro h i hi
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  rw [get,hl ha i hi,hu hb i hi]
theorem literal (n : Nat) (x : B) : Models n (lit n x) (fun _ => x) :=
  lift (Number.literal n x.lo) (Number.literal n x.hi)

def Represents (n : Nat) (a : Interval) (f : Nat → B) :=
  Number.Models n a.l (fun i => (f i).lo) ∧ Number.Models n a.u (fun i => (f i).hi)

theorem Represents.models (h : Represents n a f) : Models n a f := lift h.1 h.2
theorem represents (n : Nat) (a : Interval) : Represents n a a.get :=
  ⟨Number.self n _,Number.self n _⟩
theorem constant (n : Nat) (x : B) : Represents n (lit n x) (fun _ => x) :=
  ⟨Number.literal n _,Number.literal n _⟩
theorem Represents.add (h : Represents n a f) (k : Represents n b g) :
    Represents n (add n a b) (fun i => f i + g i) := ⟨h.1.add k.1,h.2.add k.2⟩
theorem Represents.sub (h : Represents n a f) (k : Represents n b g) :
    Represents n (sub n a b) (fun i => f i - g i) := ⟨h.1.sub k.2,h.2.sub k.1⟩
theorem Represents.neg (h : Represents n a f) :
    Represents n (neg n a) (fun i => -f i) := ⟨h.2.neg,h.1.neg⟩
theorem Represents.meet (h : Represents n a f) (k : Represents n b g) :
    Represents n (meet n a b) (fun i => (f i).meet (g i)) := ⟨h.1.hi k.1,h.2.lo k.2⟩
theorem Represents.hull (h : Represents n a f) (k : Represents n b g) :
    Represents n (hull n a b) (fun i => (f i).hull (g i)) := ⟨h.1.lo k.1,h.2.hi k.2⟩
theorem Represents.flip (h : Represents n a f) (l u : Nat) :
    Represents n (flip n a l u) (fun i => (f i).flip) := by
  constructor
  · intro H i hi
    obtain ⟨ha,hq⟩ := Bool.and_eq_true_iff.mp H
    change signed l i = unit*unit/(f i).hi
    rw [signed_recip hi hq]
    exact congrArg (fun x => unit*unit/x) (h.2 ha i hi)
  · intro H i hi
    obtain ⟨ha,hq⟩ := Bool.and_eq_true_iff.mp H
    change signed u i = -(-(unit*unit)/(f i).lo)
    rw [signed_upRecip hi hq]
    exact congrArg (fun x => -(-(unit*unit)/x)) (h.1 ha i hi)

theorem div_min (x y : Int) : min x y / unit = min (x/unit) (y/unit) := by
  have hp : 0 < unit := by decide +kernel
  rcases Int.le_total x y with h|h
  · rw [Int.min_eq_left h, Int.min_eq_left (Int.ediv_le_ediv hp h)]
  · rw [Int.min_eq_right h, Int.min_eq_right (Int.ediv_le_ediv hp h)]

theorem up_max (x y : Int) : -(-max x y / unit) = max (-(-x/unit)) (-(-y/unit)) := by
  have hp : 0 < unit := by decide +kernel
  rcases Int.le_total x y with h|h
  · rw [Int.max_eq_right h,Int.max_eq_right (Int.neg_le_neg (Int.ediv_le_ediv hp (Int.neg_le_neg h)))]
  · rw [Int.max_eq_left h,Int.max_eq_left (Int.neg_le_neg (Int.ediv_le_ediv hp (Int.neg_le_neg h)))]

theorem Represents.mul (h : Represents n a f) (k : Represents n b g) :
    Represents n (mul n a b) (fun i => f i * g i) := by
  constructor
  · intro H i hi
    have ho := ((h.1.mul k.1).lo (h.1.mul k.2)).lo ((h.2.mul k.1).lo (h.2.mul k.2))
    refine (ho H i hi).trans ?_
    change _ = min (min ((f i).lo*(g i).lo) ((f i).lo*(g i).hi))
                  (min ((f i).hi*(g i).lo) ((f i).hi*(g i).hi)) / unit
    simp only [div_min]
  · intro H i hi
    have ho := ((h.1.neg.mul k.1).neg.hi (h.1.neg.mul k.2).neg).hi
      ((h.2.neg.mul k.1).neg.hi (h.2.neg.mul k.2).neg)
    refine (ho H i hi).trans ?_
    change _ = -(-max (max ((f i).lo*(g i).lo) ((f i).lo*(g i).hi))
                  (max ((f i).hi*(g i).lo) ((f i).hi*(g i).hi)) / unit)
    simp only [up_max,Int.neg_mul]

end Interval
end FreeOrder.FullInfo.Packed
