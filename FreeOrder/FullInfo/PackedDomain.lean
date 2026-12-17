import FreeOrder.FullInfo.PackedCutoff

/-! Contraction of the height and the minimum accepted mass. The
integer square root and the binary search are verified by witnesses. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

structure Cubes where
  r : Interval
  a : Interval
  k : Interval
  b : Interval

structure Cubes.Valid (u : Cubes) (n : Nat) (f : Nat → Cube) : Prop where
  r : Interval.Represents n u.r (fun i => (f i).r)
  a : Interval.Represents n u.a (fun i => (f i).a)
  k : Interval.Represents n u.k (fun i => (f i).k)
  b : Interval.Represents n u.b (fun i => (f i).b)

def Cubes.get (u : Cubes) (i : Nat) : Cube :=
  ⟨u.r.get i,u.a.get i,u.k.get i,u.b.get i⟩

theorem Cubes.valid (u : Cubes) (n : Nat) : u.Valid n u.get :=
  ⟨Interval.represents _ _,Interval.represents _ _,Interval.represents _ _,Interval.represents _ _⟩

def Cubes.ok (u : Cubes) := u.r.ok && u.a.ok && u.k.ok && u.b.ok
variable {n : Nat} {u : Cubes} {f : Nat → Cube}

theorem Cubes.Valid.get (h : u.Valid n f) (ho : u.ok = true) : ∀ i < n, u.get i = f i := by
  simp only [Cubes.ok,Bool.and_eq_true] at ho
  intro i hi
  rw [Cubes.get,h.r.models ho.1.1.1 i hi,h.a.models ho.1.1.2 i hi,
    h.k.models ho.1.2 i hi,h.b.models ho.2 i hi]

theorem Number.Models.change {v : Number} {f g : Nat → Int} (h : Number.Models n v f)
    (he : ∀ i < n, f i = g i) : Number.Models n v g :=
  fun H i hi => (h H i hi).trans (he i hi)

def floorD (n : Nat) (a z : Interval) (r t : Recips) (w : Number) :=
  let q := Interval.mul n z z
  let one := Interval.lit n (C 1)
  let m := Interval.mul n
  let sub := Interval.sub n
  let add := Interval.add n
  let o := Number.lit n 1
  let zero := Number.lit n 0
  let limit := Number.lo n a.l (Number.lit n unit)
  let active := Number.add n q.u o
  let choose := Number.choose n active limit
  let x := m (sub one a) (Interval.recip n (sub one q) r.l r.u)
  let y := Newton.value n (choose x.u zero) w
  let den := m (m a (add one z)) (add one y.point)
  let hi := (m (sub a q) (Interval.recip n den t.l t.u)).l
  choose (Number.choose n o den.l hi zero) zero

theorem floorD_correct {a z : Interval} {g h : Nat → B}
    (ha : Interval.Represents n a g) (hz : Interval.Represents n z h)
    (r t : Recips) (w : Number) :
    Number.Models n (floorD n a z r t w) (fun i => minD (g i) (h i)) := by
  have q := hz.mul hz
  have one := Interval.constant n (C 1)
  have o := Number.literal n 1
  have zero := Number.literal n 0
  have limit := ha.1.lo (Number.literal n unit)
  have active := q.2.add o
  have x := (one.sub ha).mul ((one.sub q).recip r.l r.u)
  have y := Newton.value_correct (x.2.choose zero active limit) w
  have den := (ha.mul (one.add hz)).mul (one.add y.point)
  have high := ((ha.sub q).mul (den.recip t.l t.u)).1
  refine ((high.choose zero o den.1).choose zero active limit).change ?_
  intro i _
  dsimp only [minD]
  let Q := h i*h i
  by_cases he : Q.hi+1 ≤ min (g i).lo unit
  · have hl : Q.hi < (g i).lo ∧ Q.hi < unit := by omega
    have hh : 0 < (C 1-Q).lo := by
      change 0 < 1*unit-Q.hi
      omega
    have hr : (C 1-Q).recip = (C 1-Q).flip := by rw [B.recip,if_pos hh]
    simp only [Bool.and_eq_true,decide_eq_true_eq,show h i*h i = Q from rfl,he,hl.1,hl.2,
      hr,ite_true,and_self]
    split
    · rename_i ha'
      rw [B.recip,if_pos (by omega),if_pos (by omega)]
    · rename_i ha'
      rw [if_neg (by omega)]
  · have hl : ¬(Q.hi < (g i).lo ∧ Q.hi < unit) := by omega
    simp only [Bool.and_eq_true,decide_eq_true_eq,show h i*h i = Q from rfl,he,hl,ite_false]

def RegionV (c : Nat → Sample) (b : Cube) := evalvRange c b.r
def ArgL (c : Nat → Sample) (b : Cube) := (C 1-b.a+RegionV c b*RegionV c b).hi
def ArgR (c : Nat → Sample) (b : Cube) := (b.a+RegionV c b*RegionV c b).hi
def RegionHR (c : Nat → Sample) (b : Cube) : B :=
  ⟨evalcutoff c (ArgL c b),b.r.hi-evalcutoff c (ArgR c b)⟩
def RegionK (c : Nat → Sample) (b : Cube) := b.k.meet (RegionHR c b*b.a.flip)
def RegionH (c : Nat → Sample) (b : Cube) := (RegionHR c b).meet (b.a*RegionK c b)
def RegionR (c : Nat → Sample) (b : Cube) := (b.r-RegionH c b).pos

structure Contracted where
  k : Interval
  h : Interval
  w : Interval
  R : Interval

def contract (n : Nat) (u : Cubes) (v : Interval) (l h : Number) (r : Recips) :=
  let hr := Interval.mk l (Number.sub n u.r.u h)
  let k := Interval.meet n u.k (Interval.mul n hr (Interval.flip n u.a r.l r.u))
  let m := Interval.meet n hr (Interval.mul n u.a k)
  Contracted.mk k m (Interval.mul n v k) (Interval.positive n (Interval.sub n u.r m))

structure Contracted.Valid (z : Contracted) (n : Nat) (c : Nat → Sample) (f : Nat → Cube) : Prop where
  k : Interval.Represents n z.k (fun i => RegionK c (f i))
  h : Interval.Represents n z.h (fun i => RegionH c (f i))
  w : Interval.Represents n z.w (fun i => RegionV c (f i)*RegionK c (f i))
  R : Interval.Represents n z.R (fun i => RegionR c (f i))

theorem contract_correct {c : Nat → Sample} {v : Interval} {l h : Number}
    (hu : u.Valid n f) (hv : Interval.Represents n v (fun i => RegionV c (f i)))
    (hl : Number.Models n l (fun i => evalcutoff c (ArgL c (f i))))
    (hh : Number.Models n h (fun i => evalcutoff c (ArgR c (f i)))) (r : Recips) :
    (contract n u v l h r).Valid n c f := by
  have hr := pairEnds hl (hu.r.2.sub hh)
  have k := hu.k.meet (hr.mul (hu.a.flip r.l r.u))
  have h' := hr.meet (hu.a.mul k)
  exact ⟨k,h',hv.mul k,(hu.r.sub h').positive⟩

end FreeOrder.FullInfo.Packed
