import FreeOrder.FullInfo.PackedBasic

/-! Affine bounds used when the simpler payment test is inconclusive. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

variable {n : Nat} {s : Nat → Local} {d : LocalData} {b : Extra} {j : Kind}
    {v : State} {x : Nat → Vars}

structure AffineHint where
  first : Batch.InverseHint
  second : Batch.InverseHint

theorem Batch.Models.change {v : Batch} {f g : Nat → A} (h : Models n v f)
    (he : ∀ i < n, f i = g i) : Models n v g :=
  fun H i hi => (h H i hi).trans (he i hi)

def affineSwitch (n : Nat) (u f : Batch) (w : AffineHint) :=
  let a := Batch.sub n (Batch.add n (Batch.literal n unit) (Interval.ball n (Interval.lit n alpha))) u
  let k := Interval.maximum n (Batch.box n a) (Interval.lit n (rat 1 4))
  let T := Batch.inverse n a k w.first
  let m := Batch.mul n
  let g := Batch.sub n (m T T) (Batch.literal n tau.lo)
  let z := m (m g f) (Interval.ball n (Interval.lit n tau.flip))
  Batch.squash n z (Batch.box n z) w.second

theorem affineSwitch_correct {u f : Batch} {g k : Nat → A}
    (hu : Batch.Models n u g) (hf : Batch.Models n f k) (w : AffineHint) :
    Batch.Models n (affineSwitch n u f w) (fun i => switchBound (g i) (k i)) := by
  have a := ((Batch.lit n unit).add (Interval.constant n alpha).ball).sub hu
  have T := a.inverse (a.box.maximum (Interval.constant n (rat 1 4))) w.first
  have g := (T.mul T).sub (Batch.lit n tau.lo)
  have z := (g.mul hf).mul (Interval.constant n tau.flip).ball
  exact z.squash z.box w.second

def affineLeft (n : Nat) (v : State) (b : Extra) (d F z : Batch) (r : Batch.InverseHint)
    (a c e : AffineHint) :=
  let m := Batch.mul n
  let add := Batch.add n
  let sub := Batch.sub n
  let one := Batch.literal n unit
  let g := sub F d
  let f := m d (Batch.inverse n (m (sub v.r v.h) (sub one z)) (leftDen n b) r)
  let u := affineSwitch n d f a
  let w := affineSwitch n (add d (m g u)) f c
  let q := add d (m g (m (add one (add w w)) (Interval.ball n (Interval.lit n (rat 1 3)))))
  Batch.scale n (tau.lo/2) (m (m g g) (affineSwitch n q f e))

theorem affineLeft_correct {d F z : Batch} {g : Nat → A}
    (hv : v.Models n x) (hb : b.Valid n s) (hd : Batch.Models n d g)
    (hF : Batch.Models n F (fun i => evalFLinear table ((x i).r-(x i).h) (s i).R))
    (hz : Batch.Models n z (fun i => evalvLinear table ((x i).r-(x i).h) (s i).R))
    (h : Number.test n (Number.lit n 1) (leftDen n b).l = true)
    (r : Batch.InverseHint) (a c e : AffineHint) :
    Batch.Models n (affineLeft n v b d F z r a c e) (fun i => evalleft table (s i) (x i) (g i)) := by
  have hm := (Number.literal n 1).test hb.leftDen.1 h
  have one := Batch.lit n unit
  have gap := hF.sub hd
  have f := hd.mul (((hv.r.sub hv.h).mul (one.sub hz)).inverse hb.leftDen r)
  have u := affineSwitch_correct hd f a
  have w := affineSwitch_correct (hd.add (gap.mul u)) f c
  have q := hd.add (gap.mul ((one.add w.twice).mul (Interval.constant n (rat 1 3)).ball))
  have res := ((gap.mul gap).mul (affineSwitch_correct q f e)).scale (tau.lo/2)
  refine res.change ?_
  intro i hi
  have hh : 0 < (leftDenAt (s i)).lo := hm i hi
  unfold leftDenAt at hh
  simp only [evalleft,leftDenAt,hh,ite_true]
  rfl

def affineRight (n : Nat) (v : State) (d : LocalData) (g : Batch) (r : AffineHint) :=
  let m := Batch.mul n
  let y := m v.v (Batch.add n (Batch.literal n unit) v.r)
  let inv := Batch.inverse n y (rightDen n d) r.first
  let q := Batch.sub n (m v.H v.H) (Batch.literal n tau.lo)
  let u := m (m (m q v.w) inv) (Interval.ball n (Interval.lit n tau.flip))
  Batch.scale n (tau.lo/2) (m (m g g) (Batch.squash n u (Batch.box n u) r.second))

theorem affineRight_correct {g : Batch} {f : Nat → A} (hv : v.Models n x)
    (hd : d.Valid n s j) (hg : Batch.Models n g f)
    (h : Number.test n (Number.lit n 1) (rightDen n d).l = true) (r : AffineHint) :
    Batch.Models n (affineRight n v d g r) (fun i => right (s i) (x i) (f i)) := by
  have hm := (Number.literal n 1).test hd.rightDen.1 h
  have y := hv.v.mul ((Batch.lit n unit).add hv.r)
  have inv := y.inverse hd.rightDen r.first
  have q := (hv.H.mul hv.H).sub (Batch.lit n tau.lo)
  have u := ((q.mul hv.w).mul inv).mul (Interval.constant n tau.flip).ball
  have res := ((hg.mul hg).mul (u.squash u.box r.second)).scale (tau.lo/2)
  refine res.change ?_
  intro i hi
  have hh : 0 < (rightDenAt (s i)).lo := hm i hi
  unfold rightDenAt at hh
  simp only [right,rightDenAt,hh,ite_true]
  rfl

def effective (n : Nat) (j : Kind) (v : State) (b : Extra) : Batch :=
  if j.pre then Batch.thin n (Batch.sub n v.Y
    (Batch.mul n v.w (Batch.thin n (Batch.mul n v.h v.ph) b.L))) b.d
  else Interval.ball n b.d

def effectiveAt (j : Kind) (s : Local) (x : Vars) :=
  if j.pre then (x.Y-x.w*((x.h*x.ph).thin s.L)).thin s.d else A.ball s.d

theorem effective_correct (hv : v.Models n x) (hb : b.Valid n s) (j : Kind) :
    Batch.Models n (effective n j v b) (fun i => effectiveAt j (s i) (x i)) := by
  cases j with
  | small | long => exact (hv.Y.sub (hv.w.mul ((hv.h.mul hv.ph).thin hb.L))).thin hb.d
  | post => exact hb.d.ball

def payArg (n : Nat) (j : Kind) (v : State) (b : Extra) :=
  Batch.add n v.h (Batch.mul n (Batch.mul n v.a (effective n j v b)) v.P)
def payArgAt (j : Kind) (s : Local) (x : Vars) := x.h+x.a*effectiveAt j s x*x.P

theorem payArg_correct (hv : v.Models n x) (hb : b.Valid n s) (j : Kind) :
    Batch.Models n (payArg n j v b) (fun i => payArgAt j (s i) (x i)) :=
  hv.h.add ((hv.a.mul (effective_correct hv hb j)).mul hv.P)

def payment (n : Nat) (v : State) (d : LocalData) (u t g : Batch) (h : Interval) (r : AffineHint) :=
  let m := Batch.mul n
  let inv := Batch.inverse n (Batch.sub n (Batch.literal n unit) t) h r.first
  let z := Batch.inverse n v.v d.sV r.second
  m (m (m (m (m v.a z) u) g) inv) inv

theorem payment_correct {u t g : Batch} {h : Interval} (hv : v.Models n x) (hd : d.Valid n s j)
    (hu : Batch.Models n u (fun i => evalvLinear table (payArgAt j (s i) (x i))
      (payArgAt j (s i) (x i)).box.pos))
    (ht : Batch.Models n t (fun i => evalvLinear table (x i).h (s i).h))
    (hg : Batch.Models n g (fun i => evalgap table j (s i) (x i) (effectiveAt j (s i) (x i))))
    (hh : Interval.Represents n h (fun i => probabilityAt (s i)))
    (hp : Number.test n (Number.lit n 1) (Number.lo n h.l d.sV.l) = true)
    (r : AffineHint) :
    Batch.Models n (payment n v d u t g h r) (fun i => evalpay table j (s i) (x i)) := by
  obtain ⟨_,_,_,_,_,hs,_⟩ := hd
  have htest := (Number.literal n 1).test (hh.1.lo hs.1) hp
  have inv := ((Batch.lit n unit).sub ht).inverse hh r.first
  have z := hv.v.inverse hs r.second
  have res := ((((hv.a.mul z).mul hu).mul hg).mul inv).mul inv
  refine res.change ?_
  intro i hi
  have hw : 0 < (probabilityAt (s i)).lo ∧ 0 < (s i).v.lo := Int.le_min.mp (htest i hi)
  unfold probabilityAt at hw
  simp only [evalpay,probabilityAt,Bool.and_eq_true,decide_eq_true_eq,hw.1,hw.2,and_self,ite_true]
  rfl

end FreeOrder.FullInfo.Packed
