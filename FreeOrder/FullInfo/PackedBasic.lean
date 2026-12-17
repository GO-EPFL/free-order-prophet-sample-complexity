import FreeOrder.FullInfo.PackedColumns

/-! The non-affine lower bound for the payment. A batch is homogeneous
in the applicable gap condition, and every condition is itself checked. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

structure Extra where
  R : Interval
  z : Interval
  Fz : Interval
  L : Interval
  d : Interval
  W : Interval

structure Extra.Valid (b : Extra) (n : Nat) (s : Nat → Local) : Prop where
  R : Interval.Represents n b.R (fun i => (s i).R)
  z : Interval.Represents n b.z (fun i => (s i).z)
  Fz : Interval.Represents n b.Fz (fun i => (s i).Fz)
  L : Interval.Represents n b.L (fun i => (s i).L)
  d : Interval.Represents n b.d (fun i => (s i).d)
  W : Interval.Represents n b.W (fun i => (s i).W)

structure SwitchHint where
  arg : Recips
  inner : Recips

variable {n : Nat} {s : Nat → Local} {d : LocalData} {b : Extra} {j : Kind}

def switchInterval (n : Nat) (u f : Interval) (w : SwitchHint) :=
  let m := Interval.mul n
  let sub := Interval.sub n
  let one := Interval.lit n (C 1)
  let T := Interval.recip n (sub (Interval.lit n (C 1+alpha)) (Interval.enclosure n u))
    w.arg.l w.arg.u
  let q := Interval.positive n (m (m (sub (m T T) (Interval.lit n tau)) f) (Interval.lit n tau.flip))
  sub one (Interval.recip n (Interval.add n one q) w.inner.l w.inner.u)

theorem switchInterval_correct {u f : Interval} {x y : Nat → B}
    (hu : Interval.Represents n u x) (hf : Interval.Represents n f y) (w : SwitchHint) :
    Interval.Represents n (switchInterval n u f w) (fun i => mBound (x i) (y i)) := by
  have one := Interval.constant n (C 1)
  have T := ((Interval.constant n (C 1+alpha)).sub hu.enclosure).recip w.arg.l w.arg.u
  have hq := ((((T.mul T).sub (Interval.constant n tau)).mul hf).mul (Interval.constant n tau.flip)).positive
  exact one.sub ((one.add hq).recip w.inner.l w.inner.u)

def leftDen (n : Nat) (b : Extra) :=
  Interval.mul n b.R (Interval.sub n (Interval.lit n (C 1)) b.z)
def leftDenAt (s : Local) := s.R*(C 1-s.z)
theorem Extra.Valid.leftDen (hb : b.Valid n s) :
    Interval.Represents n (Packed.leftDen n b) (fun i => leftDenAt (s i)) :=
  hb.R.mul ((Interval.constant n (C 1)).sub hb.z)

def rightDen (n : Nat) (d : LocalData) := Interval.mul n
  (Interval.add n (Interval.lit n (C 1)) d.r) d.sV
def rightDenAt (s : Local) := (C 1+s.box.r)*s.v
theorem LocalData.Valid.rightDen (hd : d.Valid n s j) :
    Interval.Represents n (Packed.rightDen n d) (fun i => rightDenAt (s i)) :=
  ((Interval.constant n (C 1)).add hd.1).mul hd.2.2.2.2.2.1

def leftBound (n : Nat) (b : Extra) (r : Recips) (a c e : SwitchHint) :=
  let m := Interval.mul n
  let add := Interval.add n
  let f := m b.d (Interval.flip n (leftDen n b) r.l r.u)
  let g := Interval.sub n b.Fz b.d
  let u := switchInterval n b.d f a
  let w := switchInterval n (add b.d (m g u)) f c
  let q := add b.d (m g (m (add (Interval.lit n (C 1)) (m (Interval.lit n (C 2)) w))
    (Interval.lit n (rat 1 3))))
  m (m (Interval.lit n (Cert.Large.half*tau)) (m g g)) (switchInterval n q f e)

theorem Extra.Valid.leftBound (hb : b.Valid n s)
    (h : Number.test n (Number.lit n 1) (Packed.leftDen n b).l = true)
    (r : Recips) (a c e : SwitchHint) :
    Interval.Represents n (Packed.leftBound n b r a c e) (fun i => leftB (s i)) := by
  have hd := (Number.literal n 1).test hb.leftDen.1 h
  have f := hb.d.mul (hb.leftDen.flip r.l r.u)
  have g := hb.Fz.sub hb.d
  have hu := switchInterval_correct hb.d f a
  have hw := switchInterval_correct (hb.d.add (g.mul hu)) f c
  have q := hb.d.add (g.mul (((Interval.constant n (C 1)).add
    ((Interval.constant n (C 2)).mul hw)).mul (Interval.constant n (rat 1 3))))
  have z := ((Interval.constant n (Cert.Large.half*tau)).mul (g.mul g)).mul (switchInterval_correct q f e)
  refine z.change ?_
  intro i hi
  have hh : 0 < (leftDenAt (s i)).lo := hd i hi
  unfold leftDenAt at hh
  simp only [leftB,leftDenAt,hh,ite_true]

def rightBound (n : Nat) (d : LocalData) (g : Interval) (r : Recips) (a : SwitchHint) :=
  let m := Interval.mul n
  let sub := Interval.sub n
  let one := Interval.lit n (C 1)
  let inv := Interval.flip n (rightDen n d) r.l r.u
  let H := Interval.recip n (sub (Interval.lit n (C 1+alpha)) d.sF) a.arg.l a.arg.u
  let q := Interval.positive n (m (m (m (sub (m H H) (Interval.lit n tau)) d.sW) inv)
    (Interval.lit n tau.flip))
  m (m (Interval.lit n (Cert.Large.half*tau)) (m g g))
    (sub one (Interval.recip n (Interval.add n one q) a.inner.l a.inner.u))

theorem LocalData.Valid.rightBound {g : Interval} {f : Nat → B}
    (hd : d.Valid n s j) (hg : Interval.Represents n g f)
    (h : Number.test n (Number.lit n 1) (Packed.rightDen n d).l = true)
    (r : Recips) (a : SwitchHint) :
    Interval.Represents n (Packed.rightBound n d g r a) (fun i => rightB (s i) (f i)) := by
  have he := hd.rightDen
  have hv := (Number.literal n 1).test he.1 h
  obtain ⟨_,_,_,_,_,_,hw,_,_,hf,_⟩ := hd
  have one := Interval.constant n (C 1)
  have H := ((Interval.constant n (C 1+alpha)).sub hf).recip a.arg.l a.arg.u
  have q := (((((H.mul H).sub (Interval.constant n tau)).mul hw).mul
    (he.flip r.l r.u)).mul (Interval.constant n tau.flip)).positive
  have z := ((Interval.constant n (Cert.Large.half*tau)).mul (hg.mul hg)).mul
    (one.sub ((one.add q).recip a.inner.l a.inner.u))
  refine z.change ?_
  intro i hi
  have hh : 0 < (rightDenAt (s i)).lo := hv i hi
  unfold rightDenAt at hh
  simp only [rightB,rightDenAt,hh,ite_true]

def basicArg (n : Nat) (d : LocalData) (b : Extra) (m : Interval) :=
  let P := Interval.add n m (Interval.mul n (Interval.lit n tau) d.sY)
  Interval.positive n (Interval.add n d.sH (Interval.mul n (Interval.mul n d.a b.d) P))
def basicArgAt (s : Local) := (s.h+s.box.a*s.d*(MRange s.F+tau*s.Y)).pos

theorem basicArg_correct {m : Interval} (hd : d.Valid n s j) (hb : b.Valid n s)
    (hm : Interval.Represents n m (fun i => MRange (s i).F)) :
    Interval.Represents n (basicArg n d b m) (fun i => basicArgAt (s i)) := by
  obtain ⟨_,ha,_,_,hh,_,_,hy,_⟩ := hd
  exact (hh.add ((ha.mul hb.d).mul (hm.add ((Interval.constant n tau).mul hy)))).positive

def basicBound (n : Nat) (d : LocalData) (u g h : Interval) (r t : Recips) :=
  let i := Interval.flip n h.u.point r.l r.u
  let v := Interval.flip n d.sV.u.point t.l t.u
  let m := Interval.mul n
  (m (m (m (m (m d.a v) u) (Interval.positive n g)) i) i).l

def probabilityAt (s : Local) := C 1-evalvRange table s.h

theorem basicBound_correct {u g h : Interval} (hd : d.Valid n s j)
    (hu : Interval.Represents n u (fun i => evalvRange table (basicArgAt (s i))))
    (hg : Interval.Represents n g (fun i => gapB j (s i)))
    (hh : Interval.Represents n h (fun i => probabilityAt (s i)))
    (ht : Number.test n (Number.lit n 1) (Number.lo n h.u d.sV.u) = true)
    (r t : Recips) : Number.Models n (basicBound n d u g h r t) (fun i => evalbasic table j (s i)) := by
  obtain ⟨_,ha,_,_,_,hv,_⟩ := hd
  have htest := (Number.literal n 1).test (hh.2.lo hv.2) ht
  have inv := hh.2.point.flip r.l r.u
  have z := ((((ha.mul (hv.2.point.flip t.l t.u)).mul hu).mul hg.positive).mul inv).mul inv
  intro H i hi
  refine (z.1 H i hi).trans ?_
  have hpos := htest i hi
  have hw : 0 < (probabilityAt (s i)).hi ∧ 0 < (s i).v.hi := Int.le_min.mp hpos
  unfold probabilityAt at hw
  simp only [evalbasic,probabilityAt,Bool.and_eq_true,decide_eq_true_eq,hw.1,hw.2,and_self,ite_true]
  rfl

end FreeOrder.FullInfo.Packed
