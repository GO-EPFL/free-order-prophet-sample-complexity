import FreeOrder.Certificate.StorageI

namespace Cert.Large
open B

def switchBound (u f : A) : A :=
  let T := sInv (A.C 1+A.ball alpha-u)
  let b := (T*T-A.scalar tau.lo)*f*A.ball tau.flip
  b.squash b.box

def left (c : Cache) (s : Local) (x : Vars) (d : A) : A :=
  let r := x.r-x.h
  let gap := FLinear c r s.R-d
  let z := vLinear c r s.R
  let hz := s.R*(C 1-s.z)
  if 0 < hz.lo then
    let f := d*(r*(A.C 1-z)).inverse hz
    let s₁ := switchBound d f
    let s₂ := switchBound (d+gap*s₁) f
    let u := d + gap*((A.C 1 + A.times 2 s₂)*A.ball (rat 1 3))
    A.scale (tau.lo/2) (gap*gap*switchBound u f)
  else A.C 0

def right (s : Local) (x : Vars) (g : A) : A :=
  let z := (C 1+s.box.r)*s.v
  if 0 < z.lo then
    let b := (x.H*x.H-A.scalar tau.lo)*x.w*(x.v*(A.C 1+x.r)).inverse z
    let u := b*A.ball tau.flip
    A.scale (tau.lo/2) (g*g*u.squash u.box)
  else A.C 0

def gap (c : Cache) (j : Kind) (s : Local) (x : Vars) (d : A) : A :=
  if j.pre then
    if s.d.hi < s.Fz.lo then left c s x d
    else if s.F.hi < s.d.lo then right s x (d-x.F)
    else A.C 0
  else if s.F.hi < unit-(s.w*s.L).hi then
    right s x (A.C 1-x.w*((x.h*x.ph).thin s.L) - x.F)
  else A.C 0

def pay (c : Cache) (j : Kind) (s : Local) (x : Vars) : A :=
  let h := C 1-vRange c s.h
  if 0 < h.lo && 0 < s.v.lo then
    let d := if j.pre then (x.Y-x.w*((x.h*x.ph).thin s.L)).thin s.d else A.ball s.d
    let J := gap c j s x d
    let arg := x.h+x.a*d*x.P
    let u := vLinear c arg arg.box.pos
    let prob := A.C 1-vLinear c x.h s.h
    let inv := prob.inverse h
    x.a*x.v.inverse s.v*u*J*inv*inv
  else A.C 0

def mBound (u f : B) : B :=
  let T := (C 1+alpha-u.pct).recip
  let b := ((T*T-tau)*f*tau.flip).pos
  C 1-(C 1+b).recip

def leftB (s : Local) : B :=
  let den := s.R*(C 1-s.z)
  if 0 < den.lo then
    let f := s.d*den.flip
    let g := s.Fz-s.d
    let u := mBound s.d f
    let w := mBound (s.d+g*u) f
    let q := s.d+g*((C 1+C 2*w)*rat 1 3)
    half*tau*(g*g)*mBound q f
  else C 0

def rightB (s : Local) (g : B) : B :=
  let den := (C 1+s.box.r)*s.v
  if 0 < den.lo then
    let H := (C 1+alpha-s.F).recip
    let b := ((H*H-tau)*s.w*den.flip*tau.flip).pos
    half*tau*(g*g)*(C 1-(C 1+b).recip)
  else C 0

def gapB (j : Kind) (s : Local) : B :=
  if j.pre then
    if s.d.hi < s.Fz.lo then leftB s
    else if s.F.hi < s.d.lo then rightB s (s.d-s.F)
    else C 0
  else if s.F.hi < unit-(s.w*s.L).hi then
    rightB s (C 1-s.w*s.L-s.F)
  else C 0

def basic (c : Cache) (j : Kind) (s : Local) : Int :=
  let h := C 1-vRange c s.h
  if 0 < h.hi && 0 < s.v.hi then
    let P := MRange s.F+tau*s.Y
    let u := vRange c (s.h+s.box.a*s.d*P).pos
    let i := (pt h.hi).flip
    (s.box.a*(pt s.v.hi).flip*u*(gapB j s).pos*i*i).lo
  else 0

structure Test where
  base : A
  part : A
  Z : A
  σ : B
deriving Repr

def setup (c : Cache) (p : Panel) (j : Kind) (s : Local) (x : Vars) : Test :=
  let b := storage p j s x
  let loss := if j.pre then A.C 0 else A.scale tau.lo (x.v*x.a.inverse s.box.a)
  let base := b.1 + A.scale p.η x.v - loss
  ⟨base,x.h*base+b.2,Z c j s x,survival c j s⟩

def R0 (c : Cache) (j : Kind) (s : Local) (x : Vars) (y : Test) : Bool :=
  combo y.base y.Z y.σ ≤ 0 || combo y.base (y.Z-lag c j s x) y.σ ≤ 0

def R1 (c : Cache) (j : Kind) (s : Local) (x : Vars) (y : Test) : Bool :=
  let d := combo y.part (x.h*y.Z) y.σ
  d ≤ 0 || d ≤ basic c j s || combo (y.part-pay c j s x) (x.h*y.Z) y.σ ≤ 0

def pass (c : Cache) (p : Panel) (j : Kind) (s : Local) : Bool :=
  let x := vars c j s
  let y := setup c p j s x
  R0 c j s x y && R1 c j s x y

def search (c : Cache) (p : Panel) (j : Kind) (b : Cube) : Nat → Option Cube
  | 0 => some b
  | n+1 =>
    let s := region c j b
    if rejected s || pass c p j s then none else
      let pair := split s.box (splitCoord j s.box)
      match search c p j pair.1 n with
      | none => search c p j pair.2 n
      | some b' => some b'

def checked (c : Cache) (p : Panel) (j : Kind) : Bool :=
  (search c p j (start p j) 90).isNone

def doneWith (c : Cache) (p : Panel) : Bool :=
  p.valid && checked c p .small && checked c p .long && checked c p .post

def verify (c : Cache) (ps : List Panel) : Bool :=
  valid c && ps.all (doneWith c)

end Cert.Large
