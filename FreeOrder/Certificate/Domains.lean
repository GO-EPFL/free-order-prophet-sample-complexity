import FreeOrder.Certificate.ScalarI
import FreeOrder.Certificate.PolynomialI

namespace Cert.Large
open B

def newton (y : Int) : Int → Nat → Int
  | t,0 => t
  | t,n+1 =>
    let z := (t+y/t)/2
    if t ≤ z then t else newton y z n

def root (z : Int) : Int :=
  let y := z*unit
  let u := (1:Int) <<< (y.toNat.log2/2+1)
  let t := newton y u 10+1
  if 0 ≤ t && y ≤ t*t then t else unit+z

def above (c : Cache) (z : Int) (i : Nat) : Bool :=
  let a := (row c i).v
  z < (a*a).lo

def belowKnot (c : Cache) (z : Int) (l u : Nat) : Nat → Nat
  | 0 => l
  | n+1 =>
    let m := (l+u)/2
    if above c z m then belowKnot c z m u n else belowKnot c z l m n

/-- If exp(-2r) is at most z, r is at least this return value. -/
def cutoff (c : Cache) (z : Int) : Int :=
  if unit ≤ z then 0 else
  let i := belowKnot c z 0 stop 17
  if i ≤ stop && above c z i then knot i else 0

inductive Kind | small | long | post
deriving DecidableEq, Repr, Inhabited

def Kind.pre (k : Kind) : Bool := k != .post

structure Cube where
  r : B
  a : B
  k : B
  b : B
deriving Repr,Inhabited

def start (p : Panel) (j : Kind) : Cube :=
  let I : B := ⟨0,unit⟩
  ⟨⟨0,24*unit⟩,p.slab,
   if j = .small then I else ⟨unit,12000*unit⟩,
   if j = .post then ⟨unit,24*unit⟩ else I⟩

structure Local where
  box : Cube
  v : B
  F : B
  R : B
  z : B
  Fz : B
  h : B
  w : B
  W : B
  Y : B
  e : B
  L : B
  d : B
deriving Repr,Inhabited

def minD (a z : B) : Int :=
  let q := z*z
  if q.hi < a.lo && q.hi < unit then
    let u := ((C 1-a)*(C 1-q).flip).hi
    let den := a*(C 1+z)*(C 1+pt (root u))
    if 0 < den.lo then ((a-q)*den.flip).lo else 0
  else 0

def region (c : Cache) (j : Kind) (b : Cube) : Local :=
  let r := b.r
  let a := b.a
  let v := vRange c r
  let F := FRange c r
  let hr : B := ⟨cutoff c (C 1-a+v*v).hi,r.hi-cutoff c (a+v*v).hi⟩
  let k := b.k.meet (hr*a.flip)
  let h := hr.meet (a*k)
  let w := v*k
  let R := (r-h).pos
  let z := vRange c R
  let Fz := FRange c R
  let L := h*fRange c h
  let d₀ := minD a z
  let s := dec c Sample.sinc h-v
  let m := root (k*dec c Sample.th h).hi
  let range : B := ⟨max 0 (d₀+(w*L).lo),min (k*s).hi (m-w.lo)⟩
  let foot : B := ⟨max 0 (v*L).lo,min unit s.hi⟩
  let u := if j = .small then
    let i := b.b.meet foot
    if 0 < k.lo then i.meet (range*k.flip) else i
    else b.b.meet range
  let W := if j = .small then (k*u).pct.meet range else u
  let Y := if j.pre then W else C 1
  let e := if j = .small then u else (Y*k.flip).meet ⟨0,min unit s.hi⟩
  let d := (W-w*L).meet ⟨d₀,W.hi⟩
  ⟨⟨r,a,k,u⟩,v,F,R,z,Fz,h,w,W,Y,e,L,d⟩

def rejected (s : Local) : Bool :=
  s.box.k.empty || s.h.empty || s.box.b.empty || s.W.empty || s.e.empty || s.d.empty

inductive Coord | r | a | k | b
deriving Repr

def split (b : Cube) : Coord → Cube × Cube
  | .r => ({b with r := b.r.lower},{b with r := b.r.upper})
  | .a => ({b with a := b.a.lower},{b with a := b.a.upper})
  | .k => ({b with k := b.k.lower},{b with k := b.k.upper})
  | .b => ({b with b := b.b.lower},{b with b := b.b.upper})

def splitCoord (j : Kind) (b : Cube) : Coord :=
  let dw := if j.pre then b.b.width else 0
  let dh := unit*b.k.width/max (unit*4/5) b.k.hi
  let dr := b.r.width
  let da := b.a.width * min unit (b.k.hi*b.a.hi/unit+3*unit/100) / b.a.lo
  if dr ≥ da && dr ≥ dh && dr ≥ dw then .r
  else if da ≥ dh && da ≥ dw then .a
  else if dh ≥ dw then .k else .b

end Cert.Large
