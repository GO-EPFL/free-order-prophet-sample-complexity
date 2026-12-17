import FreeOrder.Certificate.PriceTab

namespace Cert
open B

def d3 : B := rat 1 3
def d12 : B := rat 1 12
def half : B := rat 1 2
def eps : B := rat 1 500
def mil (k : Int) : B := rat k 1000

/-- The polynomial in the variable z = 2Y - 1. -/
def allowance (Y : B) : B :=
  let z := C 2*Y-C 1
  let a := rat 18008 64000
  let b := rat (-2928) 64000
  let c := rat 14160 64000
  let d := rat (-20000) 64000
  let e := rat 15720 64000
  let f := rat 7728 64000
  let g := rat (-10288) 64000
  a+z*(b+z*(c+z*(d+z*(e+z*(f+z*g)))))

structure Box where
  b : Band
  Y : B
  w : B
deriving Repr

def rhs (v w Y : B) : B :=
  let x := w+Y
  C 1 - C 2*Y - C 2*v*x - eps*x*(Y+x)

def htest (b : Band) (v w Y : B) (m : Int) : Bool :=
  let t := pt m
  0 < m &&
   ((b.last < stop && knot b.last ≤ m) ||
    (eps*w).hi ≤ (v*t).lo ||
    (C 2*Y).hi ≤ (w*t).lo ||
    0 < (rhs v w Y*t+w*(t*t*(C 1+t*d3+t*t*d12)-v)).lo)

/-- Bounding h requires the final candidate to pass, irrespective of this search. -/
def propose (f : Int → Bool) (l u : Int) : Nat → Int
  | 0 => u
  | n+1 =>
    let m := (l+u)/2
    if f m then propose f l m n else propose f m u n

def bounds (b : Band) (v w Y Q : B) : B × B :=
  let f := htest b v w Y
  let m := propose f 0 (32*unit) 15
  if f m then
    ((pt m).flip, (half*Q - mil 80*pt m - mil 9*w - mil 6*Y).pos)
  else (C 0,C 0)

def residues (b : Band) (v w Y U : B) : B × B :=
  let rv := b.rank*v
  let H := (alpha+(v+rv)).recip
  let X := C 1-(C 1+C 6*v).recip
  let e := (share (v*Y) w).meet ⟨0,unit-v.lo⟩
  let F := C 1-(v+rv)
  let P := H+tau*(Y-F)
  let T := v*(U+tau*(Y+half*infB w (C 1-Y)))
  let Q := rv*(H*H-tau)+tau*w
  let g := (w+Y-C 1).pos
  let ρ := share g w
  let d := -mil 3-mil 76*Y
  let A := mil 45-mil 191*X
  let B₀ := (C 1-Y)*d
  let L := -B₀ + w*(-d-mil 76*(C 1-Y))
       - C 6*e*((C 1-X)*(C 1-X))*(C 1-Y)*(A-mil 191*X)
       + X*(C 1-C 2*Y)*A
  let pair := bounds b v w Y Q
  let z := pair.1
  let E := Q - mil 994*P*T + mil 1570*v - allowance Y + L
        - mil 150*supB (Y*z) (half*w)*(g*g)
  (E-pair.2, E+B₀*z-mil 75*(Y*Y)*w*(z*z)*(ρ*(C 2-ρ)))

def emptyTest (v w Y : B) : Bool :=
  let x := w+Y
  w.hi < (v*x).lo || w.hi < (C 2*v*(x*x)).lo

def passed (t : Table) (a : Box) : Bool :=
  let v := a.b.disc t
  emptyTest v a.w a.Y ||
    let p := residues a.b v a.w a.Y (a.b.avg t)
    p.1.hi ≤ 0 && p.2.hi ≤ 0

def initial : Box := ⟨⟨0,stop⟩,⟨0,unit⟩,⟨0,8*unit⟩⟩

inductive Axis | rank | y | w
deriving Repr

def splitAt (a : Box) : Axis → Box × Box
  | .rank =>
    let m := (a.b.first+a.b.last)/2
    (⟨⟨a.b.first,m⟩,a.Y,a.w⟩, ⟨⟨m,a.b.last⟩,a.Y,a.w⟩)
  | .y => (⟨a.b,a.Y.lower,a.w⟩, ⟨a.b,a.Y.upper,a.w⟩)
  | .w => (⟨a.b,a.Y,a.w.lower⟩, ⟨a.b,a.Y,a.w.upper⟩)

def axis (a : Box) : Axis :=
  let r := a.b.rank
  let nr := max unit r.lo
  let nw := max (unit*4/5) a.w.lo
  let y := 2*a.Y.width
  let w := a.w.width
  if a.b.first+1 < a.b.last && r.width*unit ≥ nr*y && r.width*nw ≥ w*nr then .rank
  else if nw*y ≥ unit*w then .y else .w

/-- Success is recorded only if each terminal cell passed. -/
def firstFailure (t : Table) (a : Box) : Nat → Option Box
  | 0 => some a
  | n+1 =>
    if passed t a then none else
      let ab := splitAt a (axis a)
      match firstFailure t ab.1 n with
      | some z => some z
      | none => firstFailure t ab.2 n

def accepted (t : Table) : Bool :=
  tableOK t && slopesOK t && (firstFailure t initial 85).isNone
end Cert
