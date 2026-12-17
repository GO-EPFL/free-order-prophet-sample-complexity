import FreeOrder.Certificate.AffineI
import FreeOrder.Certificate.PriceTab

namespace Cert.Large
open B

def two := C 2
def half := rat 1 2
def emax : Nat := 32*steps
def segmentSize := unit / (steps : Int)
def index (x : Int) := (x / segmentSize).toNat

/-- K terms of a positive series for -log(s). -/
def logCore (z : B) (j : Nat) : Nat → B
  | 0 => C 0
  | n+1 => rat 1 (2*(j:Int)+1)+z*logCore z (j+1) n

def logBound (s : B) : B :=
  let t := (C 1-s)*(C 1+s).flip
  two*t*logCore (t*t) 0 128 + ⟨0,(rat 1 10000000).hi⟩

structure Sample where
  exp : B
  v : B
  U : B
  phi : B
  dphi : B
  psi : B
  sinc : B
  th : B
deriving Inhabited, Repr

def cook (i : Nat) (e U : B) : Sample :=
  let h := pt (knot i)
  let v := e.flip.pct
  if i = 0 then ⟨e,v,U,half,rat 1 6,C 0,C 1,half⟩
  else
    let ih := h.flip
    let sinc := ((C 1-v)*ih).pct
    let th := sinc*(C 1+v).flip
    let f := (e-C 1-h)*ih*ih
    let df := ((C 1+(h-two)*f)*ih).meet
      ⟨(rat 1 3*f).lo, ((rat 1 3+h)*f).hi⟩
    let L := h*f
    let psi := if 0 < L.lo then
      (((C 1+L)*(h-logBound sinc)*L.flip)-C 1).meet ⟨0,(half*L).hi⟩
      else ⟨0,(half*L).hi⟩
    ⟨e,v,U,f,df,psi,sinc,th⟩

abbrev Cache := Array Sample
def row (c : Cache) (i : Nat) := c[i]?.getD default
def neighbor (a b : Sample) (i : Nat) : B :=
  let m₀ := price i a.v
  let m₁ := price (i+1) b.v
  (C 1-pulse)*(m₀.hull m₁) + pulse*b.U

def lastU (a : Sample) : B := ⟨(price emax a.v).lo,3*unit⟩

def link (c : Cache) (i : Nat) : Bool :=
  let a := row c i
  let b := row c (i+1)
  (a.exp*pulse.flip).enclosed b.exp && (neighbor a b i).enclosed a.U

def cellOK (c : Cache) (i : Nat) : Bool :=
  let a := row c i
  let b := cook i a.exp a.U
  0 < a.exp.lo && b.v.enclosed a.v && b.phi.enclosed a.phi &&
    b.dphi.enclosed a.dphi && b.psi.enclosed a.psi && b.sinc.enclosed a.sinc &&
    b.th.enclosed a.th && 0 < a.sinc.lo

def valid (c : Cache) : Bool :=
  (C 1).enclosed (row c 0).exp && (lastU (row c emax)).enclosed (row c emax).U &&
  (List.range emax).all (link c) && (List.range (emax+1)).all (cellOK c)

/-- Untrusted proposal. The soundness theorem will use only 'valid'. -/
def make : Cache := Id.run do
  let mut c : Cache := #[cook 0 (C 1) (C 0)]
  for i in [:emax] do
    let e := (row c i).exp*pulse.flip
    c := c.push (cook (i+1) e (C 0))
  let a := row c emax
  c := c.set! emax {a with U := lastU a}
  for j in [:emax] do
    let i := emax-1-j
    let a := row c i
    c := c.set! i {a with U := neighbor a (row c (i+1)) i}
  return c

/-- Interpolation at a dyadic point x in the scalar table. -/
def vPoint (c : Cache) (x : Int) : B :=
  let i := index x
  if x < 0 || emax < i then ⟨0,unit⟩
  else
    let u := pt (x - knot i)
    ((row c i).v*(C 1-u+⟨0,(half*u*u).hi⟩)).pct

def vRange (c : Cache) (x : B) : B :=
  ⟨(vPoint c x.hi).lo,(vPoint c x.lo).hi⟩

def FPoint (c : Cache) (x : Int) : B :=
  (C 1-(C 1+pt x)*vPoint c x).pct
def FRange (c : Cache) (x : B) : B :=
  ⟨(FPoint c x.lo).lo,(FPoint c x.hi).hi⟩

def inc (c : Cache) (f : Sample → B) (x : B) : B :=
  ⟨(f (row c (index x.lo))).lo,(f (row c (index x.hi+1))).hi⟩
def dec (c : Cache) (f : Sample → B) (x : B) : B :=
  ⟨(f (row c (index x.hi+1))).lo,(f (row c (index x.lo))).hi⟩

def fPoint (c : Cache) (x : Int) : B :=
  let i := index x
  let a := row c i
  let b := row c (i+1)
  a.phi + pt (x-knot i)*(a.dphi.hull b.dphi)
def fRange (c : Cache) (h : B) : B :=
  ⟨(fPoint c h.lo).lo,(fPoint c h.hi).hi⟩

def M (F : B) := (C 1+alpha-F).recip-tau*F
def MRange (F : B) : B := ⟨(M (pt F.lo)).lo,(M (pt F.hi)).hi⟩

end Cert.Large
