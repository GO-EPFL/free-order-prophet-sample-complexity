import FreeOrder.Certificate.GridI
namespace Cert
open B

def steps : Nat := 4096
def stop : Nat := 24*steps
def knot (i : Nat) : Int := i * (unit / steps)
def alpha : B := ⟨(rat 3414889 10000000).lo, (rat 3414891 10000000).hi⟩
def tau : B := rat 3 8

def pulse : B :=
  let d := (steps : Int)
  ⟨(rat (6*d*d*d-6*d*d+3*d-1) (6*d*d*d)).lo, (rat (2*d*d-2*d+1) (2*d*d)).hi⟩

structure Entry where
  v : B
  u : Int
deriving Repr, Inhabited

abbrev Table := Array Entry
def item (t : Table) (i : Nat) : Entry := t[i]?.getD default

def price (i : Nat) (v : B) : B :=
  let z := (C 1 + pt (knot i))*v
  (alpha+z).recip - tau*(C 1-z)

def updateV (v : B) : B := (pulse * v).pct
def updateU (i : Nat) (v : B) (b : Int) : Int :=
  ((C 1-pulse)*price i v + pulse*pt b).lo

/-- Only the following comparisons on entries are trusted by the proof. -/
def link (t : Table) (i : Nat) : Bool :=
  let a := item t i
  let b := item t (i+1)
  (updateV a.v).enclosed b.v && a.u ≤ updateU i a.v b.u

def tableOK (t : Table) : Bool :=
  (C 1).enclosed (item t 0).v &&
  (item t stop).u ≤ (price stop (item t stop).v).lo &&
  (List.range stop).all (link t)

/-- An untrusted proposal. -/
def makeTable : Table := Id.run do
  let mut t : Table := #[⟨C 1,0⟩]
  for i in [:stop] do
    let v := updateV (item t i).v
    t := t.push ⟨v,0⟩
  let v := (item t stop).v
  t := t.set! stop ⟨v,(price stop v).lo⟩
  for j in [:stop] do
    let i := stop - 1 - j
    let v := (item t i).v
    let b := updateU i v (item t (i+1)).u
    t := t.set! i ⟨v,b⟩
  return t

structure Band where
  first : Nat
  last : Nat
deriving Repr

/-- If the upper endpoint equals 'stop', this band includes the infinite tail. -/
def Band.rank (b : Band) : B := ⟨knot b.first,knot b.last⟩
def Band.disc (b : Band) (t : Table) : B :=
  ⟨if b.last = stop then 0 else (item t b.last).v.lo, (item t b.first).v.hi⟩
def Band.avg (b : Band) (t : Table) : B :=
  ⟨(item t b.first).u,3*unit⟩

def slopeTest (t : Table) (i : Nat) : Bool :=
  let b : Band := ⟨i,i+1⟩
  let v := b.disc t
  let rv := b.rank*v
  let H := (alpha+(v+rv)).recip
  let d := v*(H*H-tau) + C 2*(rv*rv)*(H*H*H)
  d.hi ≤ (rat 64 100).lo

def slopesOK (t : Table) : Bool := (List.range stop).all (slopeTest t)
end Cert
