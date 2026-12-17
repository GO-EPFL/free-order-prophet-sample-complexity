import FreeOrder.Certificate.AffineI
namespace Cert

inductive Dir | x | y | h | l
deriving Repr,DecidableEq

structure Four (T : Type _) where
  x : T
  y : T
  h : T
  l : T
deriving Repr

def Four.atD {T : Type _} (v : Four T) (d : Dir) :=
  match d with
  | .x => v.x
  | .y => v.y
  | .h => v.h
  | .l => v.l

inductive Horner where
  | num (n : Int)
  | arm (d : Dir) (l r : Horner)
deriving Repr

namespace Horner

def weight : Horner → Int
  | .num n => mag n
  | .arm _ p q => p.weight + q.weight

structure Jet where
  main : A
  grad : Four A

/-- A variable times a derivative that may be identically zero. -/
def fma (x b a : A) :=
  if a.c = 0 && a.x = 0 && a.y = 0 && a.z = 0 && a.u = 0 && a.e = 0 then b
  else b+x*a

def jet (v : Four A) : Horner → Jet
  | .num n => ⟨A.scalar n, ⟨A.C 0,A.C 0,A.C 0,A.C 0⟩⟩
  | .arm d p q =>
    let a := jet v p
    let b := jet v q
    let f := v.atD d
    let δ := fun j =>
      let w := fma f (a.grad.atD j) (b.grad.atD j)
      if d = j then w + b.main else w
    ⟨a.main + f*b.main,⟨δ .x, δ .y, δ .h, δ .l⟩⟩

end Horner

/-- Each field is a signed integer in units of 2^(-40), except endpoints
  (thousandths) and the Horner tree structure. -/
structure Panel where
  low : Int
  high : Int
  η : Int
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  q0 : Int
  q1 : Int
  q2 : Int
  q3 : Int
  b : Horner
  a : Horner
deriving Repr

namespace Panel

def slab (p : Panel) : B := ⟨(B.rat p.low 1000).lo,(B.rat p.high 1000).hi⟩
def S (p : Panel) (z : A) :=
  let c := A.scalar
  c p.c0+z*(c p.c1+z*(c p.c2+z*(c p.c3+z*(c p.c4+z*(c p.c5+z*c p.c6)))))
def SB (p : Panel) (z : B) :=
  let c := B.pt
  c p.c0+z*(c p.c1+z*(c p.c2+z*(c p.c3+z*(c p.c4+z*(c p.c5+z*c p.c6)))))

def q (p : Panel) (y : A) :=
  A.scalar p.q0 + y*(A.scalar p.q1+y*(A.scalar p.q2+y*A.scalar p.q3))
def qB (p : Panel) (y : B) :=
  B.pt p.q0 + y*(B.pt p.q1+y*(B.pt p.q2+y*B.pt p.q3))
def qD (p : Panel) (y : B) :=
  B.pt p.q1+y*(B.pt (2*p.q2)+y*B.pt (3*p.q3))

def intervalS (p : Panel) (i : Nat) : Bool :=
  let a := B.rat i 256
  let b := B.rat (i+1) 256
  0 ≤ (p.SB (a.hull b - B.rat 1 2)).lo

def net (p : Panel) :=
  B.pt p.η*B.rat 1 4 - (B.pt p.c0 + B.pt p.c2*B.rat 1 12 +
      B.pt p.c4*B.rat 1 80 + B.pt p.c6*B.rat 1 448)

def valid (p : Panel) : Bool :=
  2 ≤ p.low && p.low < p.high && p.high ≤ 1000 &&
    0 ≤ p.η && p.η ≤ 4*unit &&
    0 ≤ p.q0 && 0 ≤ p.q1 && 0 ≤ p.q2 && 0 ≤ p.q3 &&
    p.q0+p.q1+p.q2+p.q3 ≤ unit &&
    p.b.weight ≤ 80*unit && p.a.weight ≤ 5*unit &&
    (B.rat 55 100000).hi < p.net.lo &&
    (List.range 256).all p.intervalS

/-- Polynomial values and the derivative terms common to both cap states. -/
def poly (p : Panel) (X Y H L w e : A) (pre : Bool) : A × A :=
  let half := A.scalar (unit/2)
  let v : Four A := ⟨X-half,Y-half,H-A.scalar (unit/8),L-half⟩
  let b := p.b.jet v
  let a := p.a.jet v
  let mid := b.main + (A.C 1-L)*(L*b.grad.l)
  let c0 := -mid-(A.C 1-X)*(X*b.grad.x)
  let c1 := mid+(A.C 1-H)*(H*b.grad.h)
  let m := c0 - A.times 6 e * ((A.C 1-X)*(A.C 1-X))*(a.main+X*a.grad.x)
  if pre then
    (m + w*b.grad.y + X*(a.main+Y*a.grad.y) - p.S v.y,c1)
  else (m,c1)

end Panel
end Cert
