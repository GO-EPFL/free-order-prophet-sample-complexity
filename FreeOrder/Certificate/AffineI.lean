import FreeOrder.Certificate.GridI

namespace Cert
def mag (x : Int) := if x < 0 then -x else x

def B.hull (a b : B) : B := ⟨min a.lo b.lo,max a.hi b.hi⟩
def B.empty (a : B) : Bool := a.hi < a.lo
def B.radius (a : B) : Int := max (a.mid-a.lo) (a.hi-a.mid)
def B.sec (a : B) : B := (a*a).pos

/-- An affine enclosure with four shared coordinates. -/
structure A where
  c : Int
  x : Int
  y : Int
  z : Int
  u : Int
  e : Int
deriving Repr, Inhabited

namespace A
@[inline] def scalar (n : Int) : A := ⟨n,0,0,0,0,0⟩
@[inline] def C (n : Int) := scalar (n*unit)
@[inline] def ball (a : B) : A := ⟨a.mid,0,0,0,0,a.radius⟩
def rad (a : A) : Int := mag a.x + mag a.y + mag a.z + mag a.u + a.e
def box (a : A) : B := ⟨a.c-a.rad,a.c+a.rad⟩
def varX (a : B) : A := ⟨a.mid, a.radius, 0, 0, 0, 0⟩
def varY (a : B) : A := ⟨a.mid, 0, a.radius, 0, 0, 0⟩
def varZ (a : B) : A := ⟨a.mid, 0, 0, a.radius, 0, 0⟩
def varU (a : B) : A := ⟨a.mid, 0, 0, 0, a.radius, 0⟩

def neg (a : A) : A := ⟨-a.c,-a.x,-a.y,-a.z,-a.u,a.e⟩
def add (a b : A) : A := ⟨a.c+b.c,a.x+b.x,a.y+b.y,a.z+b.z,a.u+b.u,a.e+b.e⟩
def sub (a b : A) : A := ⟨a.c-b.c,a.x-b.x,a.y-b.y,a.z-b.z,a.u-b.u,a.e+b.e⟩
def scale (n : Int) (a : A) : A :=
  ⟨n*a.c/unit,n*a.x/unit,n*a.y/unit,n*a.z/unit,n*a.u/unit,-(-(mag n*a.e)/unit)+5⟩
def times (n : Int) (a : A) : A :=
  ⟨n*a.c,n*a.x,n*a.y,n*a.z,n*a.u,mag n*a.e⟩
def mul (a b : A) : A :=
  let err := a.rad*b.rad + mag a.c*b.e + a.e*mag b.c
  ⟨a.c*b.c/unit, (a.c*b.x+a.x*b.c)/unit, (a.c*b.y+a.y*b.c)/unit,
    (a.c*b.z+a.z*b.c)/unit, (a.c*b.u+a.u*b.c)/unit, -(-err/unit)+5⟩

instance : Neg A := ⟨neg⟩
instance : Add A := ⟨add⟩
instance : Sub A := ⟨sub⟩
instance : Mul A := ⟨mul⟩

def approx (a : A) (f slope : B) := ball f + (a - scalar a.c)*ball slope
def thin (a : A) (h : B) := if a.rad > h.width then ball h else a
def positive (a : A) :=
  if 0 ≤ a.box.lo then a else if a.box.hi ≤ 0 then C 0 else ball a.box.pos
def inverse (a : A) (h : B) : A :=
  if 0 < a.c && 2*a.rad ≤ a.c then
    let f := (B.pt a.c).flip
    approx a f (-(f*h.flip))
  else ball h.flip

def squash (a : A) (h : B) :=
  C 1 - inverse (C 1+a) (B.C 1+h.pos)
end A
end Cert
