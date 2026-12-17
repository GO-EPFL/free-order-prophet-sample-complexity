import Std

/- A pure integer fixed-point interval calculus. Any pair of integers is an
   allowed input. An inverted pair represents an empty constraint. -/
namespace Cert

def unit : Int := 1099511627776
structure B where
  lo : Int
  hi : Int
deriving Repr, Inhabited

namespace B

@[inline] def pt (x : Int) : B := ⟨x, x⟩
@[inline] def C (n : Int) : B := pt (n*unit)
@[inline] def rat (n d : Int) : B := ⟨n*unit/d, -(-n*unit/d)⟩
@[inline] def neg (a : B) : B := ⟨-a.hi, -a.lo⟩
@[inline] def add (a b : B) : B := ⟨a.lo+b.lo, a.hi+b.hi⟩
@[inline] def sub (a b : B) : B := ⟨a.lo-b.hi, a.hi-b.lo⟩

def mul (a b : B) : B :=
  let t := a.lo*b.lo
  let u := a.lo*b.hi
  let v := a.hi*b.lo
  let w := a.hi*b.hi
  ⟨min (min t u) (min v w) / unit, -(-(max (max t u) (max v w)) / unit)⟩

instance : Neg B := ⟨neg⟩
instance : Add B := ⟨add⟩
instance : Sub B := ⟨sub⟩
instance : Mul B := ⟨mul⟩

@[inline] def meet (a b : B) : B := ⟨max a.lo b.lo, min a.hi b.hi⟩
@[inline] def infB (a b : B) : B := ⟨min a.lo b.lo, min a.hi b.hi⟩
@[inline] def supB (a b : B) : B := ⟨max a.lo b.lo, max a.hi b.hi⟩
@[inline] def pos (a : B) : B := supB (C 0) a
@[inline] def pct (a : B) : B := meet ⟨0,unit⟩ a
@[inline] def enclosed (a b : B) : Bool := b.lo ≤ a.lo && a.hi ≤ b.hi
@[inline] def mid (a : B) : Int := (a.lo+a.hi)/2
@[inline] def width (a : B) : Int := a.hi-a.lo
@[inline] def lower (a : B) : B := ⟨a.lo, a.mid⟩
@[inline] def upper (a : B) : B := ⟨a.mid, a.hi⟩

/-- Used on intervals with a strictly positive lower endpoint. -/
def flip (a : B) : B := ⟨unit*unit/a.hi, -(-(unit*unit)/a.lo)⟩
/-- For arguments known analytically to be at least 1/16. -/
def recip (a : B) : B :=
  if 0 < a.lo then a.flip else ⟨0,16*unit⟩
/-- For a ratio known analytically to lie in [0,1]. -/
def share (a b : B) : B :=
  if 0 < b.lo then (a * b.flip).pct else ⟨0,unit⟩

end B
end Cert
