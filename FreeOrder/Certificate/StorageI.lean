import FreeOrder.Certificate.Domains
namespace Cert.Large
open B

structure Vars where
  r : A
  a : A
  k : A
  h : A
  w : A
  Y : A
  e : A
  v : A
  F : A
  H : A
  P : A
  ph : A
deriving Repr

def cut (x : A) (h₀ h₁ : Int) := x.box.meet ⟨h₀,h₁⟩
def sInv (x : A) := x.inverse (x.box.supB (rat 1 4))

def vLinear (c : Cache) (r : A) (b : B) : A :=
  if 0 ≤ r.c then r.approx (vPoint c r.c) (-(vRange c (b.hull (pt r.c))))
  else A.ball (vRange c b)

def FLinear (c : Cache) (r : A) (b : B) : A :=
  if 0 ≤ r.c then
    let q := b.hull (pt r.c)
    r.approx (FPoint c r.c) (q*vRange c q)
  else A.ball (FRange c b)

def phiLinear (c : Cache) (h : A) (b : B) : A :=
  if 0 ≤ h.c && h.c ≤ 24*unit then
    h.approx (fPoint c h.c) (inc c Sample.dphi (b.hull (pt h.c)))
  else A.ball (fRange c b)

def psiLinear (c : Cache) (h : A) (b : B) : A :=
  let P := inc c Sample.psi b
  if 0 ≤ h.c && h.c ≤ 24*unit then
    let q := b.hull (pt h.c)
    let d := fRange c q
    let l := q*d
    let slope : B := ⟨(half*(C 1+l.pos).flip).lo,half.hi⟩
    (h.approx (inc c Sample.psi (pt h.c)) (slope*(d+q*inc c Sample.dphi q))).thin P
  else A.ball P

def vars (c : Cache) (j : Kind) (s : Local) : Vars :=
  let r := A.varX s.box.r
  let a := A.varY s.box.a
  let k := A.varZ s.box.k
  let u := A.varU s.box.b
  let h := (a*k).thin s.h
  let v := r.approx (vPoint c r.c) (-s.v)
  let w := (v*k).thin s.w
  let Y := if j = .small then (u*k).thin s.Y else if j.pre then u else A.C 1
  let e := if j = .small then u else
    (Y*k.inverse s.box.k).thin s.e
  let F := r.approx (FPoint c r.c) (s.box.r*s.v)
  let H := (A.C 1+A.ball alpha-F).inverse (C 1+alpha-s.F)
  let P := H+A.scale tau.lo (Y-F)
  let ph := phiLinear c h s.h
  ⟨r,a,k,h,w,Y,e,v,F,H,P,ph⟩

def storage (p : Panel) (j : Kind) (s : Local) (x : Vars) : A × A :=
  let X := (A.times 6 x.v).squash (C 6*s.v)
  let b := p.poly X x.Y (x.h.squash s.h) (x.w.squash s.w) x.w x.e j.pre
  let vi := x.v*x.a.inverse s.box.a
  let q := p.q x.Y
  if j.pre then
    let g := (s.Y+s.w-C 1).pos
    let ρ := if g.hi ≤ 0 then C 0 else g.share s.w
    let q0 := p.qD s.Y*g*ρ*(s.v*s.box.a.flip)
    let q1 := if 0 < s.w.lo && 0 < g.lo then
        let u := (A.C 1-x.Y)*x.w.inverse s.w
        q*vi*(A.C 1-u*u)
      else A.ball (p.qB s.Y*(s.v*s.box.a.flip)*(C 1-(C 1-ρ).sec).pct)
    (b.1-A.ball q0,b.2-q1)
  else (b.1+A.times 2 (q*vi), b.2-q*vi)

def survival (c : Cache) (j : Kind) (s : Local) : B :=
  let M := MRange s.F
  let I := if j.pre then half*s.W*s.W else s.W-half
  let lower := (s.box.a*(M*s.W+tau*I)).hi
  let γ := (C 1+alpha).recip
  let u := inc c Sample.U s.box.r
  let m := if s.v.hi < unit then
    max γ.lo (((C 1-rat 1 4*tau-s.v*u)*(C 1-s.v).flip).lo) else γ.lo
  let upper := (s.box.a*(pt m*s.W+tau*I)).lo
  ⟨(vPoint c lower).lo,(vPoint c (max 0 upper)).hi⟩

def extra (j : Kind) (s : Local) (x : Vars) : A :=
  if j.pre then
    if (s.Y+s.w).hi ≤ unit then x.Y+A.scale half.lo x.w
    else if unit ≤ (s.Y+s.w).lo && 0 < s.w.lo then
      let q := A.C 1-x.Y
      A.C 1-A.scale half.lo (q*q*x.w.inverse s.w)
    else
      let v := s.Y+half*infB s.w (C 1-s.Y)
      A.ball ⟨v.lo,min unit (s.Y+half*s.w).hi⟩
  else A.C 1

def Z (c : Cache) (j : Kind) (s : Local) (x : Vars) : A :=
  let dm := x.r*x.v*(x.H*x.H-A.scalar tau.lo)
  let i := pt x.r.c
  let f := vPoint c x.r.c*inc c Sample.U i
  let TM := x.r.approx f (-(s.v*MRange s.F))
  let T := TM+A.scale tau.lo (x.v*extra j s x)
  let Q := (dm+(if j.pre then A.scale tau.lo x.w else A.C 0)-x.P*x.P*x.v*x.h).positive
  Q-x.P*T

def lag (c : Cache) (j : Kind) (s : Local) (x : Vars) : A :=
  let d := x.r-psiLinear c x.h s.h
  let L := (x.h*x.ph).thin s.L
  let hs := sInv (A.C 1+A.ball alpha-x.F+x.v*L*d)
  let m := (x.H*hs-A.scalar tau.lo)*x.v*x.ph*d
  let z := if j.pre then A.scale tau.lo (x.w*x.ph) else A.C 0
  m+z-x.P*x.P*x.v*L

/-- Bound a + z*b for every z in the indicated interval. -/
def combo (a b : A) (z : B) :=
  max (a+A.scale z.lo b).box.hi (a+A.scale z.hi b).box.hi

end Cert.Large
