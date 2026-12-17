import FreeOrder.FullInfo.ReadLarge
import FreeOrder.FullInfo.LargeDirectory
import FreeOrder.Certificate.BigSearch

/-! A functional form of the four-coordinate interval proof. The same
subdivision and all the same branching guards are used. The endpoint
directory may miss a row. When this happens the exact original function
supplies the row instead. -/
namespace FreeOrder.FullInfo.Oracle
open Cert hiding half
open Cert.B Cert.Large LargeSegments

def fetch (d : Directory) (i : Nat) : Sample :=
  match sample d i with
  | some x => x
  | none => row make i

theorem fetch_eq {d : Directory} (h : d.Valid) : fetch d = row make := by
  funext i
  rw [fetch]
  split
  · rename_i x hx
    exact (sample_sound h hx).symm
  · rfl

def evalvPoint (c : Nat → Sample) (x : Int) : B :=
  let i := index x
  if x < 0 || emax < i then ⟨0,unit⟩
  else
    let u := pt (x - knot i)
    ((c i).v*(C 1-u+⟨0,(half*u*u).hi⟩)).pct

def evalvRange (c : Nat → Sample) (x : B) : B :=
  ⟨(evalvPoint c x.hi).lo,(evalvPoint c x.lo).hi⟩

def evalFPoint (c : Nat → Sample) (x : Int) : B :=
  (C 1-(C 1+pt x)*evalvPoint c x).pct
def FRange (c : Nat → Sample) (x : B) : B :=
  ⟨(evalFPoint c x.lo).lo,(evalFPoint c x.hi).hi⟩

def evalinc (c : Nat → Sample) (f : Sample → B) (x : B) : B :=
  ⟨(f (c (index x.lo))).lo,(f (c (index x.hi+1))).hi⟩
def dec (c : Nat → Sample) (f : Sample → B) (x : B) : B :=
  ⟨(f (c (index x.hi+1))).lo,(f (c (index x.lo))).hi⟩

def evalfPoint (c : Nat → Sample) (x : Int) : B :=
  let i := index x
  let a := c i
  let b := c (i+1)
  a.phi + pt (x-knot i)*(a.dphi.hull b.dphi)
def fRange (c : Nat → Sample) (h : B) : B :=
  ⟨(evalfPoint c h.lo).lo,(evalfPoint c h.hi).hi⟩

def evalabove (c : Nat → Sample) (z : Int) (i : Nat) : Bool :=
  let a := (c i).v
  z < (a*a).lo

def evalbelowKnot (c : Nat → Sample) (z : Int) (l u : Nat) : Nat → Nat
  | 0 => l
  | n+1 =>
    let m := (l+u)/2
    if evalabove c z m then evalbelowKnot c z m u n else evalbelowKnot c z l m n

def evalcutoff (c : Nat → Sample) (z : Int) : Int :=
  if unit ≤ z then 0 else
  let i := evalbelowKnot c z 0 stop 17
  if i ≤ stop && evalabove c z i then knot i else 0

def evalregion (c : Nat → Sample) (j : Kind) (b : Cube) : Local :=
  let r := b.r
  let a := b.a
  let v := evalvRange c r
  let F := FRange c r
  let hr : B := ⟨evalcutoff c (C 1-a+v*v).hi,r.hi-evalcutoff c (a+v*v).hi⟩
  let k := b.k.meet (hr*a.flip)
  let h := hr.meet (a*k)
  let w := v*k
  let R := (r-h).pos
  let z := evalvRange c R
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

def evalvLinear (c : Nat → Sample) (r : A) (b : B) : A :=
  if 0 ≤ r.c then r.approx (evalvPoint c r.c) (-(evalvRange c (b.hull (pt r.c))))
  else A.ball (evalvRange c b)

def evalFLinear (c : Nat → Sample) (r : A) (b : B) : A :=
  if 0 ≤ r.c then
    let q := b.hull (pt r.c)
    r.approx (evalFPoint c r.c) (q*evalvRange c q)
  else A.ball (FRange c b)

def evalphiLinear (c : Nat → Sample) (h : A) (b : B) : A :=
  if 0 ≤ h.c && h.c ≤ 24*unit then
    h.approx (evalfPoint c h.c) (evalinc c Sample.dphi (b.hull (pt h.c)))
  else A.ball (fRange c b)

def evalpsiLinear (c : Nat → Sample) (h : A) (b : B) : A :=
  let P := evalinc c Sample.psi b
  if 0 ≤ h.c && h.c ≤ 24*unit then
    let q := b.hull (pt h.c)
    let d := fRange c q
    let l := q*d
    let slope : B := ⟨(half*(C 1+l.pos).flip).lo,half.hi⟩
    (h.approx (evalinc c Sample.psi (pt h.c)) (slope*(d+q*evalinc c Sample.dphi q))).thin P
  else A.ball P

def evalvars (c : Nat → Sample) (j : Kind) (s : Local) : Vars :=
  let r := A.varX s.box.r
  let a := A.varY s.box.a
  let k := A.varZ s.box.k
  let u := A.varU s.box.b
  let h := (a*k).thin s.h
  let v := r.approx (evalvPoint c r.c) (-s.v)
  let w := (v*k).thin s.w
  let Y := if j = .small then (u*k).thin s.Y else if j.pre then u else A.C 1
  let e := if j = .small then u else
    (Y*k.inverse s.box.k).thin s.e
  let F := r.approx (evalFPoint c r.c) (s.box.r*s.v)
  let H := (A.C 1+A.ball alpha-F).inverse (C 1+alpha-s.F)
  let P := H+A.scale tau.lo (Y-F)
  let ph := evalphiLinear c h s.h
  ⟨r,a,k,h,w,Y,e,v,F,H,P,ph⟩

def evalsurvival (c : Nat → Sample) (j : Kind) (s : Local) : B :=
  let M := MRange s.F
  let I := if j.pre then half*s.W*s.W else s.W-half
  let lower := (s.box.a*(M*s.W+tau*I)).hi
  let γ := (C 1+alpha).recip
  let u := evalinc c Sample.U s.box.r
  let m := if s.v.hi < unit then
    max γ.lo (((C 1-rat 1 4*tau-s.v*u)*(C 1-s.v).flip).lo) else γ.lo
  let upper := (s.box.a*(pt m*s.W+tau*I)).lo
  ⟨(evalvPoint c lower).lo,(evalvPoint c (max 0 upper)).hi⟩

def evalZ (c : Nat → Sample) (j : Kind) (s : Local) (x : Vars) : A :=
  let dm := x.r*x.v*(x.H*x.H-A.scalar tau.lo)
  let i := pt x.r.c
  let f := evalvPoint c x.r.c*evalinc c Sample.U i
  let TM := x.r.approx f (-(s.v*MRange s.F))
  let T := TM+A.scale tau.lo (x.v*extra j s x)
  let Q := (dm+(if j.pre then A.scale tau.lo x.w else A.C 0)-x.P*x.P*x.v*x.h).positive
  Q-x.P*T

def evallag (c : Nat → Sample) (j : Kind) (s : Local) (x : Vars) : A :=
  let d := x.r-evalpsiLinear c x.h s.h
  let L := (x.h*x.ph).thin s.L
  let hs := sInv (A.C 1+A.ball alpha-x.F+x.v*L*d)
  let m := (x.H*hs-A.scalar tau.lo)*x.v*x.ph*d
  let z := if j.pre then A.scale tau.lo (x.w*x.ph) else A.C 0
  m+z-x.P*x.P*x.v*L

def evalleft (c : Nat → Sample) (s : Local) (x : Vars) (d : A) : A :=
  let r := x.r-x.h
  let evalgap := evalFLinear c r s.R-d
  let z := evalvLinear c r s.R
  let hz := s.R*(C 1-s.z)
  if 0 < hz.lo then
    let f := d*(r*(A.C 1-z)).inverse hz
    let s₁ := switchBound d f
    let s₂ := switchBound (d+evalgap*s₁) f
    let u := d + evalgap*((A.C 1 + A.times 2 s₂)*A.ball (rat 1 3))
    A.scale (tau.lo/2) (evalgap*evalgap*switchBound u f)
  else A.C 0

def evalgap (c : Nat → Sample) (j : Kind) (s : Local) (x : Vars) (d : A) : A :=
  if j.pre then
    if s.d.hi < s.Fz.lo then evalleft c s x d
    else if s.F.hi < s.d.lo then right s x (d-x.F)
    else A.C 0
  else if s.F.hi < unit-(s.w*s.L).hi then
    right s x (A.C 1-x.w*((x.h*x.ph).thin s.L) - x.F)
  else A.C 0

def evalpay (c : Nat → Sample) (j : Kind) (s : Local) (x : Vars) : A :=
  let h := C 1-evalvRange c s.h
  if 0 < h.lo && 0 < s.v.lo then
    let d := if j.pre then (x.Y-x.w*((x.h*x.ph).thin s.L)).thin s.d else A.ball s.d
    let J := evalgap c j s x d
    let arg := x.h+x.a*d*x.P
    let u := evalvLinear c arg arg.box.pos
    let prob := A.C 1-evalvLinear c x.h s.h
    let inv := prob.inverse h
    x.a*x.v.inverse s.v*u*J*inv*inv
  else A.C 0

def evalbasic (c : Nat → Sample) (j : Kind) (s : Local) : Int :=
  let h := C 1-evalvRange c s.h
  if 0 < h.hi && 0 < s.v.hi then
    let P := MRange s.F+tau*s.Y
    let u := evalvRange c (s.h+s.box.a*s.d*P).pos
    let i := (pt h.hi).flip
    (s.box.a*(pt s.v.hi).flip*u*(gapB j s).pos*i*i).lo
  else 0

def evalsetup (c : Nat → Sample) (p : Panel) (j : Kind) (s : Local) (x : Vars) : Test :=
  let b := storage p j s x
  let loss := if j.pre then A.C 0 else A.scale tau.lo (x.v*x.a.inverse s.box.a)
  let base := b.1 + A.scale p.η x.v - loss
  ⟨base,x.h*base+b.2,evalZ c j s x,evalsurvival c j s⟩

def evalR0 (c : Nat → Sample) (j : Kind) (s : Local) (x : Vars) (y : Test) : Bool :=
  combo y.base y.Z y.σ ≤ 0 || combo y.base (y.Z-evallag c j s x) y.σ ≤ 0

def evalR1 (c : Nat → Sample) (j : Kind) (s : Local) (x : Vars) (y : Test) : Bool :=
  let d := combo y.part (x.h*y.Z) y.σ
  d ≤ 0 || d ≤ evalbasic c j s || combo (y.part-evalpay c j s x) (x.h*y.Z) y.σ ≤ 0

def evalpass (c : Nat → Sample) (p : Panel) (j : Kind) (s : Local) : Bool :=
  let x := evalvars c j s
  let y := evalsetup c p j s x
  evalR0 c j s x y && evalR1 c j s x y

def evalsearch (c : Nat → Sample) (p : Panel) (j : Kind) (b : Cube) : Nat → Option Cube
  | 0 => some b
  | n+1 =>
    let s := evalregion c j b
    if rejected s || evalpass c p j s then none else
      let pair := split s.box (splitCoord j s.box)
      match evalsearch c p j pair.1 n with
      | none => evalsearch c p j pair.2 n
      | some b' => some b'


theorem below_eq (c : Cache) (z : Int) (l u n : Nat) :
    evalbelowKnot (row c) z l u n = belowKnot c z l u n := by
  induction n generalizing l u with
  | zero => rfl
  | succ n ih =>
    rw [evalbelowKnot,belowKnot]
    simp only [evalabove,above,ih]
    rfl

theorem cutoff_eq (c : Cache) : evalcutoff (row c) = cutoff c := by
  funext z
  simp only [evalcutoff,cutoff,below_eq,evalabove,above]
  rfl

theorem region_eq (c : Cache) (j : Kind) (b : Cube) :
    evalregion (row c) j b = region c j b := by
  unfold evalregion region
  rw [cutoff_eq]
  rfl

theorem pass_eq (c : Cache) (p : Panel) (j : Kind) (s : Local) :
    evalpass (row c) p j s = pass c p j s := by rfl

theorem search_eq (c : Cache) (p : Panel) (j : Kind) (b : Cube) (n : Nat) :
    evalsearch (row c) p j b n = search c p j b n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [evalsearch,search]
    simp only [region_eq,pass_eq,ih]
    rfl

theorem certified {d : Directory} (hd : d.Valid) {p : Panel} {j : Kind} {b : Cube} {n : Nat}
    (h : evalsearch (fetch d) p j b n = none) :
    search make p j b n = none := by
  rwa [fetch_eq hd,search_eq] at h

def table (i : Nat) := fetch lookupTable i

theorem exactTable : table = row make := fetch_eq validLookup

theorem discharge {p : Panel} {j : Kind} {b : Cube} {n : Nat}
    (h : evalsearch table p j b n = none) : search make p j b n = none :=
  certified validLookup h

theorem parent {p : Panel} {j : Kind} {b : Cube} {n : Nat} {s : Local}
    (h : evalregion table j b = s)
    (hl : search make p j (split s.box (splitCoord j s.box)).1 n = none)
    (hr : search make p j (split s.box (splitCoord j s.box)).2 n = none) :
    search make p j b (n+1) = none := by
  rw [exactTable,region_eq] at h
  rw [search,h]
  split
  · rfl
  · simp only [hl,hr]

end FreeOrder.FullInfo.Oracle
