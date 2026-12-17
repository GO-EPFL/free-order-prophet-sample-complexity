import FreeOrder.Certificate.Potential
import FreeOrder.Certificate.LargeCorrect

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

/-- Pointwise data of a potential and of the two budgets.
    All partials use the unscaled coordinates X,Y,U,L. -/
structure Data (K : Type*) where
  a : K
  ax : K
  ay : K
  b : K
  bx : K
  by' : K
  bu : K
  bl : K
  q : K
  qy : K
  η : K
  S : K

def preFactor (j : Kind) : K := if j.pre then 1 else 0

def Data.potential (d : Data K) (p : Clock K) (s : State K) (j : Kind) :=
  s.w p*d.b+s.X p*s.Y j*d.a-d.q*(s.g p j)^2/s.h

/-- Direct product and chain rule, at profile derivative z. -/
def Data.prime (d : Data K) (p : Clock K) (s : State K) (j : Kind) (z : K) :=
  let X := s.X p
  let h := s.h
  let g := s.g p j
  let w := s.w p
  let dx := -X*(1-X)
  let du := s.U*(1-s.U)*z/h
  let dl := s.L p*(1-s.L p)*(z/h-1)
  let dw := w*(z/h-1)
  let dy := preFactor j*w
  let db := d.bx*dx+d.by'*dy+d.bu*du+d.bl*dl
  let da := d.ax*dx+d.ay*dy
  dw*d.b+w*db+(dx*s.Y j+X*dy)*d.a+X*s.Y j*da -
    d.qy*dy*g^2/h-2*d.q*g*(dw+dy)/h+d.q*g^2*z/h^2

def Data.D0 (d : Data K) (p : Clock K) (s : State K) (j : Kind) :=
  let X := s.X p
  let w := s.w p
  let Y := s.Y j
  let l := s.L p
  let c : K := preFactor j
  (-d.b)-X*(1-X)*d.bx-l*(1-l)*d.bl+c*w*d.by' -
    6*(p.v s.r*Y/w)*(1-X)^2*(d.a+X*d.ax)+c*X*(d.a+Y*d.ay) -
    c*d.qy*(s.g p j)^2/s.h+2*(1-c)*d.q*(w/s.h)
def Data.D1 (d : Data K) (p : Clock K) (s : State K) (j : Kind) :=
  let w := s.w p
  let l := s.L p
  let ρ := s.rho p j
  d.b+l*(1-l)*d.bl+s.U*(1-s.U)*d.bu-d.q*(w/s.h)*ρ*(2-ρ)

def loss (p : Clock K) (s : State K) (j : Kind) :=
  if j.pre then 0 else (3/8)*(p.v s.r/s.a)
def firstRate (p : Clock K) (log : K → K) (s : State K) (j : Kind) (σ : K) :=
  σ*(netFlow p s j-max 0 (signedLag p log s j))-loss p s j
def savingRate (p : Clock K) (s : State K) (j : Kind) (J : K) :=
  p.v (s.h+s.a*s.d p*s.tariff p j)*J/(s.w p*(s.prob p)^2)
def secondRate (p : Clock K) (s : State K) (j : Kind) (σ J : K) :=
  σ*netFlow p s j-loss p s j-savingRate p s j J

def flow (p : Clock K) (log : K → K) (s : State K) (j : Kind) (σ J z : K) :=
  s.w p*((1-z)*firstRate p log s j σ+z*secondRate p s j σ J)

def Data.bound (d : Data K) (p : Clock K) (s : State K) (j : Kind) (z : K) :=
  preFactor j*s.w p*d.S-d.η*p.v s.r*s.w p-d.prime p s j z

structure Rank (p : Clock K) (s : State K) : Prop where
  ap : 0 < s.a
  kp : 0 < s.k
  hp : 0 < s.h
  vp : 0 < p.v s.r

theorem Admissible.rank (hs : Admissible p s) (hp : Smooth p log) : Rank p s :=
  ⟨hs.ap,hs.kPos,hs.hp,hp.strict _ hs.rp.le⟩

theorem Rank.wp (h : Rank p s) : 0 < s.w p := mul_pos h.vp h.kp

omit [IsStrictOrderedRing K] in
theorem Rank.ratio (h : Rank p s) : s.w p/s.h = p.v s.r/s.a := by
  unfold State.h State.w
  have hk := h.kp
  have ha := h.ap
  field_simp

omit [IsStrictOrderedRing K] in
theorem Rank.e (h : Rank p s) : p.v s.r*s.Y j/s.w p = s.e j := by
  unfold State.w State.e
  have hk := h.kp
  have hv := h.vp
  field_simp

theorem Rank.g (h : Rank p s) : s.g p j = s.w p*s.rho p j := by
  unfold State.rho
  rw [mul_div_cancel₀ _ h.wp.ne']

theorem Rank.post (h : Rank p s) (hm : j.pre = false) : s.g p j = s.w p := by
  simp only [State.g,State.Y,hm,Bool.false_eq_true,if_false,add_sub_cancel_left,
    max_eq_right h.wp.le]

theorem Rank.prime (h : Rank p s) (d : Data K) (z : K) (j : Kind) :
    d.prime p s j z = s.w p*(d.D0 p s j+z*d.D1 p s j/s.h) := by
  have hc : (1-preFactor j)*s.g p j = (1-preFactor j)*s.w p := by
    unfold preFactor
    split
    · simp
    · rename_i hn; rw [h.post (by simpa using hn)]
  exact Prophet.derivative_split (p.v s.r) s.h (s.w p) (s.Y j) s.U (s.L p)
    (preFactor j) (s.g p j) (s.rho p j) z d.a d.ax d.ay d.b d.bx d.by' d.bu d.bl
    d.q d.qy h.vp.le h.hp h.wp h.g hc

omit [IsStrictOrderedRing K] in
theorem Rank.save (h : Rank p s) (j : Kind) (J : K) :
    s.h*savingRate p s j J = cost p s j J := by
  have he : s.h/s.w p = s.a/p.v s.r := by
    unfold State.h State.w
    have hk := h.kp
    have hv := h.vp
    field_simp
  unfold savingRate cost expense
  rw [show ∀ x : K, s.h*(x/(s.w p*(s.prob p)^2)) =
    (s.h/s.w p)*x/(s.prob p)^2 by intro x; simp only [div_eq_mul_inv,mul_inv_rev]; ring,he]
  simp only [div_eq_mul_inv]
  ring

structure Pointwise (d : Data K) (p : Clock K) (log : K → K) (s : State K) (j : Kind)
    (σ J : K) : Prop where
  fst : firstRate p log s j σ+d.η*p.v s.r+d.D0 p s j-preFactor j*d.S ≤ 0
  snd : s.h*(secondRate p s j σ J+d.η*p.v s.r+d.D0 p s j-preFactor j*d.S)+d.D1 p s j ≤ 0

theorem Pointwise.all {d : Data K} {σ J : K} (h : Pointwise d p log s j σ J)
    (hr : Rank p s) {z : K} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    flow p log s j σ J z ≤ d.bound p s j z := by
  unfold Data.bound
  rw [hr.prime]
  exact Prophet.interpolate (s.w p) s.h z (firstRate p log s j σ) (secondRate p s j σ J)
    (p.v s.r) d.η (d.D0 p s j) (d.D1 p s j) (preFactor j) d.S
    hr.wp.le hr.hp hz hz' h.fst h.snd

end Cert.Large
