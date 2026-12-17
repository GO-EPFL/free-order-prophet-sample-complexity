import FreeOrder.Certificate.PriceSound
import FreeOrder.Certificate.AffLifts
import FreeOrder.Certificate.ScalarI

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Analytic scalar functions of rank. In the application p.v x = exp(-x)
    and log is the natural logarithm, all over the reals. -/
def expP (p : Clock K) (r : K) := 1 / p.v r
def F (p : Clock K) (r : K) := 1-(1+r)*p.v r
def H (p : Clock K) (x : K) := 1/(1+p.a-x)
def priceF (p : Clock K) (x : K) := H p x-(3/8)*x
def TM (p : Clock K) (r : K) := p.v r * p.U r

def sinc (p : Clock K) (h : K) := if h = 0 then 1 else (1-p.v h)/h
def th (p : Clock K) (h : K) := sinc p h/(1+p.v h)
def φ (p : Clock K) (h : K) := if h = 0 then 1/2 else (expP p h-1-h)/h/h
def dφ (p : Clock K) (h : K) := if h = 0 then 1/6 else (1+(h-2)*φ p h)/h
def ell (p : Clock K) (h : K) := h*φ p h
def ψ (p : Clock K) (log : K → K) (h : K) :=
  if h = 0 then 0 else (1+ell p h)*(h+log (sinc p h))/(ell p h)-1

def oddTerms (z : K) (j : Nat) : Nat → K
  | 0 => 0
  | n+1 => 1/(2*(j:K)+1)+z*oddTerms z (j+1) n

def Increasing (f : K → K) : Prop := ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y
def Decreasing (f : K → K) : Prop := ∀ x y, 0 ≤ x → x ≤ y → f y ≤ f x

def Secant (f g : K → K) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → ∃ z, min x y ≤ z ∧ z ≤ max x y ∧ f x = f y+(x-y)*g z

/-- Additional hypotheses for applying the large-panel checker. They concern
  ordinary scalar functions. None asserts a sign for either residual. -/
structure Smooth (p : Clock K) (log : K → K) : Prop extends Regular p where
  strict : ∀ r, 0 ≤ r → 0 < p.v r
  prod : ∀ x y, 0 ≤ x → 0 ≤ y → p.v (x+y) = p.v x*p.v y
  Taylor : ∀ x, 0 ≤ x → 1-x ≤ p.v x ∧ p.v x ≤ 1-x+x^2/2
  upperStep : ∀ r, 0 ≤ r → p.U r ≤
    (1-p.v step)*mark p (r+step) + p.v step*p.U (r+step)
  sincLo : ∀ h, 0 ≤ h → 1/(1+h) ≤ sinc p h
  sincDown : Decreasing (sinc p)
  thDown : Decreasing (th p)
  Frise : Increasing (F p)
  phiRise : Increasing (φ p)
  dRise : Increasing (dφ p)
  dRange : ∀ x, 0 ≤ x → (1/3)*φ p x ≤ dφ p x ∧ dφ p x ≤ (1/3+x)*φ p x
  psiRise : Increasing (ψ p log)
  psiRange : ∀ x, 0 ≤ x → 0 ≤ ψ p log x ∧ ψ p log x ≤ (1/2)*ell p x
  logs : ∀ y, (1/33:K) ≤ y → y ≤ 1 →
    let t := (1-y)/(1+y)
    let l := 2*t*oddTerms (t*t) 0 128
    l ≤ -log y ∧ -log y ≤ l+2*(16/17)^257/(257*(1-(16/17)^2))
  mvV : Secant p.v (fun x => -p.v x)
  mvF : Secant (F p) (fun x => x*p.v x)
  mvT : Secant (TM p) (fun x => -(p.v x*priceF p (F p x)))
  mvPhi : Secant (φ p) (dφ p)
  mvPsi : ∀ x y, 0 ≤ x → 0 ≤ y → ∃ z d, min x y ≤ z ∧ z ≤ max x y ∧
    (1/2)*(1/(1+ell p z)) ≤ d ∧ d ≤ 1/2 ∧
    ψ p log x = ψ p log y+(x-y)*(d*(φ p z+z*dφ p z))

variable {p : Clock K} {log : K → K} {r : K}

omit [IsStrictOrderedRing K] in
theorem vLe (hp : Regular p) (h : 0 ≤ r) : p.v r ≤ 1 :=
  (hp.anti 0 r le_rfl h).trans_eq hp.start

theorem phiPos (hp : Smooth p log) (h : 0 ≤ r) : 0 < φ p r := by
  have h₀ : (1/2:K) = φ p 0 := by simp [φ]
  exact lt_of_lt_of_le (by norm_num : (0:K)<1/2) (h₀.le.trans (hp.phiRise 0 r le_rfl h))

theorem F_unit (hp : Smooth p log) (hr : 0 ≤ r) : 0 ≤ F p r ∧ F p r ≤ 1 := by
  have hz := hp.strict _ hr
  constructor
  · have h := hp.Frise 0 r le_rfl hr
    exact (show 0 ≤ F p 0 by simp [F,hp.start]).trans h
  · exact sub_le_self _ (by positivity)

theorem Hpos (hp : Regular p) {x : K} (h : x ≤ 1) :
    1/4 ≤ 1+p.a-x := by linarith only [hp.lower,h]

theorem Hmin (hp : Regular p) {x : K} (hl : 0 ≤ x) (hu : x ≤ 1) : 7/10 ≤ H p x := by
  have hd : 0 < 1+p.a-x := lt_of_lt_of_le (by norm_num) (Hpos hp hu)
  apply (le_div_iff₀ hd).mpr
  linarith only [hp.upper,hl]

theorem Hmax (hp : Regular p) {x : K} (hu : x ≤ 1) : H p x ≤ 3 := by
  have hd : 0 < 1+p.a-x := lt_of_lt_of_le (by norm_num) (Hpos hp hu)
  apply (div_le_iff₀ hd).mpr
  linarith only [hp.lower,hu]

theorem Hmono (hp : Regular p) {x y : K} (h : x ≤ y) (hu : y ≤ 1) :
    H p x ≤ H p y :=
  one_div_le_one_div_of_le (lt_of_lt_of_le (by norm_num) (Hpos hp hu))
    (sub_le_sub le_rfl h)

theorem priceMono (hp : Regular p) {x y : K} (hl : 0 ≤ x) (h : x ≤ y) (hu : y ≤ 1) :
    priceF p x ≤ priceF p y := by
  have h₁ := Hmin hp hl (h.trans hu)
  have h₂ := Hmin hp (hl.trans h) hu
  have h₃ : (3/8:K) ≤ H p x*H p y := by
    exact le_trans (by norm_num : (3/8:K) ≤ 7/10*(7/10))
      (mul_le_mul h₁ h₂ (by norm_num) (le_trans (by norm_num) h₁))
  have he : H p y-H p x = H p x*H p y*(y-x) := by
    have hd : 0 < 1+p.a-x := lt_of_lt_of_le (by norm_num) (Hpos hp (h.trans hu))
    have hd' : 0 < 1+p.a-y := lt_of_lt_of_le (by norm_num) (Hpos hp hu)
    unfold H
    field_simp
    ring
  unfold priceF
  linarith only [he,mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr h)]

end Cert.Large
