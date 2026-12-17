import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Algebra of the load potential

The input is the chain rule evaluated on a profile. Each scalar polynomial and
partial derivative value is arbitrary. The analytic differentiation and the
sign verification of the two residuals are separate mathematical steps.
-/

namespace Prophet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Change of coordinates for the term in the price polynomial A. -/
theorem price_coordinate (v w Y : K) (hv : 0 ≤ v) (hw : 0 < w) :
    let X := 6*v/(1+6*v)
    X*(1-X)*Y = w * (6*(v*Y/w)*(1-X)^2) := by
  intro X
  have h : X = 6*v*(1-X) := by
    unfold X
    field_simp
    ring
  calc
    X*(1-X)*Y = 6*v*(1-X)*(1-X)*Y := by rw [← h]
    _ = w * (6*(v*Y/w)*(1-X)^2) := by field_simp

/-- Chain rule for the final term. The cap condition is (1-C)g=(1-C)w.
At the kink g=0 only the product of g with its derivative occurs. -/
theorem cap_term (h w z C g ρ q qY : K)
    (hh : 0 < h) (hg : g=w*ρ) (hc : (1-C)*g=(1-C)*w) :
    -qY*(C*w)*g^2/h - 2*q*g*(w*(z/h-1+C))/h + q*g^2*z/h^2 =
      w * (-C*qY*g^2/h + 2*(1-C)*q*(w/h) - z/h*(q*(w/h)*ρ*(2-ρ))) := by
  rw [hg] at hc ⊢
  field_simp
  linear_combination 2*q*w*h * hc

/-- The two coefficients in the affine derivative of the potential. -/
theorem derivative_split (v h w Y u l C g ρ z A AX AY B BX BY Bu Bl q qY : K)
    (hv : 0 ≤ v) (hh : 0 < h) (hw : 0 < w)
    (hg : g=w*ρ) (hc : (1-C)*g=(1-C)*w) :
    let X := 6*v/(1+6*v)
    let e := v*Y/w
    let dX := -X*(1-X)
    let du := u*(1-u)*z/h
    let dl := l*(1-l)*(z/h-1)
    let dw := w*(z/h-1)
    let dY := C*w
    let dB := BX*dX+BY*dY+Bu*du+Bl*dl
    let dA := AX*dX+AY*dY
    let dU := dw*B+w*dB+(dX*Y+X*dY)*A+X*Y*dA -
      qY*dY*g^2/h-2*q*g*(dw+dY)/h+q*g^2*z/h^2
    let D₀ := -B-X*(1-X)*BX-l*(1-l)*Bl+C*w*BY -
      6*e*(1-X)^2*(A+X*AX)+C*X*(A+Y*AY) -
      C*qY*g^2/h+2*(1-C)*q*(w/h)
    let D₁ := B+l*(1-l)*Bl+u*(1-u)*Bu-q*(w/h)*ρ*(2-ρ)
    dU = w * (D₀ + z*D₁/h) := by
  intro X e dX du dl dw dY dB dA dU D₀ D₁
  have hx : X*(1-X)*Y = w * (6*e*(1-X)^2) := price_coordinate v w Y hv hw
  have hq := cap_term h w z C g ρ q qY hh hg hc
  unfold dU D₀ D₁ dA dB dY dw dl du dX
  linear_combination hq - (A+X*AX) * hx

/-- The residual inequalities at derivative endpoints imply the desired
upper bound for every intermediate derivative. -/
theorem interpolate (w h z f₀ f₁ v η D₀ D₁ C S : K)
    (hw : 0 ≤ w) (hh : 0 < h) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (h₀ : f₀ + η*v + D₀ - C*S ≤ 0)
    (h₁ : h*(f₁ + η*v + D₀ - C*S) + D₁ ≤ 0) :
    w*((1-z)*f₀+z*f₁) ≤ C*w*S - η*v*w - w*(D₀ + z*D₁/h) := by
  have hleft := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz1) h₀
  have hmid : f₁+η*v+D₀-C*S+D₁/h ≤ 0 := by
    apply (mul_le_mul_iff_right₀ hh).mp
    rw [mul_add, mul_div_cancel₀ _ hh.ne', mul_zero]
    exact h₁
  have hright := mul_nonpos_of_nonneg_of_nonpos hz hmid
  have hle := mul_nonpos_of_nonneg_of_nonpos hw (add_nonpos hleft hright)
  linear_combination hle

end Prophet
