import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Scalar inequalities in the small-weight part of the load certificate

All results apply in a linearly ordered field. The hypotheses about series and
integrals are the starting points for the scalar algebra checked here.
-/

namespace Prophet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The two-term upper bound for v L. -/
theorem small_vL (a h v w Y L : K) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hvh : v*h = a*w) (hL : L ≤ h/2 + h*L/3) (hY : w*L ≤ Y) :
    v*L ≤ a * (w/2 + Y/3) := by
  calc
    _ ≤ v * (h/2 + h*L/3) := mul_le_mul_of_nonneg_left hL hv
    _ = (v*h)/2 + (v*h)*L/3 := by ring
    _ = a * (w/2 + w*L/3) := by rw [hvh]; ring
    _ ≤ _ := by gcongr

/-- The lower enclosure for the threshold gain prior to the cap. -/
theorem small_gain (a h v w Y L D P Mdiff : K)
    (ha : 0 ≤ a) (hcap : a ≤ 1/500) (hh : 0 < h)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hY : 0 ≤ Y)
    (hvh : v*h = a*w) (hlow : h/2 ≤ L) (hL : L ≤ h/2 + h*L/3)
    (hwL : w*L ≤ Y) (hP : 0 ≤ P) (hP3 : P ≤ 3)
    (hM : h*D/2 - (8/100)*h^2 ≤ Mdiff) :
    max 0 ((D + (3/8)*w)/2 - (8/100)*h - (9/1000)*w - (6/1000)*Y) ≤
      max 0 ((Mdiff + (3/8)*w*L - P^2*v*(h*L))/h) := by
  have hpen : P^2 * (v*L) ≤ (9/1000)*w + (6/1000)*Y := by
    have h0 : 0 ≤ L := by linarith only [hh, hlow]
    calc
      _ ≤ 3^2 * (a * (w/2 + Y/3)) :=
        mul_le_mul (by gcongr) (small_vL a h v w Y L ha hv hvh hL hwL)
          (mul_nonneg hv h0) (by norm_num)
      _ ≤ 3^2 * ((1/500) * (w/2 + Y/3)) := by gcongr
      _ = _ := by ring
  apply max_le_max (le_refl _)
  apply (le_div_iff₀ hh).mpr
  linarith only [hM, mul_le_mul_of_nonneg_left hlow hw,
    mul_le_mul_of_nonneg_right hpen hh.le]

/-- Both scalar residual enclosures, including the mixed correction to the lag. -/
theorem small_pair (a h v w Y L D P Mdiff σ T Tb η S D₀ B ρ saving : K)
    (ha : 0 < a) (hcap : a ≤ 1/500) (hh : 0 < h)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hY : 0 ≤ Y) (hD : 0 ≤ D)
    (hvh : v*h = a*w) (hlow : h/2 ≤ L) (hL : L ≤ h/2 + h*L/3)
    (hwL : w*L ≤ Y) (hP : 0 ≤ P) (hP3 : P ≤ 3)
    (hM : h*D/2 - (8/100)*h^2 ≤ Mdiff)
    (hslo : 994/1000 ≤ σ) (hshi : σ ≤ 1)
    (ht : 0 ≤ Tb) (htb : Tb ≤ T) (hsave : 0 ≤ saving) :
    let Qb := D + (3/8)*w
    let Q := max 0 (Qb - P^2*v*h)
    let Δ := max 0 ((Mdiff + (3/8)*w*L - P^2*v*(h*L))/h)
    let g₀ := max 0 (Qb/2 - (8/100)*h - (9/1000)*w - (6/1000)*Y)
    let Eb := Qb - (994/1000)*P*Tb + η*v - S + D₀
    let D₁ := B - (75/1000)*Y^2*(v/a)*ρ*(2-ρ)
    let R₀ := σ*(Q - P*T - Δ) + η*v + D₀ - S
    let R₁ := h*(σ*(Q - P*T) - saving + η*v + D₀ - S) + D₁
    R₀ ≤ Eb-g₀ ∧ R₁/h ≤ Eb+B/h-(75/1000)*Y^2*w*ρ*(2-ρ)/h^2 := by
  intro Qb Q Δ g₀ Eb D₁ R₀ R₁
  have hb : 0 ≤ Qb := by unfold Qb; positivity
  have hsq : 0 ≤ σ := by linarith only [hslo]
  have hq : Q ≤ Qb :=
    max_le hb (sub_le_self _ (by positivity))
  have hg : g₀ ≤ Qb := by
    exact max_le hb (by linarith only [hb, hh, hw, hY])
  have hdelta : g₀ ≤ Δ :=
    small_gain a h v w Y L D P Mdiff ha.le hcap hh hv hw hY hvh
      hlow hL hwL hP hP3 hM
  have htprod : (994/1000)*P*Tb ≤ σ*(P*T) := by
    rw [← mul_assoc]
    gcongr
  have hbase : σ * Q ≤ Qb := by
    simpa only [one_mul] using mul_le_mul hshi hq (le_max_left _ _) zero_le_one
  have hgain : σ * (Q-Δ) ≤ Qb-g₀ := by
    calc
      _ ≤ σ * (Qb-g₀) := mul_le_mul_of_nonneg_left (sub_le_sub hq hdelta) hsq
      _ ≤ 1 * (Qb-g₀) := mul_le_mul_of_nonneg_right hshi (sub_nonneg.mpr hg)
      _ = _ := one_mul _
  constructor
  · unfold R₀ Eb
    linarith only [hgain, htprod]
  · have heq : D₁ / h = B/h-(75/1000)*Y^2*w*ρ*(2-ρ)/h^2 := by
      have hrat : v/a=w/h := (div_eq_div_iff ha.ne' hh.ne').mpr (by
        rw [hvh, mul_comm a w])
      unfold D₁
      rw [hrat]
      field_simp
    have heq' : R₁ / h = σ*(Q-P*T) - saving + η*v + D₀ - S + D₁/h := by
      unfold R₁
      rw [add_div, mul_div_cancel_left₀ _ hh.ne']
    rw [heq', heq]
    unfold Eb
    linarith only [hbase, htprod, hsave]

/-- The small-h restriction after eliminating the auxiliary coordinate z. -/
theorem small_profile (a h v w Y x d z L : K)
    (ha : 0 < a) (hh : 0 < h) (hcap : a ≤ 1/500) (hw : 0 ≤ w)
    (hvh : v*h = a*w) (hz : z = v+a*(x-d)) (hd : d = Y-w*L)
    (hL : h+h^2/3+h^3/12 ≤ 2*L) (hy : 0 ≤ Y) (hx : 0 ≤ x)
    (hcomp : a ≤ z^2+2*a*d*(1+z)) :
    1-2*Y-2*v*x-(1/500)*x*(Y+x)+w*(h+h^2/3+h^3/12-v/h) ≤ 0 := by
  have hratio : v^2 = a*(v*w/h) := by
    field_simp
    linear_combination v * hvh
  have hmain : 1 ≤ v*w/h + 2*v*x + a*(x^2-d^2) + 2*d := by
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [hz] at hcomp
    linarith only [hcomp, hratio]
  have hs : a*(x^2-d^2) ≤ (1/500)*x*(Y+x) := by
    calc
      _ ≤ a*x^2 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg d)) ha.le
      _ ≤ (1/500)*x^2 := mul_le_mul_of_nonneg_right hcap (sq_nonneg x)
      _ ≤ _ := by linarith only [mul_nonneg hx hy]
  rw [hd] at hmain hs
  have he : w*(v/h) = v*w/h := by ring
  rw [mul_sub, he]
  linarith only [hmain, hs, mul_le_mul_of_nonneg_left hL hw]

/-- The cubic tail is negative on the whole unbounded interval. -/
theorem small_cubic (w : K) (hw : 8 ≤ w) :
    8 + (454/1000)*w - (75/1000)*w*(w-1)^2 < 0 := by
  have hw0 : 0 ≤ w := by linarith only [hw]
  have hs : (7:K)^2 ≤ (w-1)^2 := by
    gcongr
    linarith only [hw]
  linarith only [hw, mul_le_mul_of_nonneg_left hs hw0]

end Prophet
