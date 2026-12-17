import FreeOrder.Upper.CensoredProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A lower-tail estimate from the integrated scalar gap

No insertion of a low-value Poisson mark is required. If the maximum CDF
is large near the origin, a whole interval of values contributes to the
divergence. Choosing this interval from the CDF itself handles thresholds
zero and vanishing gap without division by the threshold.
-/

noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper.Pooling

def divergence (r s : ℝ) := s-r+r*Real.log (r/s)

def cutGap (V : ℝ) (z G : ℝ → ℝ) :=
  ∫ x in Icc 0 V, divergence (z x) (G x)

theorem divergence_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    0 ≤ divergence r s := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simpa [divergence] using hs.le
  have ht := Real.log_le_sub_one_of_pos (div_pos hs h)
  rw [Real.log_div hs.ne' h.ne'] at ht
  have hx := mul_le_mul_of_nonneg_left ht h.le
  rw [mul_sub r (s/r), mul_div_cancel₀ _ h.ne'] at hx
  unfold divergence
  rw [Real.log_div h.ne' hs.ne']
  linarith only [hx]

/-- A tangent at ratio two turns relative entropy into a one-sided linear
bound. The coarser coefficient one only uses log 2 ≤ 1. -/
theorem divergence_lower {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    s/2-r ≤ divergence r s := by
  have hh := divergence_nonneg hr (half_pos hs)
  rcases hr.eq_or_lt with h|h
  · subst r
    simp only [divergence,sub_zero,zero_mul,add_zero]
    linarith
  unfold divergence at *
  rw [Real.log_div h.ne' (half_pos hs).ne',
    Real.log_div hs.ne' (by norm_num : (2:ℝ) ≠ 0)] at hh
  rw [Real.log_div h.ne' hs.ne']
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith only [hh,mul_le_mul_of_nonneg_left hlog h.le]

variable {V L F : ℝ} {z G : ℝ → ℝ}

theorem cutGap_nonneg (hz : ∀ x ∈ Icc 0 V, 0 ≤ z x)
    (hG : ∀ x ∈ Icc 0 V, 0 < G x) :
    0 ≤ cutGap V z G :=
  setIntegral_nonneg measurableSet_Icc (fun x hx ↦ divergence_nonneg (hz x hx) (hG x hx))

/-- If z is at most L x, the value interval [y, 2y] sees at least
G(x)/2 − 2Ly in discrepancy per unit length whenever x ≤ y. -/
theorem cutGap_interval (hL : 0 ≤ L)
    (hz : ∀ t ∈ Icc 0 V, 0 ≤ z t ∧ z t ≤ L*t)
    (hG : ∀ t ∈ Icc 0 V, 0 < G t) (hmono : Monotone G)
    (hi : IntegrableOn (fun t ↦ divergence (z t) (G t)) (Icc 0 V))
    {x y : ℝ} (hy : 0 ≤ y) (hxy : x ≤ y) (hyV : 2*y ≤ V) :
    y*(G x/2-2*L*y) ≤ cutGap V z G := by
  have hsub : Icc y (2*y) ⊆ Icc 0 V := Icc_subset_Icc hy hyV
  have hn : 0 ≤ᵐ[volume.restrict (Icc 0 V)] (fun t ↦ divergence (z t) (G t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact divergence_nonneg (hz t ht).1 (hG t ht)
  calc
    _ = ∫ _ in Icc y (2*y), G x/2-2*L*y := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : y ≤ 2*y),smul_eq_mul]
      ring
    _ ≤ ∫ t in Icc y (2*y), divergence (z t) (G t) := by
      apply setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (hi.mono_set hsub) measurableSet_Icc
      intro t ht
      have hmt := hmono (hxy.trans ht.1)
      have hb := (hz t (hsub ht)).2.trans (mul_le_mul_of_nonneg_left ht.2 hL)
      apply le_trans _ (divergence_lower (hz t (hsub ht)).1 (hG t (hsub ht)))
      linarith only [hmt,hb]
    _ ≤ _ := setIntegral_mono_set hi hn (Filter.Eventually.of_forall fun _ ht ↦ hsub ht)

/-- Uniform CDF estimate for the actual lower-tail comparison.
It holds also at x = 0 and for F = 0. -/
theorem cutGap_cdf_bound (hL : 1 ≤ L) (hV : 1 ≤ L*V) (hF : 0 ≤ F)
    (hz : ∀ t ∈ Icc 0 V, 0 ≤ z t ∧ z t ≤ L*t)
    (hG : ∀ t ∈ Icc 0 V, 0 < G t) (h1 : ∀ t, G t ≤ 1)
    (hmono : Monotone G)
    (hi : IntegrableOn (fun t ↦ divergence (z t) (G t)) (Icc 0 V))
    (hgap : cutGap V z G ≤ 2*F) {x : ℝ} (hx : 0 ≤ x) :
    G x ≤ 8*L*(x + Real.sqrt F) := by
  have hpos : 0 < L := by linarith only [hL]
  have ht : 0 < 8*L := by positivity
  have hs := Real.sqrt_nonneg F
  rcases le_total (G x) (8*L*x) with hx' | hx'
  · exact hx'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) ht.le)
  let y := G x / (8*L)
  have hy : x ≤ y := (le_div_iff₀ ht).mpr (by linarith only [hx'])
  have hy0 := hx.trans hy
  have he : y*(8*L) = G x := div_mul_cancel₀ _ ht.ne'
  have hyV : 2*y ≤ V := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [he, hV, h1 x]
  have hb := (cutGap_interval hpos.le hz hG hmono hi hy0 hy hyV).trans hgap
  have hb' : L * y^2 ≤ F := by
    rw [← he] at hb
    linarith only [hb]
  have hsq : y^2 ≤ F := by
    exact (le_mul_of_one_le_left (sq_nonneg _) hL).trans hb'
  have hyr : y ≤ Real.sqrt F :=
    (pow_le_pow_iff_left₀ hy0 hs (by decide : (2:ℕ) ≠ 0)).mp
      (hsq.trans_eq (Real.sq_sqrt hF).symm)
  rw [← he,mul_comm y]
  exact mul_le_mul_of_nonneg_left (hyr.trans (le_add_of_nonneg_left hx)) ht.le

open FreeOrder.Model

/-- Full pooling bill with the low CDF hypothesis removed. The analytic
input is a bound on the area discrepancy for the censored maximum. -/
theorem censor_and_pool_of_cutGap {n : ℕ} (P : Instance n)
    (hB : ∀ i, ∀ᵐ y ∂P.law i, y ≤ 1)
    {a a₀ d : ℝ} (ha : 0 ≤ a) (ha₀ : 0 < a₀) (haa : 2*a ≤ a₀) (ha₁ : a₀ ≤ 1)
    (hd : 0 ≤ d) (hdm : ∀ i, moment P i ≤ d)
    (hL : 1 ≤ L) (hV : 1 ≤ L*V) (hF : 0 ≤ F)
    (hz : ∀ t ∈ Icc 0 V, 0 ≤ z t ∧ z t ≤ L*t)
    (hi : IntegrableOn (fun t ↦ divergence (z t) (poissonCDF (censored P a) t)) (Icc 0 V))
    (hgap : cutGap V z (poissonCDF (censored P a)) ≤ 2*F) :
    let Y := censored P a
    let K := 8*L
    P.expectedMaximum - poissonMaximum Y ≤
      2*a*(K*(2*a+Real.sqrt F)) + F/4 + (K+4*K^2)*cappedMass Y a₀ +
      ((∫ x in Icc a₀ 1, poissonCDF Y x * (∑ i, (tail Y x i)^2)/2) +
      d/(2*a₀^3) * squareMass P) := by
  let Y := censored P a
  have hmono : Monotone (poissonCDF Y) :=
    fun _ _ h ↦ Real.exp_le_exp.mpr (neg_le_neg (Y.tailCount_antitone h))
  apply censor_and_pool P hB ha ha₀ haa ha₁ hd hdm
    (by linarith : 0 ≤ 8*L) hF
  intro x hx
  exact cutGap_cdf_bound hL hV hF hz (fun _ _ ↦ Real.exp_pos _)
    (fun t ↦ (poissonCDF_unit Y t).2) hmono hi hgap hx.1

end FreeOrder.Upper.Pooling
