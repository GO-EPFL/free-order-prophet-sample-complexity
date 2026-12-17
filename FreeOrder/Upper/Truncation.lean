import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truncating a calibrated score

The good set A is any measurable multiplier neighborhood. Outside A
the population rank is separated from the target by δ. Inside A an
inverse slope c gives the multiplier error. These statements use only
a scalar score and so also apply conditionally on a frozen pilot law.
-/

noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Set Ω} {Z L T : Ω → ℝ} {C δ c d : ℝ}

theorem bad_rank_mass (hA : MeasurableSet A)
    (h2 : Integrable (fun x ↦ (Z x - C)^2) μ)
    (hδ : 0 ≤ δ)
    (hbad : ∀ x ∉ A, δ ≤ |Z x - C|) :
    μ.real Aᶜ * δ^2 ≤ ∫ x, (Z x - C)^2 ∂μ := by
  calc
    _ = ∫ _ in Aᶜ, δ^2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in Aᶜ, (Z x - C)^2 ∂μ := by
      apply setIntegral_mono_on (integrable_const _).integrableOn h2.integrableOn hA.compl
      intro x hx
      simpa only [sq_abs] using pow_le_pow_left₀ hδ (hbad x hx) 2
    _ ≤ _ := setIntegral_le_integral h2 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- First-order calibration error after discarding bad multipliers.
There is no absolute deviation term on the good event. -/
theorem truncated_rank_bias (hA : MeasurableSet A) (hi : Integrable Z μ)
    (hm : (∫ x, Z x ∂μ) = C) (hbound : ∀ x, |Z x - C| ≤ 1)
    (heq : ∀ x ∈ A, T x = Z x) :
    |∫ x in A, T x - C ∂μ| ≤ μ.real Aᶜ := by
  have h0 : (∫ x, Z x-C ∂μ) = 0 := by
    rw [integral_sub hi (integrable_const _), hm, integral_const, probReal_univ, one_smul, sub_self]
  have hall := integral_add_compl hA (hi.sub' (integrable_const C))
  rw [h0, add_eq_zero_iff_eq_neg] at hall
  have hb := norm_setIntegral_le_of_norm_le_const (μ := μ)
    (f := fun x ↦ Z x - C) (C := 1) (measure_lt_top μ Aᶜ)
    (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hbound x)
  have he : (∫ x in A, T x - C ∂μ) = ∫ x in A, Z x - C ∂μ :=
    setIntegral_congr_fun hA (fun x hx ↦ congrArg (fun z ↦ z - C) (heq x hx))
  rw [he, hall, abs_neg]
  simpa only [Real.norm_eq_abs, one_mul] using hb

/-- The inverse estimate needs no density of the score law. It applies
whenever the local slope bound gives c |λ−1| ≤ |Z−C| + d. -/
theorem truncated_rank_mse (hA : MeasurableSet A)
    (h2 : Integrable (fun x ↦ (Z x - C)^2) μ)
    (hL : IntegrableOn (fun x ↦ (L x - 1)^2) A μ)
    (hc : 0 ≤ c)
    (hinv : ∀ x ∈ A, c * |L x - 1| ≤ |Z x - C| + d) :
    c^2 * (∫ x in A, (L x - 1)^2 ∂μ) ≤
      2 * (∫ x, (Z x - C)^2 ∂μ) + 2 * d^2 := by
  have hi : Integrable (fun x ↦ 2 * (Z x-C)^2 + 2*d^2) μ :=
    (h2.const_mul 2).add (integrable_const _)
  calc
    _ = ∫ x in A, c^2 * (L x-1)^2 ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ x in A, 2*(Z x-C)^2 + 2*d^2 ∂μ := by
      apply setIntegral_mono_on (hL.const_mul _) hi.integrableOn hA
      intro x hx
      have hp := pow_le_pow_left₀ (mul_nonneg hc (abs_nonneg _)) (hinv x hx) 2
      rw [mul_pow, sq_abs] at hp
      nlinarith only [hp, sq_nonneg (|Z x-C| - d), sq_abs (Z x-C)]
    _ ≤ ∫ x, 2*(Z x-C)^2 + 2*d^2 ∂μ := by
      apply setIntegral_le_integral hi
      exact Filter.Eventually.of_forall (fun x ↦ by
        change 0 ≤ 2*(Z x-C)^2 + 2*d^2
        exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (mul_nonneg (by norm_num) (sq_nonneg _)))
    _ = _ := by
      rw [integral_add (h2.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]

end FreeOrder.Upper
