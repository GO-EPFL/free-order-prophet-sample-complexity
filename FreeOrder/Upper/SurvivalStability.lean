import FreeOrder.Upper.LogStability

/-! Uniform survival estimates on closed subintervals away from the last
inspection. The reference curve integrates exactly to the i.i.d. root. -/
noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock

def referenceSurvival (t : ℝ) := Cert.IID.Scalar.fraction * velocity (Z t)
def flowSurvival (N v : ℝ → ℝ) (t : ℝ) := Real.exp (-(∫ u in Icc t 1, N (v u)))

lemma fraction_pos : 0 < Cert.IID.Scalar.fraction := by
  linarith only [Cert.IID.Scalar.fractionBounds.1]

lemma reference_survival_positive (t : ℝ) : 0 < referenceSurvival t :=
  mul_pos fraction_pos (velocity_bounds (Z_range t)).1

lemma reference_survival_continuous : Continuous referenceSurvival :=
  continuous_const.mul (velocity_continuous.comp Z_continuous)

theorem reference_start : referenceSurvival 1 = 1 := by
  simp [referenceSurvival,Z_one,velocity,fraction_pos.ne']

theorem reference_end : referenceSurvival 0 = 1 - Cert.IID.Scalar.fraction := by
  simp [referenceSurvival,Z_zero,velocity,mul_sub,fraction_pos.ne']

theorem reference_duration :
    (∫ t in Icc (0:ℝ) 1, referenceSurvival t) = Cert.IID.Scalar.fraction := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    Z_continuous.continuousOn (fun _ ht => Z_deriv ht)
    ((velocity_continuous.comp Z_continuous).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,Z_one,Z_zero,sub_zero] at h
  unfold referenceSurvival
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc]
  rw [h,mul_one]

lemma velocity_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt velocity (-Real.log x) x := by
  have hlog := Real.hasDerivAt_mul_log hx.ne'
  have hd := ((hasDerivAt_id' x).sub hlog).const_add (Cert.IID.Scalar.fraction⁻¹-1)
  have he : velocity = fun y => Cert.IID.Scalar.fraction⁻¹-1+(y-y*Real.log y) := by
    funext y
    simp only [velocity,mul_sub,mul_one]
  rw [he]
  convert hd using 1 <;> first | rfl | ring

lemma log_reference_derivative {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => Real.log (referenceSurvival u)) (-Real.log (Z t)) t := by
  have h := ((((velocity_deriv (Z_interior ht).1).comp t (Z_deriv ht)).const_mul
    Cert.IID.Scalar.fraction).log (reference_survival_positive t).ne')
  have h0 := fraction_pos.ne'
  have h1 := (velocity_bounds (Z_range t)).1.ne'
  rw [show Cert.IID.Scalar.fraction * (-Real.log (Z t) * velocity (Z t)) /
        (Cert.IID.Scalar.fraction * (velocity ∘ Z) t) = -Real.log (Z t) by
      simp only [Function.comp_apply]
      field_simp] at h
  exact h

lemma reference_log_integrable {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    IntegrableOn (fun u => -Real.log (Z u)) (Icc t 1) :=
  ((Z_continuous.continuousOn.log (fun _ hu =>
    (Z_positive ⟨ht.1.trans_le hu.1,hu.2⟩).ne')).neg).integrableOn_Icc

theorem reference_cumulative {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    Real.exp (-(∫ u in Icc t 1, -Real.log (Z u))) = referenceSurvival t := by
  have hc : Continuous (fun u => Real.log (referenceSurvival u)) :=
    reference_survival_continuous.log (fun u => (reference_survival_positive u).ne')
  have hd (u : ℝ) (hu : u ∈ Ioo t 1) :
      HasDerivAt (fun u => Real.log (referenceSurvival u)) (-Real.log (Z u)) u :=
    log_reference_derivative ⟨ht.1.trans hu.1,hu.2⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
    hc.continuousOn hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
      ((reference_log_integrable ht).mono_set Ioc_subset_Icc_self))
  rw [intervalIntegral.integral_of_le ht.2,reference_start,Real.log_one,zero_sub] at h
  rw [integral_Icc_eq_integral_Ioc,h,neg_neg,Real.exp_log (reference_survival_positive t)]

theorem uniform_survival {N v : ℝ → ℝ} {b η δ t : ℝ}
    (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Measurable N) (hb : 0 < b) (hv : Continuous v) (hz : v 0 = 0)
    (hd : ∀ u, HasDerivAt v (comparisonRate N b (v u)) u)
    (he : ∀ u, elapsedTime (comparisonRate N b) (v u) = u)
    (hη : η ∈ Ioc (0:ℝ) 1) (hδ : 0 < δ) (ht : t ∈ Icc η 1) :
    |flowSurvival N v t - referenceSurvival t| ≤
      δ + (2 * surplus N b (v 1) / b) / (Z η * (1-Real.exp (-δ))) := by
  have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨hη.1.trans_le ht.1,ht.2⟩
  obtain ⟨hint,hu⟩ := log_error_integral hN hn hm hb hv hz hd he hη hδ ht
  have hlog := reference_log_integrable ht'
  have him : IntegrableOn (fun u => N (v u) - (-Real.log (Z u))) (Icc t 1) := by
    apply hint.mono' ((hm.comp hv.measurable).sub
      Z_continuous.measurable.log.neg).aestronglyMeasurable
    filter_upwards with u
    change ‖N (v u) - (-Real.log (Z u))‖ ≤ |N (v u) + Real.log (Z u)|
    rw [Real.norm_eq_abs,sub_neg_eq_add]
  have hi : IntegrableOn (fun u => N (v u)) (Icc t 1) := by
    have h := him.add hlog
    rw [show ((fun u => N (v u) - (-Real.log (Z u))) + (fun u => -Real.log (Z u))) =
        (fun u => N (v u)) by ext u; simp only [Pi.add_apply,sub_add_cancel]] at h
    exact h
  have hl : 0 ≤ ∫ u in Icc t 1, -Real.log (Z u) :=
    integral_nonneg (fun u => neg_nonneg.mpr (Real.log_nonpos (Z_range u).1 (Z_range u).2))
  rw [flowSurvival,← reference_cumulative ht']
  refine (FreeOrder.Lower.exp_neg_lipschitz (integral_nonneg (fun u => hn (v u))) hl).trans ?_
  rw [← integral_sub hi hlog]
  simp only [sub_neg_eq_add]
  exact abs_integral_le_integral_abs.trans hu

end FreeOrder.Upper.Pooling
end
