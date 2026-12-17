import FreeOrder.Upper.ProjectionBounds

/-! Uniformity at the terminal endpoint and linear perturbation of
the projection under changes to the threshold curve. -/
noncomputable section
open Set MeasureTheory
namespace FreeOrder.Upper.Pooling
variable {η t M c : ℝ} {f g : ℝ → ℝ}

lemma prefix_weighted_continuous (hf : Continuous f) :
    ContinuousOn (fun η => ∫ t, f t*prefixWeight η t ∂prefixLaw η) (Icc (0:ℝ) (1/2)) := by
  have hc (g : ℝ → ℝ) (hg : Continuous g) :
      Continuous (fun η => ∫ t in η..1, g t) := by
    have he := (intervalIntegral.continuous_primitive (μ:=volume)
      (fun a b => hg.intervalIntegrable a b) 1).neg
    exact he.congr (fun η => (intervalIntegral.integral_symm 1 η).symm)
  have h := (hc (fun t => f t*t) (hf.mul continuous_id)).sub ((hc f hf).mul continuous_id)
  apply h.continuousOn.congr
  intro η hη
  have hh : η ≤ 1 := hη.2.trans (by norm_num)
  have hi : IntervalIntegrable (fun t => f t*t) volume η 1 := (hf.mul continuous_id).intervalIntegrable η 1
  dsimp only [prefixWeight,prefixLaw,Pi.sub_apply,Pi.mul_apply,id]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hh,
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_sub hi
      ((hf.intervalIntegrable _ _).mul_const _)]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem uniform_projectionNorm :
    ∃ K ≥ (1:ℝ), ∀ η ∈ Icc (0:ℝ) (1/2), projectionNorm η ≤ K := by
  have hw := prefix_weighted_continuous (f:=fun _ => 1) continuous_const
  simp only [one_mul] at hw
  have hq := prefix_weighted_continuous reference_survival_continuous
  have hqq := prefix_weighted_continuous
    (reference_survival_continuous.mul reference_survival_continuous)
  simp only [Pi.mul_apply,mul_assoc] at hqq
  have hd : ContinuousOn (fun η => gramDet (prefixLaw η) (prefixWeight η) referenceSurvival)
      (Icc (0:ℝ) (1/2)) := (hw.mul hqq).sub (hq.pow 2)
  have hu : ContinuousOn projectionNorm (Icc (0:ℝ) (1/2)) :=
    continuousOn_const.add (continuousOn_const.div hd (fun _ h =>
      (prefix_gram ⟨h.1,h.2.trans_lt (by norm_num)⟩).ne'))
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine ⟨max 1 K,le_max_left _ _,fun η hη => ?_⟩
  exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hK η hη).trans (le_max_right _ _))

lemma adjustment_sub_mul (hf : IntegrableOn f (Icc η 1)) (hg : IntegrableOn g (Icc η 1))
    (c t : ℝ) :
    let μ := prefixLaw η
    let w := prefixWeight η
    let q := referenceSurvival
    adjustment μ w q (fun u => f u - c*g u) t =
      adjustment μ w q f t - c * adjustment μ w q g t := by
  intro μ w q
  have hw : (∫ u, (f u-c*g u)*w u ∂μ) = (∫ u, f u*w u ∂μ) - c*(∫ u, g u*w u ∂μ) := by
    rw [← integral_const_mul,← integral_sub (weight_integrable hf) ((weight_integrable hg).const_mul _)]
    apply integral_congr_ae
    filter_upwards with t
    ring
  have hq : (∫ u, q u*((f u-c*g u)*w u) ∂μ) =
      (∫ u, q u*(f u*w u) ∂μ) - c*(∫ u, q u*(g u*w u) ∂μ) := by
    rw [← integral_const_mul,← integral_sub (survival_integrable (weight_integrable hf))
      ((survival_integrable (weight_integrable hg)).const_mul _)]
    apply integral_congr_ae
    filter_upwards with t
    ring
  simp only [adjustment,residual,intercept,FreeOrder.Upper.slope,hw,hq]
  ring

theorem adjustment_transfer (hη : η ∈ Ico (0:ℝ) 1) (hf : IntegrableOn f (Icc η 1))
    (hg : IntegrableOn g (Icc η 1)) (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc η 1, |f t-c*g t| ≤ M) (ht : t ∈ Icc η 1) :
    let μ := prefixLaw η
    let w := prefixWeight η
    let q := referenceSurvival
    |adjustment μ w q f t - c*adjustment μ w q g t| ≤ projectionNorm η * M := by
  intro μ w q
  rw [← adjustment_sub_mul hf hg]
  exact adjustment_sup hη (hf.sub' (hg.const_mul _)) hM h ht

end FreeOrder.Upper.Pooling
end
