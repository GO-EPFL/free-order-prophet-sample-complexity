import FreeOrder.Upper.RaisedMass
import FreeOrder.Upper.Reach

/-! The density integrates to one. Its projected component has a second
cancellation against the reference survival. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Pooling
variable {η t x D b ε : ℝ} {X g : ℝ → ℝ}
variable {n : ℕ} (P : Instance n) (i : Fin n)

theorem prefix_moments (hη : η ∈ Ico (0:ℝ) 1) (hg : IntegrableOn g (Icc η 1)) :
    let ψ := adjustment (prefixLaw η) (prefixWeight η) referenceSurvival g
    (∫ t in Icc η 1, ψ t) = 0 ∧ (∫ t in Icc η 1, referenceSurvival t * ψ t) = 0 := by
  have hw : Integrable (prefixWeight η) (prefixLaw η) :=
    (show Continuous (prefixWeight η) from continuous_id.sub continuous_const).integrableOn_Icc
  exact adjustment_moments _ _ _ _ hw (survival_integrable hw)
    (survival_integrable (survival_integrable hw)) (weight_integrable hg)
    (survival_integrable (weight_integrable hg)) (prefix_gram hη).ne'

theorem raisedTilt_integrable (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hη : η ≤ 1)
    (hX : Measurable X) (hx : ∀ u ∈ Icc η 1, 0 ≤ X u) (D : ℝ) :
    IntegrableOn (raisedTilt P i X η D) (Icc η 1) := by
  have hA : IntegrableOn (raisedHazard P i X) (Icc η 1) :=
    (raisedHazard_continuous P i hX hη).integrableOn_Icc
  have hJ := prefix_adjustment_integrable (raisedExcess_integrable P i hP hX hx)
  exact ((hA.sub' (integrable_const _)).const_mul _).add (hJ.const_mul _)

theorem raisedTilt_zero (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hη : η ∈ Ico (0:ℝ) 1)
    (hX : Measurable X) (hx : ∀ u ∈ Icc η 1, 0 ≤ X u) (D : ℝ) :
    (∫ t in Icc η 1, raisedTilt P i X η D t) = 0 := by
  have hA : IntegrableOn (raisedHazard P i X) (Icc η 1) :=
    (raisedHazard_continuous P i hX hη.2.le).integrableOn_Icc
  have hI := raisedExcess_integrable P i hP hX hx
  have hJ := prefix_adjustment_integrable hI
  unfold raisedTilt
  rw [integral_add ((hA.sub' (integrable_const _)).const_mul _) (hJ.const_mul _),
    integral_const_mul,integral_const_mul,integral_sub hA (integrable_const _),
    setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hη.2.le),
    smul_eq_mul,raisedMean,mul_div_cancel₀ _ (sub_pos.mpr hη.2).ne',
    (prefix_moments hη hI).1]
  ring

theorem projected_reach_error (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hη : η ∈ Ico (0:ℝ) 1)
    (hX : Measurable X) (hx : ∀ u ∈ Icc η 1, 0 ≤ X u) (hg : ContinuousOn g (Icc η 1))
    (he : 0 ≤ ε) (hclose : ∀ t ∈ Icc η 1, |g t-referenceSurvival t| ≤ ε) :
    |∫ t in Icc η 1, g t * adjustment (prefixLaw η) (prefixWeight η) referenceSurvival
      (raisedExcess P i X) t| ≤ ε*(2*projectionNorm η*((1-η)*raisedMean P i X η)) := by
  have hI := raisedExcess_integrable P i hP hX hx
  have hJ := prefix_adjustment_integrable hI
  exact (reach_error_integral (prefix_moments hη hI).2
    (IntegrableOn.continuousOn_mul hg hJ isCompact_Icc) (survival_integrable hJ) hJ
    (ae_restrict_of_forall_mem measurableSet_Icc hclose)).trans
      (mul_le_mul_of_nonneg_left (raisedProjection_mass P i hP hη hX hx) he)

end FreeOrder.Upper.Pooling
end
