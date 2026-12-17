import FreeOrder.Upper.NearEquality
import FreeOrder.Upper.Projection
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Convex.Slope

/-! The two moment constraints use the actual equality-case survival
on the reversed prefix [η,1], with weight t-η. -/
noncomputable section
open Set MeasureTheory
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock
variable {η b : ℝ} {f : ℝ → ℝ}

theorem reference_strict : StrictMonoOn referenceSurvival (Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) reference_survival_continuous.continuousOn
  rw [interior_Icc]
  intro t ht
  rw [(reference_derivative ht).deriv]
  have h := Z_interior ht
  exact mul_pos (neg_pos.mpr (Real.log_neg h.1 h.2)) (reference_survival_positive _)

theorem reference_path_strict (hb : 0 < b) : StrictMono (referencePath b) :=
  strictMono_of_hasDerivAt_pos (reference_path_derivative b)
    (fun t => div_pos hb (reference_survival_positive t))

def prefixLaw (η : ℝ) := (volume : Measure ℝ).restrict (Icc η 1)
def prefixWeight (η t : ℝ) := t-η

lemma weight_positive (η : ℝ) : ∀ᵐ t ∂prefixLaw η, 0 < prefixWeight η t := by
  unfold prefixLaw
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact sub_pos.mpr ht.1

theorem prefix_gram (hη : η ∈ Ico (0:ℝ) 1) :
    0 < gramDet (prefixLaw η) (prefixWeight η) referenceSurvival := by
  have hw : Continuous (prefixWeight η) := continuous_id.sub continuous_const
  have hq := reference_survival_continuous
  have hwi : Integrable (prefixWeight η) (prefixLaw η) := hw.integrableOn_Icc
  apply gramDet_pos _ _ _ hwi (hq.mul hw).integrableOn_Icc
    (hq.mul (hq.mul hw)).integrableOn_Icc (weight_positive η)
  · have hn : 0 ≤ᵐ[prefixLaw η] prefixWeight η := (weight_positive η).mono fun _ h => h.le
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro he
    have heq := (integral_eq_zero_iff_of_nonneg_ae hn hwi).mp he.symm
    have h1 := Measure.eqOn_Icc_of_ae_eq volume hη.2.ne heq hw.continuousOn continuousOn_const
      (right_mem_Icc.mpr hη.2.le)
    exact (sub_pos.mpr hη.2).ne' h1
  intro c hc
  have he := Measure.eqOn_Icc_of_ae_eq volume hη.2.ne hc hq.continuousOn continuousOn_const
  have hlt := reference_strict (Ico_subset_Icc_self hη) (right_mem_Icc.mpr zero_le_one) hη.2
  exact hlt.ne ((he (left_mem_Icc.mpr hη.2.le)).trans (he (right_mem_Icc.mpr hη.2.le)).symm)

def prefixGain (η : ℝ) (F : ℝ → ℝ) :=
  ∫ t, F t * adjustment (prefixLaw η) (prefixWeight η) referenceSurvival F t ∂prefixLaw η

theorem prefix_affine (hη : η ∈ Ico (0:ℝ) 1) (hc : ContinuousOn f (Icc η 1)) :
    0 ≤ prefixGain η f ∧
    (prefixGain η f = 0 → ∃ a d : ℝ, ∀ t ∈ Icc η 1, f t = a + d*referenceSurvival t) := by
  have hw : ContinuousOn (prefixWeight η) (Icc η 1) :=
    (continuous_id.sub continuous_const).continuousOn
  have hq : ContinuousOn referenceSurvival (Icc η 1) :=
    reference_survival_continuous.continuousOn
  have he := adjustment_gain (prefixLaw η) (prefixWeight η) referenceSurvival f
    hw.integrableOn_Icc (hq.mul hw).integrableOn_Icc (hq.mul (hq.mul hw)).integrableOn_Icc
    (hc.mul hw).integrableOn_Icc (hq.mul (hc.mul hw)).integrableOn_Icc
    (hc.mul (hc.mul hw)).integrableOn_Icc (prefix_gram hη).ne' (weight_positive η)
  refine ⟨he.2.1,?_⟩
  intro h
  have hx := he.2.2.mp h
  exact ⟨_,_,fun t ht => Measure.eqOn_Icc_of_ae_eq volume hη.2.ne hx hc
    (continuousOn_const.add (continuousOn_const.mul hq)) ht⟩

end FreeOrder.Upper.Pooling
end
