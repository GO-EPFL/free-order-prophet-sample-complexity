import FreeOrder.Upper.TriggerOffer
import FreeOrder.Upper.RaisedMoments

/-! A single training offer estimates the entire cumulative qualification
curve. The estimate and its centered version remain bounded for all data. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Pooling
open scoped Classical
namespace FreeOrder.Upper.Clock
variable {n : ℕ} {η t : ℝ} {X : ℝ → ℝ}

def signal (a : ℝ) (X : ℝ → ℝ) (z : ℝ × ℝ) (u : ℝ) :=
  if X u < offer a z then (1:ℝ) else 0
def sampleHazard (a : ℝ) (X : ℝ → ℝ) (z : ℝ × ℝ) (t : ℝ) :=
  ∫ u in Icc t 1, signal a X z u
def sampleCenter (η a : ℝ) (X : ℝ → ℝ) (z : ℝ × ℝ) :=
  (∫ u in Icc η 1, sampleHazard a X z u)/(1-η)

lemma signal_meas (a : ℝ) (hX : Measurable X) :
    Measurable (Function.uncurry (signal a X)) :=
  Measurable.ite (measurableSet_lt (hX.comp measurable_snd) ((offer_meas a).comp measurable_fst))
    measurable_const measurable_const

lemma signal_unit (a : ℝ) (X : ℝ → ℝ) (z : ℝ × ℝ) (t : ℝ) :
    signal a X z t ∈ Icc (0:ℝ) 1 := by unfold signal; split <;> simp

lemma hazard_meas (a : ℝ) (hX : Measurable X) :
    Measurable (Function.uncurry (sampleHazard a X)) := by
  let A := {z : ((ℝ × ℝ) × ℝ) × ℝ | z.1.2 ≤ z.2 ∧ z.2 ≤ 1}
  have hA : MeasurableSet A := (measurableSet_le (measurable_snd.comp measurable_fst)
    measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
  have hf := (signal_meas a hX).comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_snd : Measurable (Prod.snd : ((ℝ × ℝ) × ℝ) × ℝ → ℝ)))
  have hm := ((hf.indicator hA).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  convert hm using 1
  funext z
  change (∫ u in Icc z.2 1, signal a X z.1 u) = _
  rw [← integral_indicator measurableSet_Icc]
  rfl

lemma sampleHazard_unit (a : ℝ) (X : ℝ → ℝ) (z : ℝ × ℝ) (ht : 0 ≤ t) :
    sampleHazard a X z t ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun u => (signal_unit _ _ _ u).1,?_⟩
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => (signal_unit _ _ _ u).1)
    (integrable_const (1:ℝ)) (Filter.Eventually.of_forall fun u => (signal_unit _ _ _ u).2)).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Icc]
  exact max_le (sub_le_self _ ht) zero_le_one

lemma sampleHazard_int (a : ℝ) (hX : Measurable X) (z : ℝ × ℝ) (hη : 0 ≤ η) :
    IntegrableOn (sampleHazard a X z) (Icc η 1) := by
  have hm : Measurable (sampleHazard a X z) := (hazard_meas a hX).comp measurable_prodMk_left
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have h := sampleHazard_unit a X z (hη.trans ht.1)
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

lemma sampleCenter_unit (a : ℝ) (X : ℝ → ℝ) (z : ℝ × ℝ) (hη : η ∈ Ico (0:ℝ) 1) :
    sampleCenter η a X z ∈ Icc (0:ℝ) 1 := by
  have h : ∀ᵐ u ∂volume.restrict (Icc η 1), sampleHazard a X z u ∈ Icc (0:ℝ) 1 :=
    ae_restrict_of_forall_mem measurableSet_Icc fun u hu => sampleHazard_unit a X z (hη.1.trans hu.1)
  refine ⟨div_nonneg (integral_nonneg_of_ae (h.mono fun _ hu => hu.1)) (sub_nonneg.mpr hη.2.le),?_⟩
  rw [sampleCenter,div_le_one (sub_pos.mpr hη.2)]
  refine (integral_mono_of_nonneg (h.mono fun _ hu => hu.1) (integrable_const (1:ℝ))
    (h.mono fun _ hu => hu.2)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hη.2.le)]

variable (P : Instance n) (i : Fin n)
theorem sampleHazard_mean (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (a : ℝ) (hX : Measurable X) (t : ℝ) :
    (∫ z, sampleHazard a X z t ∂marks P i) = raisedHazard (censored P a) i X t := by
  have hi : Integrable (Function.uncurry (signal a X)) ((marks P i).prod (volume.restrict (Icc t 1))) := by
    apply Integrable.of_bound (signal_meas a hX).aestronglyMeasurable 1
    filter_upwards with z
    have h := signal_unit a X z.1 z.2
    change ‖signal a X z.1 z.2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  unfold sampleHazard raisedHazard
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with u
  have hm := offer_law P i hP a
  rw [tail,← hm.map_eq,map_measureReal_apply hm.measurable measurableSet_Ioi,
    ← integral_indicator_one (hm.measurable measurableSet_Ioi)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [signal,Set.indicator_apply,mem_preimage,mem_Ioi,Pi.one_apply]

theorem sampleCenter_mean (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (a : ℝ)
    (hX : Measurable X) (hη : 0 ≤ η) :
    (∫ z, sampleCenter η a X z ∂marks P i) = raisedMean (censored P a) i X η := by
  have hi : Integrable (Function.uncurry (sampleHazard a X))
      ((marks P i).prod (volume.restrict (Icc η 1))) := by
    apply Integrable.of_bound (hazard_meas a hX).aestronglyMeasurable 1
    have ht : ∀ᵐ z ∂(marks P i).prod (volume.restrict (Icc η 1)), z.2 ∈ Icc η 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [ht] with z hz
    have h := sampleHazard_unit a X z.1 (hη.trans hz.1)
    change ‖sampleHazard a X z.1 z.2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2
  unfold sampleCenter raisedMean
  rw [integral_div,integral_integral_swap hi]
  simp_rw [sampleHazard_mean P i hP a hX]
end FreeOrder.Upper.Clock
end
