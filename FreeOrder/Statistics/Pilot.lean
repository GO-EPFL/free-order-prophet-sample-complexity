import FreeOrder.Statistics.TrainingCoordinates
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 4. The empirical tail is computed from the actual independent
array. Its variance is controlled by the sum of tail probabilities,
with no factor depending on the number of labels. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace FreeOrder.Statistics
open FreeOrder.Model

variable {n k : ℕ}

def countAbove (t : ℝ) (x : Values n) : ℝ :=
  ∑ i, (Ioi t).indicator (1 : ℝ → ℝ) (x i)

theorem countAbove_measurable (t : ℝ) : Measurable (countAbove (n := n) t) := by
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply i)

theorem countAbove_range (t : ℝ) (x : Values n) : countAbove t x ∈ Icc (0:ℝ) n := by
  constructor
  · exact Finset.sum_nonneg fun i _ => by simp [Set.indicator]; split <;> norm_num
  · calc
      countAbove t x ≤ ∑ _ : Fin n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        simp [Set.indicator]
        split <;> norm_num
      _ = n := by simp

theorem countAbove_lp (P : Instance n) (t : ℝ) : MemLp (countAbove t) 2 P.valuesLaw :=
  memLp_of_bounded (Filter.Eventually.of_forall (countAbove_range t))
    (countAbove_measurable t).aestronglyMeasurable _

lemma countAbove_mean (P : Instance n) (t : ℝ) :
    (∫ x, countAbove t x ∂P.valuesLaw) = P.tailCount t := by
  let f := (Ioi t).indicator (1 : ℝ → ℝ)
  have hmeas : Measurable f := measurable_const.indicator measurableSet_Ioi
  have hint (i : Fin n) : Integrable (fun x : Values n => f (x i)) P.valuesLaw :=
    (measurePreserving_eval P.law i).integrable_comp_of_integrable
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
  change (∫ x : Values n, ∑ i, f (x i) ∂P.valuesLaw) = _
  rw [integral_finsetSum _ (fun i _ => hint i)]
  unfold Instance.tailCount
  apply Finset.sum_congr rfl
  intro i _
  have hh := integral_map (μ := P.valuesLaw) (measurable_pi_apply i).aemeasurable
    hmeas.aestronglyMeasurable
  have he : P.valuesLaw.map (fun x => x i) = P.law i := (measurePreserving_eval P.law i).map_eq
  rw [he] at hh
  exact hh.symm.trans (integral_indicator_one measurableSet_Ioi)

lemma countAbove_variance (P : Instance n) (t : ℝ) :
    variance (countAbove t) P.valuesLaw ≤ P.tailCount t := by
  let f := (Ioi t).indicator (1 : ℝ → ℝ)
  have hLp (i : Fin n) : MemLp f 2 (P.law i) :=
    memLp_indicator_const _ measurableSet_Ioi _ (Or.inr (measure_ne_top _ _))
  have hsum := variance_sum_pi (μ := P.law) (X := fun _ => f) hLp
  have he : (∑ i : Fin n, fun x : Values n => f (x i)) = countAbove t := by
    ext x
    simp only [Finset.sum_apply, countAbove, f]
  rw [he] at hsum
  rw [Instance.valuesLaw, hsum, Instance.tailCount]
  apply Finset.sum_le_sum
  intro i _
  have hf : (f ^ 2) = f := by
    ext x
    simp only [Pi.pow_apply, f, Set.indicator]
    split <;> simp
  have hv := variance_le_expectation_sq (hLp i).aestronglyMeasurable
  rw [hf] at hv
  exact hv.trans_eq (integral_indicator_one measurableSet_Ioi)

def estimatedTail (t : ℝ) (a : Reservoir n k) : ℝ :=
  empiricalBlockAverage (countAbove t) (reservoirCoordinates a)

theorem empirical_tail_mse [NeZero k] (P : Instance n) (t : ℝ) :
    (∫ a, (estimatedTail t a - P.tailCount t)^2 ∂P.reservoirLaw k) ≤ P.tailCount t / k := by
  have hmeas := measurable_empiricalBlockAverage (k := k)
    (countAbove_measurable (n := n) t)
  have hp := P.reservoirCoordinates_measurePreserving k
  have hmap := integral_map (μ := P.reservoirLaw k) hp.measurable.aemeasurable
    ((hmeas.sub (measurable_const (a := P.tailCount t))).pow_const 2).aestronglyMeasurable
  rw [hp.map_eq] at hmap
  have hm := integral_empiricalBlockAverage (k := k) P
    (countAbove_measurable t) ((countAbove_lp P t).integrable (by norm_num))
  rw [countAbove_mean] at hm
  have hv := variance_empiricalBlockAverage (k := k) P (countAbove_measurable t) (countAbove_lp P t)
  rw [variance_eq_integral hmeas.aemeasurable, hm] at hv
  exact hmap.symm.trans_le (hv.trans_le (div_le_div_of_nonneg_right
    (countAbove_variance P t) (Nat.cast_nonneg k)))

end FreeOrder.Statistics
