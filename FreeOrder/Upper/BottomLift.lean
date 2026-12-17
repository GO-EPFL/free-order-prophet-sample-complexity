import FreeOrder.Upper.BottomScale
import FreeOrder.Upper.CapLift

/-! The first offer above a reliable scale is a useful comparison policy.
It handles the zero-scale case and bounds the total expected excess at
every higher cap, including when the original rewards are unbounded. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model
open scoped Classical
namespace FreeOrder.Upper.Bottom

variable {n : ℕ} (P : Instance n) {B H : ℝ}

def firstAbove (B : ℝ) : Plan n Unit where
  rank _ := Equiv.refl _
  earlier i j := by by_cases h : i < j <;> simp [h]
  accept _ x i := B < x i
  observable _ i _ _ h := by rw [h i le_rfl]
  measurable i := measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)

lemma reliable_strict (h : reliableScale P B) :
    P.valuesLaw.real {x | B < Instance.maximum x} ≤ 3/1000 := by
  have ht := h.1
  rwa [maximumLaw,map_measureReal_apply Instance.measurable_maximum measurableSet_Ioi] at ht

lemma reliable_weak (h : reliableScale P B) :
    1/1000 ≤ P.valuesLaw.real {x | B ≤ Instance.maximum x} := by
  have ht := h.2
  rwa [maximumLaw,map_measureReal_apply Instance.measurable_maximum measurableSet_Ici] at ht

theorem firstAbove_reach (h : reliableScale P B) (i : Fin n) :
    997/1000 ≤ (firstAbove B).reachProbability P (Measure.dirac ()) i := by
  have he : 997/1000 ≤ P.valuesLaw.real {x | B < Instance.maximum x}ᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_lt measurable_const Instance.measurable_maximum)]
    linarith only [reliable_strict P h]
  have hp : (P.valuesLaw.prod (Measure.dirac ())).real
      ({x | B < Instance.maximum x}ᶜ ×ˢ (univ : Set Unit)) =
      P.valuesLaw.real {x | B < Instance.maximum x}ᶜ := by
    simp [measureReal_def, Measure.prod_prod]
  rw [← hp] at he
  refine he.trans (measureReal_mono ?_)
  intro z hz j _ ha
  exact hz.1 (lt_of_lt_of_le ha (Instance.le_maximum z.1 j))

theorem firstAbove_pay (hP : Integrable Instance.maximum P.valuesLaw)
    (h : reliableScale P B) (hBH : B ≤ H) :
    997/1000 * (∑ i, excess P i H) ≤ (firstAbove B).payoff P (Measure.dirac ()) := by
  let π := firstAbove (n:=n) B
  let ν := Measure.dirac ()
  let μ := P.valuesLaw.prod ν
  have hi (i : Fin n) : Integrable (π.excessReward H i) μ := by
    have hX : Integrable (fun z : Values n × Unit => z.1 i) μ :=
      (measurePreserving_fst (μ:=P.valuesLaw) (ν:=ν)).integrable_comp_of_integrable
        (P.integrable_coordinate_of_maximum hP i)
    exact (((hX.sub (integrable_const H)).sup (integrable_const 0))).indicator (π.reached_measurable i)
  have hp : (∑ i, π.reachProbability P ν i * excess P i H) =
      ∫ z, ∑ i, π.excessReward H i z ∂μ := by
    rw [integral_finsetSum _ fun i _ => hi i]
    exact Finset.sum_congr rfl fun i _ => (π.integral_reached P ν i (fun x => max (x-H) 0)
      ((measurable_id.sub measurable_const).max measurable_const)).symm
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (firstAbove_reach P h i) (excess_nonneg P i H)) ?_
  rw [show (∑ i, (firstAbove B).reachProbability P (Measure.dirac ()) i * excess P i H) =
      ∫ z, ∑ i, π.excessReward H i z ∂μ from hp]
  apply integral_mono_ae (integrable_finsetSum _ fun i _ => hi i) (π.reward_integrable P ν hP)
  filter_upwards [(measurePreserving_fst (μ:=P.valuesLaw) (ν:=ν)).quasiMeasurePreserving.ae
    P.ae_nonnegative] with z hz
  apply Finset.sum_le_sum
  intro i _
  have hn : 0 ≤ z.1 i := hz i
  by_cases hr : π.reaches z.2 z.1 i
  · rw [Plan.excessReward,indicator_of_mem (show z ∈ π.reached i from hr)]
    by_cases ha : B < z.1 i
    · rw [indicator_of_mem (show z ∈ π.selected i from ⟨hr,ha⟩)]
      have hpos : 0 ≤ B := by
        by_contra! hneg
        have he : {x : Values n | B < Instance.maximum x} = univ :=
          Set.eq_univ_of_forall fun x => hneg.trans_le (Instance.maximum_nonnegative x)
        have hf := reliable_strict P h
        rw [he,probReal_univ] at hf
        norm_num at hf
      exact max_le (sub_le_self _ (hpos.trans hBH)) hn
    · rw [indicator_of_notMem (show z ∉ π.selected i from fun h => ha h.2)]
      exact max_le (sub_nonpos.mpr ((not_lt.mp ha).trans hBH)) le_rfl
  · rw [Plan.excessReward,indicator_of_notMem (show z ∉ π.reached i from hr),
      indicator_of_notMem (show z ∉ π.selected i from fun h => hr h.1)]

theorem excess_upper (hP : Integrable Instance.maximum P.valuesLaw)
    (h : reliableScale P B) (hBH : B ≤ H) :
    997/1000 * (∑ i, excess P i H) ≤ P.expectedMaximum :=
  (firstAbove_pay P hP h hBH).trans ((firstAbove B).payoff_le P _ hP)

theorem firstPositive_pay (hP : Integrable Instance.maximum P.valuesLaw)
    (h : reliableScale P 0) :
    997/1000 * P.expectedMaximum ≤ (firstAbove 0).payoff P (Measure.dirac ()) := by
  have hc : capMean P 0 = 0 := by
    unfold capMean
    simp [min_eq_right (Instance.maximum_nonnegative _)]
  have hle := prophet_cap_bound P hP (H:=0) le_rfl
  rw [hc,zero_add] at hle
  exact (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 997/1000)).trans
    (firstAbove_pay P hP h le_rfl)

end FreeOrder.Upper.Bottom
end
