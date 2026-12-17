import FreeOrder.Model.Reach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 8: recovering unseen large offers from the probability of inspecting
their labels. The live product may have unbounded support and atoms. -/
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace FreeOrder.Upper
open Model

variable {n : ℕ} (P : Instance n)

def excess (i : Fin n) (H : ℝ) : ℝ := ∫ x, max (x-H) 0 ∂P.law i

def capMean (H : ℝ) : ℝ := ∫ z, min (Instance.maximum z) H ∂P.valuesLaw

theorem excess_nonneg (i : Fin n) (H : ℝ) : 0 ≤ excess P i H :=
  integral_nonneg fun _ => le_max_right _ _

theorem excess_integral (i : Fin n) (H : ℝ) :
    ∫ z, max (z i - H) 0 ∂P.valuesLaw = excess P i H := by
  have mp : MeasurePreserving (fun z : Values n => z i) P.valuesLaw (P.law i) :=
    measurePreserving_eval P.law i
  have h : Measurable (fun x : ℝ => max (x-H) 0) :=
    (measurable_id.sub measurable_const).max measurable_const
  have he := integral_map (μ := P.valuesLaw) mp.measurable.aemeasurable h.aestronglyMeasurable
  rw [mp.map_eq] at he
  exact he.symm

theorem maximum_cap_bound {H : ℝ} (hH : 0 ≤ H) (x : Values n) :
    Instance.maximum x ≤ min (Instance.maximum x) H + ∑ i, max (x i - H) 0 := by
  have hnon (i : Fin n) (h : i ∈ Finset.univ) : 0 ≤ max (x i - H) 0 := le_max_right _ _
  have hs := Finset.sum_nonneg (s := Finset.univ) hnon
  rcases le_total (Instance.maximum x) H with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right hs
  rw [min_eq_right h]
  apply Instance.maximum_le x (add_nonneg hH hs)
  intro i
  have hi := (le_max_left (x i-H) 0).trans (Finset.single_le_sum hnon (Finset.mem_univ i))
  linarith only [hi]

theorem prophet_cap_bound (hM : Integrable Instance.maximum P.valuesLaw)
    {H : ℝ} (hH : 0 ≤ H) : P.expectedMaximum ≤ capMean P H + ∑ i, excess P i H := by
  have hc : Integrable (fun z => min (Instance.maximum z) H) P.valuesLaw :=
    hM.inf (integrable_const _)
  have hi (i : Fin n) : Integrable (fun z => max (z i-H) 0) P.valuesLaw :=
    ((P.integrable_coordinate_of_maximum hM i).sub (integrable_const H)).sup (integrable_const 0)
  have hs : Integrable (fun z => ∑ i, max (z i-H) 0) P.valuesLaw :=
    integrable_finsetSum _ (fun i _ => hi i)
  have htot : Integrable (fun z => min (Instance.maximum z) H +
      ∑ i, max (z i-H) 0) P.valuesLaw := hc.add hs
  have h := integral_mono hM htot (maximum_cap_bound hH)
  rw [integral_add hc hs, integral_finsetSum _ (fun i _ => hi i)] at h
  simp_rw [excess_integral P] at h
  exact h

/-- The reach guarantee and the guarantee for the capped reward are simultaneous.
This lift neither estimates nor assumes any bound on the unseen excess means. -/
theorem reward_of_cap_and_reach {S : Type} [MeasurableSpace S] (π : Plan n S)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hM : Integrable Instance.maximum P.valuesLaw) {H r δ : ℝ} (hH : 0 ≤ H) (hr : 0 ≤ r)
    (htake : π.TakesCap H)
    (hcap : r * capMean P H - δ ≤ ∫ z, π.cappedReward H z ∂P.valuesLaw.prod ν)
    (hreach : ∀ i, r ≤ π.reachProbability P ν i) :
    r * P.expectedMaximum - δ ≤ π.payoff P ν := by
  rw [π.expected_cap_identity P ν hM H htake]
  have h := mul_le_mul_of_nonneg_left (prophet_cap_bound P hM hH) hr
  rw [mul_add, Finset.mul_sum] at h
  calc
    _ ≤ r * capMean P H - δ + ∑ i, r * excess P i H := by linarith only [h]
    _ ≤ _ := add_le_add hcap (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hreach i) (excess_nonneg P i H))

end FreeOrder.Upper
