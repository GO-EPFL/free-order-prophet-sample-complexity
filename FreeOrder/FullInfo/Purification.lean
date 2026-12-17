import FreeOrder.FullInfo.PolicyTransport
import Mathlib.MeasureTheory.Integral.Average

/-! # A best deterministic realization for a fixed instance -/

open Set MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace FreeOrder.FullInfo
open FreeOrder.Model

variable {n k : ℕ} {S : Type} [MeasurableSpace S]

/-- Fix every random decision, including all the training data. -/
def freeze (π : Plan n S) (s : S) : Plan n Unit where
  rank _ := π.rank s
  earlier i j := by
    by_cases h : π.rank s i < π.rank s j <;> simp [h]
  accept _ := π.accept s
  observable _ := π.observable s
  measurable i := (π.measurable i).preimage (measurable_fst.prodMk measurable_const)

theorem freeze_reward (π : Plan n S) (s : S) (x : Values n) :
    (freeze π s).reward (x, ()) = π.reward (x, s) := by
  unfold Plan.reward
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : π.wins s x i
  · exact (Set.indicator_of_mem
      (show (x,()) ∈ (freeze π s).selected i from h) _).trans
        (Set.indicator_of_mem (show (x,s) ∈ π.selected i from h) (fun a => a.1 i)).symm
  · exact (Set.indicator_of_notMem
      (show (x,()) ∉ (freeze π s).selected i from h) _).trans
        (Set.indicator_of_notMem (show (x,s) ∉ π.selected i from h) (fun a => a.1 i)).symm

theorem freeze_payoff (π : Plan n S) (s : S) (P : Instance n) :
    (freeze π s).payoff P (Measure.dirac ()) = ∫ x, π.reward (x, s) ∂P.valuesLaw := by
  rw [Plan.payoff, Measure.prod_dirac, integral_map measurable_prodMk_right.aemeasurable
      (Plan.measurable_reward _).aestronglyMeasurable]
  simp_rw [freeze_reward]

/-- No randomized plan can improve on every deterministic seed simultaneously. -/
theorem exists_dominating_plan (π : Plan n S) (ν : Measure S) [IsProbabilityMeasure ν]
    (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw) :
    ∃ σ : Plan n Unit, π.payoff P ν ≤ σ.payoff P (Measure.dirac ()) := by
  have h := π.reward_integrable P ν hP
  obtain ⟨s,hs⟩ := exists_integral_le h.integral_prod_right
  refine ⟨freeze π s, ?_⟩
  rw [freeze_payoff, Plan.payoff, integral_prod_symm _ h]
  exact hs

theorem learner_purification (L : Learner n k) (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) :
    ∃ σ : Plan n Unit, L.expectedReward P ≤ σ.payoff P (Measure.dirac ()) :=
  exists_dominating_plan L.policy ((P.reservoirLaw k).prod L.seedLaw) P hP

end FreeOrder.FullInfo
end
