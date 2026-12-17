import FreeOrder.Model.Regret
import FreeOrder.Lower.Euler

open MeasureTheory Set
open scoped Classical
noncomputable section
namespace FreeOrder.Model.Plan
variable {n : ℕ} {S : Type} [MeasurableSpace S] (π : Plan n S) (P : Instance n)
  (ν : Measure S) [IsProbabilityMeasure ν]

def lossAtRank (v : ℕ → ℝ) (j : Fin n) (z : Values n × S) : ℝ :=
  ∑ i, (π.atRank i j).indicator (fun a => π.actionRegret v a i) z

lemma lossAtRank_nonneg (v : ℕ → ℝ) (j : Fin n) (z : Values n × S) :
    0 ≤ π.lossAtRank v j z := by
  apply Finset.sum_nonneg
  intro i _
  by_cases h : z ∈ π.atRank i j
  · rw [indicator_of_mem h]
    exact π.actionRegret_nonneg _ _ _
  · rw [indicator_of_notMem h]

theorem sum_lossAtRank (v : ℕ → ℝ) (z : Values n × S) :
    ∑ j, π.lossAtRank v j z = ∑ i, π.actionRegret v z i := by
  unfold lossAtRank
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (π.rank z.2 i)]
  · by_cases h : π.reaches z.2 z.1 i <;>
      simp [Set.indicator, atRank, reached, actionRegret, h]
  · intro j _ hj
    exact indicator_of_notMem (show z ∉ π.atRank i j from fun h => hj h.2.symm) _
  · simp

theorem rankComponent (v : ℕ → ℝ) (i j : Fin n) :
    (π.atRank i j).indicator (fun a => π.actionRegret v a i) =
      (π.atRank i j).indicator (fun a =>
        max (a.1 i) (v (j.val+1)) -
          if π.accept a.2 a.1 i then a.1 i else v (j.val+1)) := by
  funext z
  by_cases h : z ∈ π.atRank i j
  · rw [indicator_of_mem h, indicator_of_mem h]
    simp [actionRegret, show π.reaches z.2 z.1 i from h.1, show π.rank z.2 i = j from h.2]
  · rw [indicator_of_notMem h, indicator_of_notMem h]

theorem rankComponent_integrable (hP : Integrable Instance.maximum P.valuesLaw)
    (v : ℕ → ℝ) (i j : Fin n) :
    Integrable ((π.atRank i j).indicator (fun z => π.actionRegret v z i))
      (P.valuesLaw.prod ν) := by
  rw [π.rankComponent]
  have hi : Integrable (fun z : Values n × S => z.1 i) (P.valuesLaw.prod ν) :=
    (measurePreserving_fst (μ := P.valuesLaw) (ν := ν)).integrable_comp_of_integrable
      (P.integrable_coordinate_of_maximum hP i)
  have hc : Integrable (fun _ : Values n × S => v (j.val+1)) (P.valuesLaw.prod ν) :=
    integrable_const _
  have ht : Integrable (fun z : Values n × S =>
      if π.accept z.2 z.1 i then z.1 i else v (j.val+1)) (P.valuesLaw.prod ν) :=
    Integrable.piecewise (π.measurable i) hi.integrableOn hc.integrableOn
  exact ((hi.sup hc).sub ht).indicator (π.measurable_atRank i j)

theorem lossAtRank_integrable (hP : Integrable Instance.maximum P.valuesLaw)
    (v : ℕ → ℝ) (j : Fin n) :
    Integrable (π.lossAtRank v j) (P.valuesLaw.prod ν) :=
  integrable_finsetSum _ fun i _ => π.rankComponent_integrable P ν hP v i j

theorem expected_regret_by_rank (hP : Integrable Instance.maximum P.valuesLaw)
    (v : ℕ → ℝ) (hend : v n = 0)
    (hv : ∀ i (j : Fin n), (∫ x, max x (v (j.val+1)) ∂P.law i) = v j.val) :
    v 0 - π.payoff P ν = ∑ j, ∫ z, π.lossAtRank v j z ∂P.valuesLaw.prod ν := by
  rw [π.expected_regret P ν hP v hend hv]
  simp_rw [← π.sum_lossAtRank]
  exact integral_finsetSum _ fun j _ => π.lossAtRank_integrable P ν hP v j

def iidSchedule (μ : Measure ℝ) (n j : ℕ) : ℝ := (Lower.bellman μ)^[n-j] 0

theorem iid_expected_regret (hP : Integrable Instance.maximum P.valuesLaw)
    (μ : Measure ℝ) (hiid : ∀ i, P.law i = μ) :
    (Lower.bellman μ)^[n] 0 - π.payoff P ν =
      ∑ j, ∫ z, π.lossAtRank (iidSchedule μ n) j z ∂P.valuesLaw.prod ν := by
  have hend : iidSchedule μ n n = 0 := by simp [iidSchedule]
  have hv (i j : Fin n) :
      (∫ x, max x (iidSchedule μ n (j.val+1)) ∂P.law i) = iidSchedule μ n j.val := by
    rw [hiid]
    have h : n-j.val = (n-(j.val+1))+1 := by omega
    unfold iidSchedule
    rw [h, Function.iterate_succ_apply']
    rfl
  exact π.expected_regret_by_rank P ν hP _ hend hv

/-- In an i.i.d. product no training-dependent precommitted order beats
the ordinary Bellman recursion, even if the stopping rule uses the seed. -/
theorem iid_payoff_le (hP : Integrable Instance.maximum P.valuesLaw)
    (μ : Measure ℝ) (hiid : ∀ i, P.law i = μ) :
    π.payoff P ν ≤ (Lower.bellman μ)^[n] 0 := by
  apply sub_nonneg.mp
  rw [π.iid_expected_regret P ν hP μ hiid]
  exact Finset.sum_nonneg fun j _ => integral_nonneg (π.lossAtRank_nonneg _ j)

end FreeOrder.Model.Plan
