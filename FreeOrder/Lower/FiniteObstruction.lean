import FreeOrder.Lower.TwoExperiments
import FreeOrder.Lower.Likelihood

/-!
# A finite lower-bound test against the actual learner class

All hypotheses concern the two product measures, the likelihood ratio of
one observation, their benchmark values and the two optimal threshold
schedules. No assumption on a learner's behavior appears in the test.
-/

noncomputable section
open MeasureTheory Set FreeOrder.Model
open scoped Classical

namespace FreeOrder.Lower

/-- Subtract the full-information advantages only *after* bounding the
statistical loss, as the same benchmark applies to all horizons. -/
theorem two_law_test {n k : ℕ} (P₀ P₁ : Instance n)
    (hP₀ : P₀.HasPositiveFiniteMaximum) (hP₁ : P₁.HasPositiveFiniteMaximum)
    {μ₀ μ₁ : Measure ℝ} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hi₀ : ∀ i, P₀.law i = μ₀) (hi₁ : ∀ i, P₁.law i = μ₁)
    (J : Finset (Fin n)) {u ρ gap d r : ℝ}
    (hu : 0 < u) (hρ : 0 < ρ) (hgap : 0 ≤ gap) (hd : 0 < d)
    (hlow : ρ ≤ P₀.valuesLaw.real {x | ∀ i, x i ≤ u})
    (hinterior : ∀ j ∈ J, 2*u ≤ Plan.iidSchedule μ₀ n (j.val+1))
    (hsep : ∀ j ∈ J,
      gap ≤ Plan.iidSchedule μ₁ n (j.val+1) - Plan.iidSchedule μ₀ n (j.val+1))
    (hdens : ∀ j ∈ J, ∀ μ ∈ ({μ₀,μ₁} : Set (Measure ℝ)),
      ENNReal.ofReal d • volume.restrict (Ioc (Plan.iidSchedule μ₀ n (j.val+1))
        (Plan.iidSchedule μ₁ n (j.val+1))) ≤ μ)
    (L : Likelihood μ₀ μ₁ r)
    (hinfo : Real.exp ((n:ℝ)*(k+1)*r) ≤ 1 + (ρ/4)^2)
    (A : Learner n k) (C : ℝ) :
    min (u*(ρ/2)) (J.card * (d * (ρ/4 * (gap^2/4)))) -
      (((bellman μ₀)^[n] 0 - C*P₀.expectedMaximum) +
       ((bellman μ₁)^[n] 0 - C*P₁.expectedMaximum)) ≤
      (C * P₀.expectedMaximum - A.expectedReward P₀) +
      (C * P₁.expectedMaximum - A.expectedReward P₁) := by
  have ht := iid_transcript_distance P₀ P₁ hi₀ hi₁ A.seedLaw L
    (show 0 < ρ/4 by positivity) hinfo
  have h := iid_two_experiment_regret A.policy P₀ P₁
    ((P₀.reservoirLaw k).prod A.seedLaw) ((P₁.reservoirLaw k).prod A.seedLaw)
    hP₀.1 hP₁.1 hi₀ hi₁ J hu hρ.le hgap hd hlow hinterior hsep hdens ht
  unfold Learner.expectedReward
  linarith only [h]

/-- A positive-test criterion at fixed n and k. It uses no existential
policy hypotheses. -/
theorem infeasible_of_two_laws {n k : ℕ} (P₀ P₁ : Instance n)
    (hP₀ : P₀.HasPositiveFiniteMaximum) (hP₁ : P₁.HasPositiveFiniteMaximum)
    {μ₀ μ₁ : Measure ℝ} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hi₀ : ∀ i, P₀.law i = μ₀) (hi₁ : ∀ i, P₁.law i = μ₁)
    (J : Finset (Fin n)) {u ρ gap d r ε : ℝ}
    (hu : 0 < u) (hρ : 0 < ρ) (hgap : 0 ≤ gap) (hd : 0 < d)
    (hlow : ρ ≤ P₀.valuesLaw.real {x | ∀ i, x i ≤ u})
    (hinterior : ∀ j ∈ J, 2*u ≤ Plan.iidSchedule μ₀ n (j.val+1))
    (hsep : ∀ j ∈ J,
      gap ≤ Plan.iidSchedule μ₁ n (j.val+1) - Plan.iidSchedule μ₀ n (j.val+1))
    (hdens : ∀ j ∈ J, ∀ μ ∈ ({μ₀,μ₁} : Set (Measure ℝ)),
      ENNReal.ofReal d • volume.restrict (Ioc (Plan.iidSchedule μ₀ n (j.val+1))
        (Plan.iidSchedule μ₁ n (j.val+1))) ≤ μ)
    (L : Likelihood μ₀ μ₁ r)
    (hinfo : Real.exp ((n:ℝ)*(k+1)*r) ≤ 1 + (ρ/4)^2)
    (hcomparison :
      ((bellman μ₀)^[n] 0 - optimalCompetitiveRatio*P₀.expectedMaximum) +
      ((bellman μ₁)^[n] 0 - optimalCompetitiveRatio*P₁.expectedMaximum) +
      ε*(P₀.expectedMaximum+P₁.expectedMaximum) <
      min (u*(ρ/2)) (J.card * (d * (ρ/4 * (gap^2/4))))) :
    ¬ FeasibleAt ε n k := by
  rintro ⟨A,hA⟩
  have h := two_law_test P₀ P₁ hP₀ hP₁ hi₀ hi₁ J hu hρ hgap hd hlow
    hinterior hsep hdens L hinfo A optimalCompetitiveRatio
  linarith only [h, hcomparison, hA P₀ hP₀, hA P₁ hP₁]

end FreeOrder.Lower
