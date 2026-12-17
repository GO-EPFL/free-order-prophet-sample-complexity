import FreeOrder.Model.Policy
import FreeOrder.Model.Replacement

/-!
# Reach and the last step in the unbounded reduction

Resampling one coordinate preserves the product law. The event of reaching
that coordinate stays the same pointwise, even for policies that use the
full observed history. The formula below applies with the training
reservoir included in the seed.
-/
open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

namespace FreeOrder.Model
namespace Plan

variable {n : ℕ} {S : Type} [MeasurableSpace S] (π : Plan n S) (P : Instance n)
  (ν : Measure S) [IsProbabilityMeasure ν]

private theorem swapLast {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (ν₁ : Measure B) (ρ : Measure C)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun z : (A × B) × C => ((z.1.1, z.2), z.1.2))
      ((μ.prod ν₁).prod ρ) ((μ.prod ρ).prod ν₁) := by
  have h₁ := measurePreserving_prodAssoc μ ν₁ ρ
  have h₂ := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν₁) (ν := ρ))
  have h₃ := (measurePreserving_prodAssoc μ ρ ν₁).symm MeasurableEquiv.prodAssoc
  exact h₃.comp (h₂.comp h₁)

def resample (i : Fin n) (z : (Values n × S) × ℝ) : Values n × S :=
  (Function.update z.1.1 i z.2, z.1.2)

lemma resample_preserves (i : Fin n) :
    MeasurePreserving (resample (S := S) i)
      ((P.valuesLaw.prod ν).prod (P.law i)) (P.valuesLaw.prod ν) := by
  have hw := measurePreserving_replaceCoordinate_law P.law (P.law i) i
  rw [Function.update_eq_self] at hw
  exact (hw.prod (MeasurePreserving.id ν)).comp (swapLast P.valuesLaw ν (P.law i))

/-- Exact factorization under arbitrary product laws, for any measurable payoff of
the reached variable. In particular it covers the part of an offer above a cap. -/
theorem integral_reached (i : Fin n) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ z : Values n × S, (π.reached i).indicator (fun a => g (a.1 i)) z
        ∂P.valuesLaw.prod ν) =
      π.reachProbability P ν i * ∫ x, g x ∂P.law i := by
  have hmp := resample_preserves P ν i
  have hmeas : Measurable ((π.reached i).indicator (fun a : Values n × S => g (a.1 i))) :=
    (hg.comp ((measurable_pi_apply i).comp measurable_fst)).indicator (π.reached_measurable i)
  have hmap := integral_map (μ := (P.valuesLaw.prod ν).prod (P.law i)) hmp.measurable.aemeasurable hmeas.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  have hpoint : ∀ z : (Values n × S) × ℝ,
      (π.reached i).indicator (fun a => g (a.1 i)) (resample i z) =
        (π.reached i).indicator (1 : Values n × S → ℝ) z.1 * g z.2 := by
    intro z
    simp [Set.indicator, reached, resample, π.reaches_update, ite_mul]
  simp_rw [hpoint]
  rw [integral_prod_mul, integral_indicator_one (π.reached_measurable i)]
  rfl

/-- A reached cap must be taken. The plan may make any legal decision below it. -/
def TakesCap (H : ℝ) : Prop :=
  ∀ s x i, H ≤ x i → π.accept s x i

def cappedReward (H : ℝ) (z : Values n × S) :=
  ∑ i, (π.selected i).indicator (fun a => min (a.1 i) H) z

def excessReward (H : ℝ) (i : Fin n) (z : Values n × S) :=
  (π.reached i).indicator (fun a => max (a.1 i - H) 0) z

theorem cap_pathwise (H : ℝ) (h : π.TakesCap H) (z : Values n × S) :
    π.reward z = π.cappedReward H z + ∑ i, π.excessReward H i z := by
  unfold reward cappedReward excessReward
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hc : H ≤ z.1 i
  · have ha := h z.2 z.1 i hc
    by_cases hr : π.reaches z.2 z.1 i
    · simp [Set.indicator, selected, wins, reached, hr, ha, min_eq_right hc,
        max_eq_left (sub_nonneg.mpr hc)]
    · simp [Set.indicator, selected, wins, reached, hr]
  · have h' := le_of_not_ge hc
    simp [Set.indicator, min_eq_left h', max_eq_right (sub_nonpos.mpr h')]

theorem expected_cap_identity (hP : Integrable Instance.maximum P.valuesLaw)
    (H : ℝ) (h : π.TakesCap H) :
    π.payoff P ν = (∫ z, π.cappedReward H z ∂P.valuesLaw.prod ν) +
      ∑ i, π.reachProbability P ν i * ∫ x, max (x-H) 0 ∂P.law i := by
  have hi (i : Fin n) : Integrable (fun z : Values n × S => z.1 i) (P.valuesLaw.prod ν) :=
    (measurePreserving_fst (μ := P.valuesLaw) (ν := ν)).integrable_comp_of_integrable
      (P.integrable_coordinate_of_maximum hP i)
  have h1 : Integrable (π.cappedReward H) (P.valuesLaw.prod ν) := by
    apply integrable_finsetSum
    intro i _
    exact ((hi i).inf (integrable_const H)).indicator (π.selected_measurable i)
  have h2 (i : Fin n) : Integrable (π.excessReward H i) (P.valuesLaw.prod ν) :=
    (((hi i).sub (integrable_const H)).sup (integrable_const 0)).indicator (π.reached_measurable i)
  unfold payoff
  simp_rw [π.cap_pathwise H h]
  rw [integral_add h1 (integrable_finsetSum _ fun i _ => h2 i),
    integral_finsetSum _ (fun i _ => h2 i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact π.integral_reached P ν i (fun x => max (x-H) 0)
    ((measurable_id.sub measurable_const).max measurable_const)

end Plan
end FreeOrder.Model
