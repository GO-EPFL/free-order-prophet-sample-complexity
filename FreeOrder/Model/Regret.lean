import FreeOrder.Model.Bellman
import FreeOrder.Model.Reach

/-! Expected stopping regret as a sum of local decision losses, with a
permutation chosen after training. The Bellman equation for one draw
is sufficient. No independence of the learned permutation and training
is imposed. -/
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Model.Plan
noncomputable section
variable {n : ℕ} {S : Type} [MeasurableSpace S] (π : Plan n S) (P : Instance n)
  (ν : Measure S) [IsProbabilityMeasure ν]

theorem weighted_reach (i : Fin n) (E : Set (Values n × S)) (hE : MeasurableSet E)
    (hblind : ∀ x s y, (Function.update x i y, s) ∈ E ↔ (x, s) ∈ E)
    (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ z : Values n × S, E.indicator (fun a => g (a.1 i)) z ∂P.valuesLaw.prod ν) =
      (P.valuesLaw.prod ν).real E * ∫ x, g x ∂P.law i := by
  have hmp := resample_preserves P ν i
  have hmeas : Measurable (E.indicator (fun a : Values n × S => g (a.1 i))) :=
    (hg.comp ((measurable_pi_apply i).comp measurable_fst)).indicator hE
  have hmap := integral_map (μ := (P.valuesLaw.prod ν).prod (P.law i))
    hmp.measurable.aemeasurable hmeas.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  have hpoint : ∀ z : (Values n × S) × ℝ,
      E.indicator (fun a => g (a.1 i)) (resample i z) =
        E.indicator (1 : Values n × S → ℝ) z.1 * g z.2 := by
    intro z
    simp [Set.indicator, resample, hblind, ite_mul]
  simp_rw [hpoint]
  rw [integral_prod_mul, integral_indicator_one hE]

def residualAt (v : ℕ → ℝ) (i j : Fin n) (z : Values n × S) : ℝ :=
  (π.atRank i j).indicator (fun a => max (a.1 i) (v (j.val+1)) - v j.val) z

lemma integral_residualAt (v : ℕ → ℝ) (i j : Fin n)
    (hint : Integrable id (P.law i))
    (hv : (∫ x, max x (v (j.val+1)) ∂P.law i) = v j.val) :
    (∫ z, π.residualAt v i j z ∂P.valuesLaw.prod ν) = 0 := by
  have hi : ∀ x s y, (Function.update x i y, s) ∈ π.atRank i j ↔ (x, s) ∈ π.atRank i j := by
    intro x s y
    simp [atRank, reached, π.reaches_update]
  unfold residualAt
  rw [weighted_reach P ν i _ (π.measurable_atRank i j) hi
    (fun x => max x (v (j.val+1)) - v j.val)
    ((measurable_id.max measurable_const).sub measurable_const)]
  have hmax : Integrable (fun x => max x (v (j.val+1))) (P.law i) :=
    hint.sup (integrable_const _)
  rw [integral_sub hmax (integrable_const _), hv, integral_const, probReal_univ,
      one_smul, sub_self, mul_zero]

lemma surprise_sum (v : ℕ → ℝ) (i : Fin n) :
    (fun z => π.surprise v z i) = fun z => ∑ j, π.residualAt v i j z := by
  funext z
  rw [Finset.sum_eq_single (π.rank z.2 i)]
  · simp [residualAt, atRank, reached, Set.indicator, surprise]
  · intro j _ hj
    exact Set.indicator_of_notMem (show z ∉ π.atRank i j from fun h => hj h.2.symm) _
  · simp

lemma surprise_law (hP : Integrable Instance.maximum P.valuesLaw) (v : ℕ → ℝ) (i : Fin n)
    (hv : ∀ j : Fin n, (∫ x, max x (v (j.val+1)) ∂P.law i) = v j.val) :
    Integrable (fun z => π.surprise v z i) (P.valuesLaw.prod ν) ∧
    (∫ z, π.surprise v z i ∂P.valuesLaw.prod ν) = 0 := by
  have hi : Integrable (fun z : Values n × S => z.1 i) (P.valuesLaw.prod ν) :=
    (measurePreserving_fst (μ := P.valuesLaw) (ν := ν)).integrable_comp_of_integrable
      (P.integrable_coordinate_of_maximum hP i)
  have hi' (j : Fin n) : Integrable (π.residualAt v i j) (P.valuesLaw.prod ν) :=
    ((hi.sup (integrable_const _)).sub (integrable_const _)).indicator (π.measurable_atRank i j)
  rw [π.surprise_sum v i]
  refine ⟨integrable_finsetSum _ (fun j _ => hi' j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi' j)]
  exact Finset.sum_eq_zero fun j _ =>
    π.integral_residualAt P ν v i j (P.integrable_maximum_iff.mp hP i) (hv j)

/-- The regret of any policy equals the expected sum of its Bellman losses.
The hypotheses concern only the one-draw value recursion and integrability. -/
theorem expected_regret (hP : Integrable Instance.maximum P.valuesLaw)
    (v : ℕ → ℝ) (hend : v n = 0)
    (hv : ∀ i (j : Fin n), (∫ x, max x (v (j.val+1)) ∂P.law i) = v j.val) :
    v 0 - π.payoff P ν =
      ∫ z, ∑ i, π.actionRegret v z i ∂P.valuesLaw.prod ν := by
  have hs := fun i => π.surprise_law P ν hP v i (hv i)
  have hint : Integrable (fun z => ∑ i, π.surprise v z i) (P.valuesLaw.prod ν) :=
    integrable_finsetSum _ (fun i _ => (hs i).1)
  have ht : (fun z => ∑ i, π.actionRegret v z i) =
      fun z => (v 0 + ∑ i, π.surprise v z i) - π.reward z := by
    funext z
    linarith only [π.telescoping v hend z]
  have htot : Integrable (fun z => v 0 + ∑ i, π.surprise v z i) (P.valuesLaw.prod ν) :=
    (integrable_const (v 0)).add hint
  rw [ht, integral_sub htot (π.reward_integrable P ν hP),
    integral_add (integrable_const (v 0)) hint,
    integral_finsetSum _ (fun i _ => (hs i).1), Finset.sum_eq_zero (fun i _ => (hs i).2)]
  simp [payoff]

end
end FreeOrder.Model.Plan
