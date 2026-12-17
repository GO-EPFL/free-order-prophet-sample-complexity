import FreeOrder.Upper.ClockPlan

/-!
# Conditional expected payment under a precommitted clock plan

After fixing the training array and private random choices, each label
has its own acceptance set. Independence of the live draws then converts
the plan's reward into a sum of accepted first moments multiplied by
the probabilities of passing earlier labels.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Clock
open FreeOrder.Model

variable {n k : ℕ} {S : Type} [MeasurableSpace S]

namespace Schedule
variable (D : Schedule n S) (P : Instance n)

def accepted (s : S) (i : Fin n) : Set ℝ := Prod.mk s ⁻¹' D.take i

def acceptedMean (s : S) (i : Fin n) : ℝ :=
  ∫ y, (D.accepted s i).indicator id y ∂P.law i

theorem measurable_accepted (s : S) (i : Fin n) : MeasurableSet (D.accepted s i) :=
  (D.measurable_take i).preimage measurable_prodMk_left

theorem rejectBefore_self (s : S) (i : Fin n) : D.rejectBefore s i i = univ := by
  ext y
  simp [rejectBefore,before]

/-- Rejection probabilities only for the other labels are needed. -/
theorem reaches_product_erase (s : S) (i : Fin n) :
    P.valuesLaw.real {x | D.plan.reaches s x i} =
      ∏ j ∈ Finset.univ.erase i, (P.law j).real (D.rejectBefore s i j) := by
  rw [D.reaches_product P, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    D.rejectBefore_self,probReal_univ,mul_one]

/-- Conditioning on an inspection time, omitting the tested variable can
only increase the probability of surviving every earlier or tied clock. -/
theorem reaches_ge_through_time (s : S) (i : Fin n) :
    P.valuesLaw.real {x | ∀ j, D.time s j ≤ D.time s i → (s,x j) ∉ D.take j} ≤
      ∏ j ∈ Finset.univ.erase i, (P.law j).real (D.rejectBefore s i j) := by
  rw [← D.reaches_product_erase P]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  apply (D.reaches_iff s x i).mpr
  intro j hj
  exact hx j (hj.elim (fun h ↦ h.le) (fun h ↦ h.1.le))

/-- Removing the live value at the tested label cannot change whether
the plan reaches it. Resampling that value splits the reward contribution. -/
theorem selected_integral (s : S) (i : Fin n) :
    (∫ x, (D.plan.selected i).indicator (fun z ↦ z.1 i) (x,s) ∂P.valuesLaw) =
      (∏ j ∈ Finset.univ.erase i, (P.law j).real (D.rejectBefore s i j)) *
        D.acceptedMean P s i := by
  have hmp := measurePreserving_replaceCoordinate_law P.law (P.law i) i
  rw [Function.update_eq_self] at hmp
  let f := fun x : Values n ↦ (D.plan.selected i).indicator (fun z ↦ z.1 i) (x,s)
  have hmf : Measurable f :=
    (((measurable_pi_apply i).comp measurable_fst).indicator
      (D.plan.selected_measurable i)).comp measurable_prodMk_right
  have him := integral_map (μ := P.valuesLaw.prod (P.law i))
    hmp.measurable.aemeasurable hmf.aestronglyMeasurable
  change MeasurePreserving (fun z : Values n × ℝ ↦ Function.update z.1 i z.2)
    (P.valuesLaw.prod (P.law i)) P.valuesLaw at hmp
  rw [hmp.map_eq] at him
  let E := {x : Values n | D.plan.reaches s x i}
  have hE : MeasurableSet E := (D.plan.reached_measurable i).preimage measurable_prodMk_right
  have he (z : Values n × ℝ) :
      f (Function.update z.1 i z.2) =
        E.indicator (1 : Values n → ℝ) z.1 * (D.accepted s i).indicator id z.2 := by
    change (D.plan.selected i).indicator _ (Function.update z.1 i z.2,s) = _
    have hacc : D.plan.accept s (Function.update z.1 i z.2) i ↔ z.2 ∈ D.accepted s i := by
      change (s, Function.update z.1 i z.2 i) ∈ D.take i ↔ _
      rw [Function.update_self]
      rfl
    simp only [Set.indicator_apply,Plan.selected,Plan.wins,E,mem_setOf_eq,
      D.plan.reaches_update,hacc,Pi.one_apply,id_eq,Function.update_self]
    split_ifs <;> simp_all only [one_mul,zero_mul,mul_zero,not_true_eq_false,
      and_false,false_and,and_self,not_false_eq_true]
  change (∫ x, f x ∂P.valuesLaw) = _
  rw [him]
  simp_rw [he]
  rw [integral_prod_mul, integral_indicator_one hE, ← D.reaches_product_erase P s i]
  rfl

theorem conditional_reward (hP : Integrable Instance.maximum P.valuesLaw) (s : S) :
    (∫ x, D.plan.reward (x,s) ∂P.valuesLaw) =
      ∑ i, (∏ j ∈ Finset.univ.erase i, (P.law j).real (D.rejectBefore s i j)) *
        D.acceptedMean P s i := by
  have hi (i : Fin n) : Integrable
      (fun x ↦ (D.plan.selected i).indicator (fun z ↦ z.1 i) (x,s)) P.valuesLaw := by
    have hm : MeasurableSet {x | D.plan.wins s x i} :=
      (D.plan.selected_measurable i).preimage measurable_prodMk_right
    have he : (fun x ↦ (D.plan.selected i).indicator (fun z ↦ z.1 i) (x,s)) =
        {x | D.plan.wins s x i}.indicator (fun x ↦ x i) := by
      funext x
      simp only [Set.indicator_apply,Plan.selected,mem_setOf_eq]
    rw [he]
    exact (P.integrable_coordinate_of_maximum hP i).indicator hm
  unfold Plan.reward
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  exact Finset.sum_congr rfl (fun i _ ↦ D.selected_integral P s i)

theorem payoff_eq (hP : Integrable Instance.maximum P.valuesLaw)
    (ν : Measure S) [IsProbabilityMeasure ν] :
    D.plan.payoff P ν =
      ∫ s, ∑ i, (∏ j ∈ Finset.univ.erase i, (P.law j).real (D.rejectBefore s i j)) *
        D.acceptedMean P s i ∂ν := by
  rw [Plan.payoff, integral_prod_symm _ (D.plan.reward_integrable P ν hP)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ D.conditional_reward P hP s)

end Schedule

theorem trained_expectedReward (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (ν : Measure S) [IsProbabilityMeasure ν] (D : Schedule n (Reservoir n k × S)) :
    (trained ν D).expectedReward P =
      ∫ s, ∑ i, (∏ j ∈ Finset.univ.erase i, (P.law j).real (D.rejectBefore s i j)) *
        D.acceptedMean P s i ∂((P.reservoirLaw k).prod ν) :=
  D.payoff_eq P hP ((P.reservoirLaw k).prod ν)

end FreeOrder.Upper.Clock
