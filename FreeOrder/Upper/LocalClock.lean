import FreeOrder.Upper.ClockPayoff
import Mathlib.MeasureTheory.Integral.Pi

/-! Local clock seeds are independent across labels. At a fixed local
seed the search reaches that label exactly when every preceding label
rejects. The tie convention is retained inside the one-label factors. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model
open scoped Classical
namespace FreeOrder.Upper.Clock

variable {I S : Type} [Fintype I] [DecidableEq I] [MeasurableSpace S]

/-- The resampling argument only needs integrability of the original
observable. In particular it does not require bounded online values. -/
theorem local_average (μ : I → Measure S) [∀ j, IsProbabilityMeasure (μ j)]
    (i : I) (H : S → ℝ) (F : I → S → S → ℝ)
    (f : (I → S) → ℝ) (hf : Integrable f (Measure.pi μ))
    (he : ∀ x, f x = (∏ j ∈ Finset.univ.erase i, F j (x i) (x j)) * H (x i)) :
    (∫ x, f x ∂Measure.pi μ) =
      ∫ s, (∏ j ∈ Finset.univ.erase i, ∫ y, F j s y ∂μ j) * H s ∂μ i := by
  have hmp := measurePreserving_replaceCoordinate_law μ (μ i) i
  rw [Function.update_eq_self] at hmp
  have hi := hmp.integrable_comp_of_integrable hf
  have hm := integral_map hmp.measurable.aemeasurable
    (show AEStronglyMeasurable f _ from hmp.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hmp.map_eq] at hm
  simp only [Function.comp_def] at hi
  rw [hm,integral_prod_symm _ hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  let g := fun j y => if j = i then (1:ℝ) else F j s y
  have hex (x : I → S) :
      f (Function.update x i s) = (∏ j, g j (x j)) * H s := by
    rw [he,Function.update_self,← Finset.mul_prod_erase _ (fun j => g j (x j)) (Finset.mem_univ i)]
    simp only [g,if_true,one_mul]
    refine congrArg (· * H s) (Finset.prod_congr rfl ?_)
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hji,if_neg hji]
  change (∫ x, f (Function.update x i s) ∂Measure.pi μ) = _
  simp_rw [hex]
  rw [integral_mul_const,integral_fintype_prod_eq_prod g,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hone : (∫ y, g i y ∂μ i) = 1 := by simp [g]
  rw [hone,one_mul]
  refine congrArg (· * H s) (Finset.prod_congr rfl ?_)
  intro j hj
  simp only [g,if_neg (Finset.mem_erase.mp hj).1]

variable {n : ℕ}

structure Local (n : ℕ) (S : Type) [MeasurableSpace S] where
  time : Fin n → S → ℝ
  meas : ∀ i, Measurable (time i)
  take : Fin n → Set (S × ℝ)
  mtake : ∀ i, MeasurableSet (take i)

namespace Local
variable (D : Local n S) (P : Instance n) (μ : Fin n → Measure S) [∀ j, IsProbabilityMeasure (μ j)]

def schedule : Schedule n (Fin n → S) where
  time x i := D.time i (x i)
  measurable_time i := (D.meas i).comp (measurable_pi_apply i)
  take i := (fun z => (z.1 i,z.2)) ⁻¹' D.take i
  measurable_take i := (D.mtake i).preimage
    (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

def reject (i j : Fin n) (s y : S) : ℝ :=
  (P.law j).real {v | (D.time j y < D.time i s ∨ D.time j y = D.time i s ∧ j < i) →
    (y,v) ∉ D.take j}

def earn (i : Fin n) (s : S) : ℝ := ∫ v, (Prod.mk s ⁻¹' D.take i).indicator id v ∂P.law i

def reach (i : Fin n) (s : S) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, ∫ y, D.reject P i j s y ∂μ j

theorem reach_eq (i : Fin n) :
    D.schedule.plan.reachProbability P (Measure.pi μ) i = ∫ s, D.reach P μ i s ∂μ i := by
  let A := D.schedule.plan.reached i
  have hA : MeasurableSet A := D.schedule.plan.reached_measurable i
  have hi : Integrable (A.indicator (1 : Values n × (Fin n → S) → ℝ))
      (P.valuesLaw.prod (Measure.pi μ)) := (integrable_const (1:ℝ)).indicator hA
  change (P.valuesLaw.prod (Measure.pi μ)).real A = _
  rw [← integral_indicator_one hA,integral_prod_symm _ hi]
  have he (x : Fin n → S) :
      (∫ v, A.indicator (1 : Values n × (Fin n → S) → ℝ) (v,x) ∂P.valuesLaw) =
        (∏ j ∈ Finset.univ.erase i, D.reject P i j (x i) (x j)) * 1 := by
    have hm : MeasurableSet {v | D.schedule.plan.reaches x v i} :=
      hA.preimage measurable_prodMk_right
    rw [mul_one,← show P.valuesLaw.real {v | D.schedule.plan.reaches x v i} =
        ∏ j ∈ Finset.univ.erase i, D.reject P i j (x i) (x j) from
        D.schedule.reaches_product_erase P x i,← integral_indicator_one hm]
    rfl
  simpa only [reach,mul_one] using
    local_average μ i (fun _ => 1) (D.reject P i) _ hi.integral_prod_right he

theorem payoff_eq (hP : Integrable Instance.maximum P.valuesLaw) :
    D.schedule.plan.payoff P (Measure.pi μ) =
      ∑ i, ∫ s, D.reach P μ i s * D.earn P i s ∂μ i := by
  have hi (i : Fin n) : Integrable
      ((D.schedule.plan.selected i).indicator (fun z => z.1 i))
      (P.valuesLaw.prod (Measure.pi μ)) :=
    ((measurePreserving_fst (μ:=P.valuesLaw) (ν:=Measure.pi μ)).integrable_comp_of_integrable
      (P.integrable_coordinate_of_maximum hP i)).indicator (D.schedule.plan.selected_measurable i)
  unfold Plan.payoff Plan.reward
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_prod_symm _ (hi i)]
  exact local_average μ i (D.earn P i) (D.reject P i) _ (hi i).integral_prod_right
    (fun x => D.schedule.selected_integral P x i)
end Local
end FreeOrder.Upper.Clock
end
