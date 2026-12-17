import FreeOrder.Model.Policy

/-! # Transporting a precommitted deterministic plan to any product realization -/

open Set MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace FreeOrder.FullInfo
open FreeOrder.Model

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Fin n → Ω → ℝ)

def realization (ω : Ω) : Values n := fun i => X i ω

def observedInstance (hm : ∀ i, Measurable (X i)) (hn : ∀ i ω, 0 ≤ X i ω) :
    Model.Instance n where
  law i := μ.map (X i)
  probability i := Measure.isProbabilityMeasure_map (hm i).aemeasurable
  nonnegative i := (ae_map_iff (hm i).aemeasurable (measurableSet_le measurable_const
    measurable_id)).mpr (ae_of_all μ (hn i))

theorem realization_preserving (hm : ∀ i, Measurable (X i)) (hn : ∀ i ω, 0 ≤ X i ω)
    (hX : iIndepFun X μ) :
    MeasurePreserving (realization X) μ (observedInstance (μ := μ) X hm hn).valuesLaw :=
  ⟨measurable_pi_lambda _ hm, hX.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)⟩

theorem realization_integrable (hm : ∀ i, Measurable (X i)) (hn : ∀ i ω, 0 ≤ X i ω)
    (hi : ∀ i, Integrable (X i) μ) :
    Integrable Instance.maximum (observedInstance (μ := μ) X hm hn).valuesLaw := by
  apply Instance.integrable_maximum
  intro i
  exact (integrable_map_measure aestronglyMeasurable_id (hm i).aemeasurable).mpr (hi i)

def realizationPayoff (π : Plan n Unit) (ω : Ω) : ℝ := π.reward (realization X ω, ())

theorem realization_prod_preserving
    (hm : ∀ i, Measurable (X i)) (hn : ∀ i ω, 0 ≤ X i ω)
    (hX : iIndepFun X μ) :
    MeasurePreserving (fun ω => (realization X ω, ())) μ
      ((observedInstance (μ := μ) X hm hn).valuesLaw.prod (Measure.dirac ())) := by
  have hr := realization_preserving X hm hn hX
  have ht : MeasurePreserving (fun v : Values n => (v, ()))
      (observedInstance (μ := μ) X hm hn).valuesLaw
      ((observedInstance (μ := μ) X hm hn).valuesLaw.prod (Measure.dirac ())) :=
    ⟨measurable_prodMk_right, (Measure.prod_dirac ()).symm⟩
  exact ht.comp hr

theorem realization_maximum (hm : ∀ i, Measurable (X i)) (hn : ∀ i ω, 0 ≤ X i ω)
    (hX : iIndepFun X μ) :
    (observedInstance (μ := μ) X hm hn).expectedMaximum =
      ∫ ω, Instance.maximum (realization X ω) ∂μ := by
  have hr := realization_preserving X hm hn hX
  unfold Instance.expectedMaximum
  rw [← hr.map_eq, integral_map hr.measurable.aemeasurable
    Instance.measurable_maximum.aestronglyMeasurable]

theorem realization_payoff (hm : ∀ i, Measurable (X i)) (hn : ∀ i ω, 0 ≤ X i ω)
    (hX : iIndepFun X μ) (π : Plan n Unit) :
    π.payoff (observedInstance (μ := μ) X hm hn) (Measure.dirac ()) =
      ∫ ω, realizationPayoff X π ω ∂μ := by
  have hr := realization_prod_preserving X hm hn hX
  unfold Plan.payoff
  rw [← hr.map_eq, integral_map hr.measurable.aemeasurable
    π.measurable_reward.aestronglyMeasurable]
  rfl

theorem known_realization {r : ℝ} (h : KnownGuarantee r)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i ω, 0 ≤ X i ω) (hX : iIndepFun X μ)
    (hp : 0 < ∫ ω, Instance.maximum (realization X ω) ∂μ) :
    ∃ π : Plan n Unit, Integrable (realizationPayoff X π) μ ∧
      r * (∫ ω, Instance.maximum (realization X ω) ∂μ) ≤
          ∫ ω, realizationPayoff X π ω ∂μ := by
  have hb := realization_integrable X hm hn hi
  obtain ⟨π,hπ⟩ := h n (observedInstance (μ := μ) X hm hn)
    ⟨hb, by rwa [realization_maximum X hm hn hX]⟩
  rw [realization_maximum X hm hn hX, realization_payoff X hm hn hX] at hπ
  exact ⟨π, (realization_prod_preserving X hm hn hX).integrable_comp_of_integrable
    (π.reward_integrable _ _ hb), hπ⟩

end FreeOrder.FullInfo
