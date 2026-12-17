import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regret at a position with two different optimal thresholds

We perform the two-point testing argument at each fixed offer first, and
then integrate over offers. This avoids constructing any maximal coupling.
The history can contain the training array, private seed and earlier offers.
-/
noncomputable section
open MeasureTheory Set

namespace FreeOrder.Lower

/-- Area of the triangle of unavoidable losses (right panel of the decision figure). -/
theorem triangle_integral {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Ioc a b, min (x-a) (b-x) = (b-a)^2/4 := by
  let m := (a+b)/2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  let f := fun x : ℝ => min (x-a) (b-x)
  have hf : Continuous f := (continuous_id.sub continuous_const).min
    (continuous_const.sub continuous_id)
  have hleft : ∫ x in a..m, f x = ∫ x in a..m, (x-a) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ham]
    intro x hx
    exact min_eq_left (by linarith [show x ≤ (a+b)/2 from hx.2])
  have hright : ∫ x in m..b, f x = ∫ x in m..b, (b-x) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hmb]
    intro x hx
    exact min_eq_right (by linarith [show (a+b)/2 ≤ x from hx.1])
  change (∫ x in Ioc a b, f x) = _
  rw [← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable a m) (hf.intervalIntegrable m b), hleft, hright,
      intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ => a)
        (continuous_id.intervalIntegrable a m)
        (continuous_const.intervalIntegrable a m),
      intervalIntegral.integral_sub (f := fun _ => b) (g := fun x : ℝ => x)
        (continuous_const.intervalIntegrable m b)
        (continuous_id.intervalIntegrable m b)]
  simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul, m]
  ring

/-- Total loss of one decision if reached, for a particular offer and fallback. -/
def actionLoss (t x : ℝ) (take : Bool) : ℝ :=
  max x t - if take then x else t

theorem actionLoss_nonneg (t x : ℝ) (take : Bool) : 0 ≤ actionLoss t x take := by
  cases take
  · exact sub_nonneg.mpr (le_max_right x t)
  · exact sub_nonneg.mpr (le_max_left x t)

theorem two_action_loss {t₀ x t₁ : ℝ} (h₀ : t₀ ≤ x) (h₁ : x ≤ t₁) (take : Bool) :
    min (x-t₀) (t₁-x) ≤ actionLoss t₀ x take + actionLoss t₁ x take := by
  cases take <;> simp [actionLoss, max_eq_left h₀, max_eq_right h₁]

/-- At a fixed offer, use the same acceptance event in both experiments.
Rejection under the first law and acceptance under the second must together
cover the reached mass less the one-sided total-variation discrepancy. -/
theorem testing_at_offer {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {reach take : Set Ω} (hta : take ⊆ reach) (htm : MeasurableSet take)
    {a b x η : ℝ} (hx : x ∈ Ioc a b)
    (htv : μ.real take ≤ ν.real take + η) :
    (μ.real reach - η) * min (x-a) (b-x) ≤
      μ.real (reach \ take) * (x-a) + ν.real take * (b-x) := by
  have hmn : 0 ≤ min (x-a) (b-x) :=
    le_min (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2)
  have hcov : μ.real reach - η ≤ μ.real (reach \ take) + ν.real take := by
    rw [measureReal_sdiff hta htm]
    linarith
  refine (mul_le_mul_of_nonneg_right hcov hmn).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) measureReal_nonneg)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) measureReal_nonneg)

/-- The contribution of an offer to expected regret, after integrating out
the history. Acceptance is specified by a subset of the reached histories. -/
def positionLoss {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (reach : Set Ω) (take : ℝ → Set Ω) (t x : ℝ) : ℝ :=
  μ.real (reach \ take x) * actionLoss t x false +
    μ.real (take x) * actionLoss t x true

theorem positionLoss_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (reach : Set Ω) (take : ℝ → Set Ω) (t x : ℝ) :
    0 ≤ positionLoss μ reach take t x :=
  add_nonneg (mul_nonneg measureReal_nonneg (actionLoss_nonneg _ _ _))
    (mul_nonneg measureReal_nonneg (actionLoss_nonneg _ _ _))

/-- The two experiments can have atoms anywhere. Only a common Lebesgue
lower bound on their restrictions to the disagreement interval is used.
The factor μ(reach)−η is the amount of common history mass guaranteed
by eventwise total variation. -/
theorem common_history_regret {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {reach : Set Ω} {take : ℝ → Set Ω}
    (ht : ∀ x, take x ⊆ reach) (hmt : ∀ x, MeasurableSet (take x))
    {a b η density : ℝ} (hab : a ≤ b) (hd : 0 < density)
    (htv : ∀ s : Set Ω, MeasurableSet s → μ.real s ≤ ν.real s + η)
    {P Q : Measure ℝ}
    (hP : ENNReal.ofReal density • volume.restrict (Ioc a b) ≤ P)
    (hQ : ENNReal.ofReal density • volume.restrict (Ioc a b) ≤ Q)
    (h₀ : Integrable (positionLoss μ reach take a) P)
    (h₁ : Integrable (positionLoss ν reach take b) Q) :
    density * ((μ.real reach - η) * ((b-a)^2/4)) ≤
      (∫ x, positionLoss μ reach take a x ∂P) +
      (∫ x, positionLoss ν reach take b x ∂Q) := by
  let ρ := ENNReal.ofReal density • volume.restrict (Ioc a b)
  let f := positionLoss μ reach take a
  let g := positionLoss ν reach take b
  have hP' : ρ ≤ P := hP
  have hQ' : ρ ≤ Q := hQ
  have hfm : ∫ x, f x ∂ρ ≤ ∫ x, f x ∂P := integral_mono_measure hP'
    (Filter.Eventually.of_forall fun x => positionLoss_nonneg _ _ _ _ x) h₀
  have hgm : ∫ x, g x ∂ρ ≤ ∫ x, g x ∂Q := integral_mono_measure hQ'
    (Filter.Eventually.of_forall fun x => positionLoss_nonneg _ _ _ _ x) h₁
  refine le_trans ?_ (add_le_add hfm hgm)
  rw [← integral_add (h₀.mono_measure hP') (h₁.mono_measure hQ')]
  have htri : IntegrableOn (fun x => (μ.real reach - η) * min (x-a) (b-x)) (Ioc a b) := by
    have hc : Continuous (fun x : ℝ => (μ.real reach - η) * min (x-a) (b-x)) :=
      continuous_const.mul ((continuous_id.sub continuous_const).min
        (continuous_const.sub continuous_id))
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have htri' := htri.smul_measure (c := ENNReal.ofReal density) ENNReal.ofReal_ne_top
  have hcompare : (∫ x, (μ.real reach - η) * min (x-a) (b-x) ∂ρ) ≤
      ∫ x, (f x + g x) ∂ρ := by
    refine integral_mono_ae htri' ((h₀.mono_measure hP').add (h₁.mono_measure hQ')) ?_
    have hmem : ∀ᵐ x ∂ρ, x ∈ Ioc a b := by
      exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
    filter_upwards [hmem] with x hx
    have htest := testing_at_offer (μ := μ) (ν := ν) (ht x) (hmt x) hx (htv _ (hmt x))
    simpa [f, g, positionLoss, actionLoss, max_eq_left hx.1.le, max_eq_right hx.2]
      using htest
  refine le_trans ?_ hcompare
  simp only [ρ, integral_smul_measure, ENNReal.toReal_ofReal hd.le, smul_eq_mul,
    integral_const_mul, triangle_integral hab]
  exact le_of_eq (by ring)

end FreeOrder.Lower
