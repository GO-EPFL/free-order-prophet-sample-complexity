import FreeOrder.Upper.ProjectionAverage
import FreeOrder.Upper.TriggerOffer

/-! A training realization of the projected component. Its magnitude
and the vanishing moments hold for every training array. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Pooling
open scoped Classical
namespace FreeOrder.Upper.Clock
variable {n m : ℕ} {η a t ζ : ℝ} {X : ℝ → ℝ}

abbrev Signals (m : ℕ) := Fin m → ℝ × ℝ

def realized (a : ℝ) (X : ℝ → ℝ) (z : Signals m) (t : ℝ) :=
  referenceSurvival t * sampleGain a (max 0 (X t)) z

lemma realized_bound (a : ℝ) (X : ℝ → ℝ) (z : Signals m) (t : ℝ) :
    |realized a X z t| ≤ 2 := by
  have h := sample_unit a (le_max_left 0 (X t)) z
  rw [realized,abs_mul,abs_of_nonneg h.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) h.2).trans (survival_abs _)

lemma realized_meas (a : ℝ) (hX : Measurable X) :
    Measurable (Function.uncurry (realized (m:=m) a X)) := by
  refine (reference_survival_continuous.measurable.comp measurable_snd).mul ?_
  refine Finset.measurable_sum (f:=fun j (z : Signals m × ℝ) =>
    term chance (sampleExcess a (max 0 (X z.2))) j z.1) Finset.univ ?_
  intro j _
  have ho := (offer_meas a).comp ((measurable_pi_apply j).comp
    (measurable_fst : Measurable (Prod.fst : Signals m × ℝ → Signals m)))
  exact ((ho.sub (measurable_const.max (hX.comp measurable_snd))).max measurable_const).mul
    (Finset.measurable_prod _ (fun l _ => measurable_const.sub
      (chance_meas.comp ((measurable_pi_apply l).comp measurable_fst))))

lemma realized_integrable (a : ℝ) (hX : Measurable X) (z : Signals m) (η : ℝ) :
    IntegrableOn (realized a X z) (Icc η 1) := by
  have hm := (realized_meas (m:=m) a hX).comp
    (measurable_prodMk_left (x:=z) (β:=ℝ))
  simp only [Function.comp_def,Function.uncurry] at hm
  refine Integrable.of_bound hm.aestronglyMeasurable 2 ?_
  filter_upwards with u
  rw [Real.norm_eq_abs]
  exact realized_bound _ _ _ _

def simulatedProjection (η a : ℝ) (X : ℝ → ℝ) (z : Signals m) :=
  adjustment (prefixLaw η) (prefixWeight η) referenceSurvival (realized a X z)

theorem simulated_bound (hη : η ∈ Ico (0:ℝ) 1) (hX : Measurable X)
    (z : Signals m) (ht : t ∈ Icc η 1) :
    |simulatedProjection η a X z t| ≤ projectionNorm η * 2 :=
  adjustment_sup hη (realized_integrable a hX z η) (by norm_num)
    (fun u _ => realized_bound _ _ _ u) ht

theorem simulated_zero (hη : η ∈ Ico (0:ℝ) 1) (hX : Measurable X) (z : Signals m) :
    (∫ t in Icc η 1, simulatedProjection η a X z t) = 0 :=
  (prefix_moments hη (realized_integrable a hX z η)).1

theorem simulated_mean (P : Instance n) (i : Fin n)
    (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (a : ℝ) (m : ℕ)
    (hη : η ∈ Ico (0:ℝ) 1) (hX : Measurable X)
    (hx : ∀ t ∈ Icc η 1, 0 ≤ X t) (ht : t ∈ Icc η 1) :
    (∫ z, simulatedProjection η a X z t ∂Measure.pi (fun _ : Fin m => marks P i)) =
      amplification m (moment P i) * adjustment (prefixLaw η) (prefixWeight η)
        referenceSurvival (raisedExcess (censored P a) i X) t := by
  have he (u : ℝ) (hu : u ∈ Icc η 1) :
      (∫ z, realized a X z u ∂Measure.pi (fun _ : Fin m => marks P i)) =
      amplification m (moment P i) * raisedExcess (censored P a) i X u := by
    unfold realized raisedExcess
    rw [max_eq_right (hx u hu),integral_const_mul,sample_mean P i hP a (hx u hu)]
    ring
  exact (projection_average _ hη (realized_meas a hX)
    (fun z u _ => realized_bound _ _ z u) he ht).2
end FreeOrder.Upper.Clock
end
