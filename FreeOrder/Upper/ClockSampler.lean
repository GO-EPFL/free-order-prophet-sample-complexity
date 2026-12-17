import FreeOrder.Statistics.IntegratedRisk
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Randomized sampling of an entire measurable family of time densities
from a single uniform seed, followed by averaging over placement data. -/
noncomputable section
open MeasureTheory Set ProbabilityTheory FreeOrder.Statistics
open scoped Classical ENNReal
namespace FreeOrder.Upper.Clock
variable {X : Type} [MeasurableSpace X]

theorem sample_density (r : X → ℝ → ℝ) (hr : Measurable (Function.uncurry r))
    (hn : ∀ x, ∀ᵐ t ∂timeLaw, 0 ≤ r x t)
    (hi : ∀ x, Integrable (r x) timeLaw) (hs : ∀ x, (∫ t, r x t ∂timeLaw) = 1) :
    ∃ F : X → unitInterval → ℝ, Measurable (Function.uncurry F) ∧
      ∀ x (g : ℝ → ℝ), Measurable g →
        (∫ u, g (F x u)) = ∫ t, g t * r x t ∂timeLaw := by
  let f := fun x t => ENNReal.ofReal (r x t)
  have hf : Measurable (Function.uncurry f) := hr.ennreal_ofReal
  let κ := (Kernel.const X timeLaw).withDensity f
  have he (x : X) : κ x = timeLaw.withDensity (f x) := by
    rw [show κ = _ from rfl,Kernel.withDensity_apply _ hf,Kernel.const_apply]
  haveI : IsMarkovKernel κ := by
    constructor
    intro x
    constructor
    rw [he,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal (hi x) (hn x)).symm.trans (by rw [hs,ENNReal.ofReal_one])
  obtain ⟨F,hF,hmap⟩ := κ.exists_measurable_map_eq_unitInterval
  refine ⟨F,hF,?_⟩
  intro x g hg
  have hFx : Measurable (F x) := hF.comp measurable_prodMk_left
  have hfx : Measurable (f x) := hf.comp measurable_prodMk_left
  rw [← integral_map hFx.aemeasurable hg.aestronglyMeasurable,hmap,he,
    integral_withDensity_eq_integral_toReal_smul hfx
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn x] with t ht
  rw [smul_eq_mul,show f x t = ENNReal.ofReal (r x t) from rfl,
    ENNReal.toReal_ofReal ht,mul_comm]

theorem average_density (μ : Measure X) [IsProbabilityMeasure μ]
    (r : X → ℝ → ℝ) (hr : Measurable (Function.uncurry r))
    (hb : ∀ᵐ z ∂μ.prod timeLaw, |r z.1 z.2| ≤ 2)
    (F : X → unitInterval → ℝ) (hF : Measurable (Function.uncurry F))
    (he : ∀ x (g : ℝ → ℝ), Measurable g →
      (∫ u, g (F x u)) = ∫ t, g t * r x t ∂timeLaw)
    (g : ℝ → ℝ) (hg : Measurable g) (hgu : ∀ t, g t ∈ Icc (0:ℝ) 1) :
    (∫ z, g (F z.1 z.2) ∂μ.prod volume) =
      ∫ t, g t * (∫ x, r x t ∂μ) ∂timeLaw := by
  have hi : Integrable (fun z => g (F z.1 z.2)) (μ.prod volume) := by
    refine Integrable.of_bound (hg.comp hF).aestronglyMeasurable 1 ?_
    filter_upwards with z
    change ‖g (F z.1 z.2)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (hgu _).1]
    exact (hgu _).2
  have hj : Integrable (fun z => g z.2 * r z.1 z.2) (μ.prod timeLaw) := by
    refine Integrable.of_bound ((hg.comp measurable_snd).mul hr).aestronglyMeasurable 2 ?_
    filter_upwards [hb] with z hz
    change ‖g z.2 * r z.1 z.2‖ ≤ 2
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hgu z.2).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hgu z.2).2).trans hz
  rw [integral_prod _ hi]
  simp_rw [fun x => he x g hg]
  rw [← integral_prod _ hj,integral_prod_symm _ hj]
  simp_rw [integral_const_mul]
end FreeOrder.Upper.Clock
end
