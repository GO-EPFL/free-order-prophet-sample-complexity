import FreeOrder.Upper.ClockLaw
import FreeOrder.Upper.UniformRanks

/-! Mixing two independent sampling devices by a random biased coin.
The realized bias may depend on a fresh observation. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Ranks
open scoped Classical
namespace FreeOrder.Upper.Clock

lemma coin_average {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (x y : ℝ) :
    (∫ u, if u ≤ p then x else y ∂Sample.uniformClock) = p*x+(1-p)*y := by
  change (∫ u, (Iic p).piecewise (fun _ => x) (fun _ => y) u ∂Sample.uniformClock) = _
  rw [integral_piecewise measurableSet_Iic (integrable_const _).integrableOn
    (integrable_const _).integrableOn,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,probReal_compl_eq_one_sub measurableSet_Iic,uniformClock_lowerCDF,
    min_eq_left hp.2,max_eq_left hp.1]

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def chooseTime (p x : X → ℝ) (y : Y → ℝ) (z : X × ℝ × Y) :=
  if z.2.1 ≤ p z.1 then x z.1 else y z.2.2

lemma measurable_chooseTime {p x : X → ℝ} {y : Y → ℝ}
    (hp : Measurable p) (hx : Measurable x) (hy : Measurable y) :
    Measurable (chooseTime p x y) :=
  Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd) (hp.comp measurable_fst))
    (hx.comp measurable_fst) (hy.comp (measurable_snd.comp measurable_snd))

lemma test_unit {f : X → ℝ} (hf : Measurable f) {g : ℝ → ℝ}
    (hg : Measurable g) (hu : ∀ t, g t ∈ Icc (0:ℝ) 1) :
    Integrable (fun z => g (f z)) μ := by
  apply Integrable.of_bound (hg.comp hf).aestronglyMeasurable 1
  filter_upwards with z
  change ‖g (f z)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (hu _).1]
  exact (hu _).2

theorem choose_average {p x : X → ℝ} {y : Y → ℝ}
    (hp : Measurable p) (hx : Measurable x) (hy : Measurable y)
    (hu : ∀ᵐ z ∂μ, p z ∈ Icc (0:ℝ) 1)
    {g : ℝ → ℝ} (hg : Measurable g) (hgu : ∀ t, g t ∈ Icc (0:ℝ) 1) :
    (∫ z, g (chooseTime p x y z) ∂μ.prod (Sample.uniformClock.prod ν)) =
      ∫ z, p z * g (x z) + (1-p z)*(∫ s, g (y s) ∂ν) ∂μ := by
  rw [integral_prod _ (test_unit _ (measurable_chooseTime hp hx hy) hg hgu)]
  apply integral_congr_ae
  filter_upwards [hu] with z hz
  have hm : Measurable (fun a : ℝ × Y => chooseTime p x y (z,a)) :=
    (measurable_chooseTime hp hx hy).comp measurable_prodMk_left
  rw [integral_prod _ (test_unit _ hm hg hgu),← coin_average hz]
  apply integral_congr_ae
  filter_upwards with u
  by_cases h : u ≤ p z <;> simp [chooseTime,h]

theorem independent_mix {p x : X → ℝ} {y : Y → ℝ}
    (hp : Measurable p) (hx : Measurable x) (hy : Measurable y)
    (hu : ∀ᵐ z ∂μ, p z ∈ Icc (0:ℝ) 1) (c : ℝ)
    (hmean : (∫ z, p z ∂μ) = c)
    {g : ℝ → ℝ} (hg : Measurable g) (hgu : ∀ t, g t ∈ Icc (0:ℝ) 1) :
    (∫ z, g (chooseTime p x y z) ∂μ.prod (Sample.uniformClock.prod ν)) =
      (∫ z, p z*g (x z) ∂μ) + (1-c)*(∫ s, g (y s) ∂ν) := by
  have hi : Integrable p μ := by
    apply Integrable.of_bound hp.aestronglyMeasurable 1
    filter_upwards [hu] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg hz.1]; exact hz.2
  have hj : Integrable (fun z => p z*g (x z)) μ := by
    apply hi.mono (hp.mul (hg.comp hx)).aestronglyMeasurable
    filter_upwards [hu] with z hz
    change ‖p z*g (x z)‖ ≤ ‖p z‖
    rw [norm_mul,Real.norm_eq_abs (g _),abs_of_nonneg (hgu _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hgu _).2
  rw [choose_average μ ν hp hx hy hu hg hgu,
    integral_add hj (((integrable_const (1:ℝ)).sub' hi).mul_const _),integral_mul_const,
    integral_sub (integrable_const _) hi,hmean]
  simp

end FreeOrder.Upper.Clock
end
