import FreeOrder.Upper.AverageTilt

/-! Averaging the inspection density over the training observations,
at every clock time including the two endpoints of the tilted prefix. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Pooling
open scoped Classical
namespace FreeOrder.Upper.Clock
variable {n m : ℕ} {η a t ζ : ℝ} {X : ℝ → ℝ}

def meanDensity (P : Instance n) (i : Fin n) (m : ℕ) (η a ζ : ℝ) (X : ℝ → ℝ) (u : ℝ) :=
  ∫ z, density η a ζ X z u ∂drawLaw P i m

variable (P : Instance n) (i : Fin n)
theorem train_int (m : ℕ) (a : ℝ) (hη : η ∈ Ico (0:ℝ) 1) (hX : Measurable X)
    (hζ : |ζ| * (projectionNorm η*2) ≤ 1/5) (u : ℝ) :
    Integrable (fun z => density η a ζ X z u) (drawLaw P i m) := by
  have hm := (density_meas (m:=m) η a ζ hX).comp (measurable_prodMk_right (y:=u))
  apply Integrable.of_bound hm.aestronglyMeasurable 2
  filter_upwards with z
  change ‖density η a ζ X z u‖ ≤ 2
  have h := density_bounds (a:=a) hη hX hζ z u
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith only [h.1] : 0 ≤ density η a ζ X z u)]
  linarith only [h.2]

theorem mean_int (m : ℕ) (a : ℝ) (hη : η ∈ Ico (0:ℝ) 1) (hX : Measurable X)
    (hζ : |ζ| * (projectionNorm η*2) ≤ 1/5) :
    IntervalIntegrable (meanDensity P i m η a ζ X) volume 0 1 := by
  have hm : Measurable (meanDensity P i m η a ζ X) :=
    ((density_meas (m:=m) η a ζ hX).stronglyMeasurable.integral_prod_left'
      (μ:=drawLaw P i m)).measurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply Integrable.of_bound hm.aestronglyMeasurable 2
  filter_upwards with u
  refine (norm_integral_le_of_norm_le (integrable_const (2:ℝ)) ?_).trans (by simp)
  filter_upwards with z
  have h := density_bounds (a:=a) hη hX hζ z u
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith only [h.1] : 0 ≤ density η a ζ X z u)]
  linarith only [h.2]

theorem mean_inside (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (a : ℝ) (m : ℕ)
    (hη : η ∈ Ico (0:ℝ) 1) (hX : Measurable X)
    (hζ : |ζ| * (projectionNorm η*2) ≤ 1/5)
    (hx : ∀ s ∈ Icc η 1, 0 ≤ X s) (ht : t ∈ Icc η 1) :
    meanDensity P i m η a ζ X (1-t) =
      1 + raisedTilt (censored P a) i X η (ζ * amplification m (moment P i)) t := by
  have hi := train_int P i m a hη hX hζ (1-t)
  have he (z : Draws m) : density η a ζ X z (1-t) = 1 + change η a ζ X z t := by
    rw [density,sub_sub_cancel,indicator_of_mem ht]
  simp_rw [he] at hi
  have hj : Integrable (fun z => change η a ζ X z t) (drawLaw P i m) := by
    simpa only [add_sub_cancel_left] using hi.sub' (integrable_const (1:ℝ))
  unfold meanDensity
  simp_rw [he]
  rw [integral_add (integrable_const _) hj,change_average P i hP a ζ m hη hX hx ht]
  simp

theorem mean_outside (a ζ : ℝ) (m : ℕ) (X : ℝ → ℝ) (ht : t ∈ Ioc (1-η) 1) :
    meanDensity P i m η a ζ X t = 1 := by
  have h : 1-t ∉ Icc η 1 := fun hh => by linarith only [hh.1,ht.1]
  simp [meanDensity,density,h]

theorem sampler_average (m : ℕ) (a : ℝ) (hη : η ∈ Ico (0:ℝ) 1) (hX : Measurable X)
    (hζ : |ζ| * (projectionNorm η*2) ≤ 1/5)
    (F : Draws m → unitInterval → ℝ) (hF : Measurable (Function.uncurry F))
    (hf : ∀ z (g : ℝ → ℝ), Measurable g →
      (∫ u, g (F z u)) = ∫ t, g t * density η a ζ X z t ∂timeLaw)
    (g : ℝ → ℝ) (hg : Measurable g) (hgu : ∀ t, g t ∈ Icc (0:ℝ) 1) :
    (∫ z, g (F z.1 z.2) ∂(drawLaw P i m).prod volume) =
      ∫ t in (0:ℝ)..1, g t * meanDensity P i m η a ζ X t := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine average_density (drawLaw P i m) _ (density_meas η a ζ hX) ?_ F hF hf g hg hgu
  filter_upwards with z
  have h := density_bounds (a:=a) hη hX hζ z.1 z.2
  exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
end FreeOrder.Upper.Clock
end
