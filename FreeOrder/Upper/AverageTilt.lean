import FreeOrder.Upper.TrainingDensity

/-! The law induced by the random density agrees exactly with the
population formula. No nonzero lower bound on a mean is needed. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Pooling
open scoped Classical
namespace FreeOrder.Upper.Clock
variable {n m : ℕ} {η a t ζ : ℝ} {X : ℝ → ℝ}

lemma sampleCenter_meas (η a : ℝ) (hX : Measurable X) : Measurable (sampleCenter η a X) :=
  ((hazard_meas a hX).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Icc η 1))).measurable.div_const _

lemma simulated_meas (η a : ℝ) (hX : Measurable X) :
    Measurable (Function.uncurry (simulatedProjection (m:=m) η a X)) := by
  let w := prefixWeight η
  let q := referenceSurvival
  let ν := prefixLaw η
  haveI : IsFiniteMeasure ν := by unfold ν prefixLaw; infer_instance
  have hw : Measurable w := measurable_id.sub measurable_const
  have hq : Measurable q := reference_survival_continuous.measurable
  have hd := (realized_meas (m:=m) a hX).mul (hw.comp measurable_snd)
  have h₁ := (hd.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable
  have h₂ := (((hq.comp measurable_snd).mul hd).stronglyMeasurable.integral_prod_right'
      (ν:=ν)).measurable
  have hA : Measurable (fun z : Signals m => intercept ν w q (realized a X z)) :=
    ((h₁.mul_const _).sub (h₂.mul_const _)).div_const _
  have hB : Measurable (fun z : Signals m => slope ν w q (realized a X z)) :=
    ((h₂.const_mul _).sub (h₁.const_mul _)).div_const _
  exact (hw.comp measurable_snd).mul (((realized_meas a hX).sub (hA.comp measurable_fst)).sub
    ((hB.comp measurable_fst).mul (hq.comp measurable_snd)))

lemma change_meas (η a ζ : ℝ) (hX : Measurable X) :
    Measurable (Function.uncurry (change (m:=m) η a ζ X)) := by
  have h₁ : Measurable (fun z : Draws m × ℝ => sampleHazard a X z.1.1 z.2) :=
    (hazard_meas a hX).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h₂ : Measurable (fun z : Draws m × ℝ => simulatedProjection η a X z.1.2 z.2) :=
    (simulated_meas η a hX).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact ((h₁.sub ((sampleCenter_meas η a hX).comp (measurable_fst.comp measurable_fst))).const_mul _).add
    (h₂.const_mul _)

theorem density_meas (η a ζ : ℝ) (hX : Measurable X) :
    Measurable (Function.uncurry (density (m:=m) η a ζ X)) := by
  have ht : Measurable (fun z : Draws m × ℝ => 1-z.2) := measurable_const.sub measurable_snd
  have h := (change_meas (m:=m) η a ζ hX).comp (measurable_fst.prodMk ht)
  exact measurable_const.add (h.indicator (ht measurableSet_Icc))

variable (P : Instance n) (i : Fin n)

theorem change_average (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (a ζ : ℝ) (m : ℕ)
    (hη : η ∈ Ico (0:ℝ) 1) (hX : Measurable X)
    (hx : ∀ t ∈ Icc η 1, 0 ≤ X t) (ht : t ∈ Icc η 1) :
    (∫ z, change η a ζ X z t ∂drawLaw P i m) =
      raisedTilt (censored P a) i X η (ζ * amplification m (moment P i)) t := by
  let μ := marks P i
  let ν := Measure.pi (fun _ : Fin m => μ)
  have hh : Measurable (fun z : ℝ × ℝ => sampleHazard a X z t) :=
    (hazard_meas a hX).comp measurable_prodMk_right
  have hm : Measurable (fun z : Signals m => simulatedProjection η a X z t) :=
    (simulated_meas (m:=m) η a hX).comp measurable_prodMk_right
  have hi : Integrable (fun z => sampleHazard a X z t) μ := by
    apply Integrable.of_bound hh.aestronglyMeasurable 1
    filter_upwards with z
    have h := sampleHazard_unit a X z (hη.1.trans ht.1)
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2
  have hc : Integrable (sampleCenter η a X) μ := by
    apply Integrable.of_bound (sampleCenter_meas η a hX).aestronglyMeasurable 1
    filter_upwards with z
    have h := sampleCenter_unit a X z hη
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2
  have hp : Integrable (fun z => simulatedProjection η a X z t) ν := by
    apply Integrable.of_bound hm.aestronglyMeasurable (projectionNorm η * 2)
    filter_upwards with z
    rw [Real.norm_eq_abs]; exact simulated_bound hη hX z ht
  have h₁ : Integrable (fun z : Draws m => sampleHazard a X z.1 t - sampleCenter η a X z.1)
      (μ.prod ν) := (hi.sub' hc).comp_fst ν
  have h₂ : Integrable (fun z : Draws m => simulatedProjection η a X z.2 t)
      (μ.prod ν) := hp.comp_snd μ
  unfold change drawLaw raisedTilt
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul,
    integral_fun_fst (fun z => sampleHazard a X z t - sampleCenter η a X z),
    integral_fun_snd (fun z => simulatedProjection η a X z t),probReal_univ,probReal_univ,
    one_smul,one_smul,integral_sub hi hc,sampleHazard_mean P i hP a hX,
    sampleCenter_mean P i hP a hX hη.1,simulated_mean P i hP a m hη hX hx ht,mul_assoc]

end FreeOrder.Upper.Clock
end
