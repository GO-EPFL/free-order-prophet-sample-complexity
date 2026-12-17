import FreeOrder.Upper.RaisedMoments

/-! Moving the expectation over training through the two weighted
moments of the regression. Only first moments of bounded observations
are required. -/
noncomputable section
open MeasureTheory Set FreeOrder.Upper.Pooling
open scoped Classical
namespace FreeOrder.Upper.Clock
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable {η : ℝ} {f : X → ℝ → ℝ} {g : ℝ → ℝ} {A : ℝ}

lemma avg_moment (hf : Measurable (Function.uncurry f))
    (hb : ∀ x, ∀ t ∈ Icc η 1, |f x t| ≤ 2)
    (he : ∀ t ∈ Icc η 1, (∫ x, f x t ∂μ) = A * g t)
    {w : ℝ → ℝ} (hw : Measurable w) (hu : ∀ t ∈ Icc η 1, |w t| ≤ 2) :
    Integrable (fun x => ∫ t, f x t * w t ∂prefixLaw η) μ ∧
      (∫ x, ∫ t, f x t*w t ∂prefixLaw η ∂μ) =
      A * (∫ t, g t*w t ∂prefixLaw η) := by
  haveI : IsFiniteMeasure (prefixLaw η) := by unfold prefixLaw; infer_instance
  have hi : Integrable (fun z : X × ℝ => f z.1 z.2*w z.2) (μ.prod (prefixLaw η)) := by
    apply Integrable.of_bound (hf.mul (hw.comp measurable_snd)).aestronglyMeasurable 4
    have h : ∀ᵐ z ∂μ.prod (prefixLaw η), z.2 ∈ Icc η 1 :=
      Measure.quasiMeasurePreserving_snd.ae
        (show ∀ᵐ t ∂prefixLaw η, t ∈ Icc η 1 from ae_restrict_mem measurableSet_Icc)
    filter_upwards [h] with z hz
    change ‖f z.1 z.2*w z.2‖ ≤ 4
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (hb _ _ hz) (hu _ hz) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod _ hi,integral_prod_symm _ hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ t ∂prefixLaw η, t ∈ Icc η 1 from ae_restrict_mem measurableSet_Icc] with t ht
  rw [integral_mul_const,he t ht,mul_assoc]

lemma projection_average (hη : η ∈ Ico (0:ℝ) 1) (hf : Measurable (Function.uncurry f))
    (hb : ∀ x, ∀ t ∈ Icc η 1, |f x t| ≤ 2)
    (he : ∀ t ∈ Icc η 1, (∫ x, f x t ∂μ) = A * g t)
    {t : ℝ} (ht : t ∈ Icc η 1) :
    let J := fun x => adjustment (prefixLaw η) (prefixWeight η) referenceSurvival (f x) t
    Integrable J μ ∧ (∫ x, J x ∂μ) =
      A * adjustment (prefixLaw η) (prefixWeight η) referenceSurvival g t := by
  let w := prefixWeight η
  let q := referenceSurvival
  let ν := prefixLaw η
  let a := ∫ u, w u ∂ν
  let b := ∫ u, q u*w u ∂ν
  let c := ∫ u, q u*(q u*w u) ∂ν
  let d := fun x => ∫ u, f x u*w u ∂ν
  let e := fun x => ∫ u, f x u*(q u*w u) ∂ν
  let l := gramDet ν w q
  have hw : Measurable w := measurable_id.sub measurable_const
  have hq : Measurable q := reference_survival_continuous.measurable
  have hw1 (u : ℝ) (h : u ∈ Icc η 1) : |w u| ≤ 1 := weight_unit hη.1 h
  obtain ⟨hd,hde⟩ := avg_moment μ hf hb he hw
    (fun u h => (hw1 u h).trans (by norm_num))
  obtain ⟨hi,hie⟩ := avg_moment μ hf hb he (hq.mul hw) (fun u h => by
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw1 u h)).trans (survival_abs u))
  simp only [Pi.mul_apply] at hi hie
  change Integrable d μ at hd
  change Integrable e μ at hi
  change (∫ x, d x ∂μ) = A * (∫ t, g t*w t ∂ν) at hde
  change (∫ x, e x ∂μ) = A * (∫ t, g t*(q t*w t) ∂ν) at hie
  have hf' : Integrable (fun x => f x t) μ := by
    have hm : Measurable (fun x => f x t) := hf.comp measurable_prodMk_right
    apply Integrable.of_bound hm.aestronglyMeasurable 2
    exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x t ht
  have hp (k : ℝ → ℝ) : (∫ u, q u*(k u*w u) ∂ν) = ∫ u, k u*(q u*w u) ∂ν := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => by ring
  intro J
  have heq : J = fun x => w t * (f x t - (d x*c-e x*b)/l - ((a*e x-b*d x)/l)*q t) := by
    funext x
    change adjustment ν w q (f x) t = _
    rw [adjustment,residual,intercept,slope,hp (f x)]
  have h1 := ((hd.mul_const c).sub' (hi.mul_const b)).div_const l
  have h2 := (((hi.const_mul a).sub' (hd.const_mul b)).div_const l).mul_const (q t)
  rw [heq]
  refine ⟨((hf'.sub' h1).sub' h2).const_mul _,?_⟩
  rw [integral_const_mul, integral_sub (hf'.sub' h1) h2,integral_sub hf' h1,
    integral_mul_const,integral_div,integral_div,
    integral_sub (hd.mul_const c) (hi.mul_const b),integral_sub (hi.const_mul a) (hd.const_mul b),
    integral_mul_const,integral_mul_const,integral_const_mul,integral_const_mul,hde,hie,he t ht]
  change _ = A * adjustment ν w q g t
  rw [adjustment,residual,intercept,slope,hp g]
  dsimp only [a,b,c,l,ν,w,q]
  ring
end FreeOrder.Upper.Clock
end
