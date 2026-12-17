import FreeOrder.Upper.MeanDensity

/-! Joint measurability in the pilot and all fresh observations.
This is needed to select a single sampling map before fixing the laws. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Pooling
open scoped Classical
namespace FreeOrder.Upper.Clock
variable {W : Type} [MeasurableSpace W] {m : ℕ}
variable {a : W → ℝ} {X : W → ℝ → ℝ} {η ζ : ℝ}

lemma offer_joint (ha : Measurable a) {z : W → ℝ × ℝ} (hz : Measurable z) :
    Measurable (fun y => offer (a y) (z y)) := by
  have hi : Measurable (fun y => retain (a y) (z y)) :=
    Measurable.ite (measurableSet_lt (hz.fst.mul ha) hz.snd) hz.snd measurable_const
  exact measurable_const.min (measurable_const.max hi)

lemma hazard_joint (ha : Measurable a) (hX : Measurable (Function.uncurry X))
    {z : W → ℝ × ℝ} (hz : Measurable z) :
    Measurable (fun p : W × ℝ => sampleHazard (a p.1) (X p.1) (z p.1) p.2) := by
  let A := {u : (W × ℝ) × ℝ | u.1.2 ≤ u.2 ∧ u.2 ≤ 1}
  have hA : MeasurableSet A := (measurableSet_le (measurable_snd.comp measurable_fst)
    measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
  have hi : Measurable (fun u : (W × ℝ) × ℝ => signal (a u.1.1) (X u.1.1) (z u.1.1) u.2) :=
    Measurable.ite (measurableSet_lt
      (hX.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      ((offer_joint ha hz).comp (measurable_fst.comp measurable_fst))) measurable_const measurable_const
  have hm := ((hi.indicator hA).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  convert hm using 1
  funext u
  rw [sampleHazard,← integral_indicator measurableSet_Icc]
  rfl

lemma realized_joint (ha : Measurable a) (hX : Measurable (Function.uncurry X))
    {z : W → Signals m} (hz : Measurable z) :
    Measurable (fun p : W × ℝ => realized (a p.1) (X p.1) (z p.1) p.2) := by
  refine (reference_survival_continuous.measurable.comp measurable_snd).mul ?_
  refine Finset.measurable_sum (f:=fun j (p : W × ℝ) =>
    term chance (sampleExcess (a p.1) (max 0 (X p.1 p.2))) j (z p.1)) Finset.univ ?_
  intro j _
  have ho := (offer_joint ha ((measurable_pi_apply j).comp hz)).comp
    (measurable_fst : Measurable (Prod.fst : W × ℝ → W))
  exact ((ho.sub (measurable_const.max hX)).max measurable_const).mul
    (Finset.measurable_prod _ (fun l _ => measurable_const.sub
      (chance_meas.comp (((measurable_pi_apply l).comp hz).comp measurable_fst))))

lemma projection_joint {f : W → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) (η : ℝ) :
    Measurable (fun p : W × ℝ =>
      adjustment (prefixLaw η) (prefixWeight η) referenceSurvival (f p.1) p.2) := by
  let w := prefixWeight η
  let q := referenceSurvival
  let ν := prefixLaw η
  haveI : IsFiniteMeasure ν := by unfold ν prefixLaw; infer_instance
  have hw : Measurable w := measurable_id.sub measurable_const
  have hq : Measurable q := reference_survival_continuous.measurable
  have hd := hf.mul (hw.comp measurable_snd)
  have h₁ := (hd.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable
  have h₂ := (((hq.comp measurable_snd).mul hd).stronglyMeasurable.integral_prod_right'
      (ν:=ν)).measurable
  have hA : Measurable (fun z => intercept ν w q (f z)) :=
    ((h₁.mul_const _).sub (h₂.mul_const _)).div_const _
  have hB : Measurable (fun z => slope ν w q (f z)) :=
    ((h₂.const_mul _).sub (h₁.const_mul _)).div_const _
  exact (hw.comp measurable_snd).mul ((hf.sub (hA.comp measurable_fst)).sub
    ((hB.comp measurable_fst).mul (hq.comp measurable_snd)))

lemma reverse_indicator_joint {g : W → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) (η : ℝ) :
    Measurable (fun p : W × ℝ => 1 + (Icc η 1).indicator (g p.1) (1-p.2)) := by
  have ht : Measurable (fun p : W × ℝ => 1-p.2) := measurable_const.sub measurable_snd
  have hi := (hg.comp (measurable_fst.prodMk ht)).indicator (ht (measurableSet_Icc (a:=η) (b:=1)))
  have he : (fun p : W × ℝ => 1 + (Icc η 1).indicator (g p.1) (1-p.2)) =
      fun p => 1 + ((fun p : W × ℝ => 1-p.2) ⁻¹' Icc η 1).indicator
        ((Function.uncurry g) ∘ (fun p => (p.1,1-p.2))) p := by
    funext p
    simp only [Set.indicator_apply,mem_preimage,Function.comp_apply,Function.uncurry]
  rw [he]
  exact measurable_const.add hi

lemma projection_sample_joint (ha : Measurable a) (hX : Measurable (Function.uncurry X))
    {z : W → Signals m} (hz : Measurable z) (η : ℝ) :
    Measurable (fun p : W × ℝ => simulatedProjection η (a p.1) (X p.1) (z p.1) p.2) :=
  projection_joint (f:=fun y => realized (a y) (X y) (z y))
    (realized_joint ha hX hz) η

lemma density_sample_joint (ha : Measurable a) (hX : Measurable (Function.uncurry X))
    {z : W → Draws m} (hz : Measurable z) (η ζ : ℝ) :
    Measurable (fun p : W × ℝ => density η (a p.1) ζ (X p.1) (z p.1) p.2) := by
  apply reverse_indicator_joint (g:=fun y => change η (a y) ζ (X y) (z y))
  have hh := hazard_joint ha hX hz.fst
  have hc : Measurable (fun y => sampleCenter η (a y) (X y) (z y).1) :=
    (hh.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Icc η 1))).measurable.div_const _
  have hp := projection_sample_joint ha hX hz.snd η
  exact ((hh.sub (hc.comp measurable_fst)).const_mul (2/5)).add (hp.const_mul ζ)

theorem time_sampler (m : ℕ) (ha : Measurable a) (hX : Measurable (Function.uncurry X))
    (hη : η ∈ Ico (0:ℝ) 1) (hζ : |ζ| * (projectionNorm η*2) ≤ 1/5) :
    ∃ F : W → Draws m × unitInterval → ℝ, Measurable (Function.uncurry F) ∧
      ∀ y, ∀ n : ℕ, ∀ P : Instance n, ∀ i, ∀ g : ℝ → ℝ, Measurable g →
        (∀ t, g t ∈ Icc (0:ℝ) 1) →
        (∫ z, g (F y z) ∂(drawLaw P i m).prod volume) =
          ∫ t in (0:ℝ)..1, g t * meanDensity P i m η (a y) ζ (X y) t := by
  let r := fun p : W × Draws m => density η (a p.1) ζ (X p.1) p.2
  have hr : Measurable (Function.uncurry r) :=
    density_sample_joint (ha.comp measurable_fst) (X:=fun z : W × Draws m => X z.1)
      (hX.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_snd η ζ
  have hx (y : W) : Measurable (X y) := hX.comp measurable_prodMk_left
  have hi (z : W × Draws m) := density_integral hη (hx z.1) z.2 (a z.1) ζ
  have hn (z : W × Draws m) : ∀ᵐ t ∂timeLaw, 0 ≤ r z t :=
    Filter.Eventually.of_forall fun t => le_trans (by norm_num : (0:ℝ) ≤ 2/5)
      (density_bounds hη (hx z.1) hζ z.2 t).1
  obtain ⟨G,hG,hg⟩ := sample_density r hr hn (fun z => (hi z).1) (fun z => (hi z).2)
  refine ⟨fun y z => G (y,z.1) z.2,hG.comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)),?_⟩
  intro y n P i g hgm hgu
  have hm : Measurable (fun z : Draws m × unitInterval => G (y,z.1) z.2) :=
    hG.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact sampler_average P i m (a y) hη (hx y) hζ (fun z u => G (y,z) u)
    hm (fun z => hg (y,z)) g hgm hgu
end FreeOrder.Upper.Clock
end
