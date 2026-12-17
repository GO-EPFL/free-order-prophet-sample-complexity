import FreeOrder.Upper.ProfileContinuity

/-! Continuity of the two terms in the compactness argument. The projection
coefficients use a fixed invertible Gram matrix and continuous moments. -/
noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology
namespace FreeOrder.Upper.Pooling
variable {η : ℝ} {z : ProfileScale}

lemma profile_gain_eq (hη : η ∈ Ioc (0:ℝ) 1) (hz : 0 < z.2) :
    profileGain z.1.val z.2 η =
      (1+2/5:ℝ) * (∫ t in Icc η 1, observed z t * integratedTail z t) -
      (2/5 * meanHazard z.1.val z.2 η) * (∫ t in Icc η 1, observed z t) := by
  have hf := observed_time z hz hη.1
  have hg := integrated_time z hz hη
  have hi : IntegrableOn (fun t => observed z t * integratedTail z t) (Icc η 1) :=
    (hf.mul hg).integrableOn_Icc
  have hj : IntegrableOn (observed z) (Icc η 1) := hf.integrableOn_Icc
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub (hi.const_mul _) (hj.const_mul _),profileGain]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only [observed,integratedTail]
  ring

theorem profile_gain_continuous (hη : η ∈ Ioc (0:ℝ) 1) (hz : 0 < z.2) :
    ContinuousAt (fun w : ProfileScale => profileGain w.1.val w.2 η) z := by
  have hobs := RegularPrefix.observe hη.1
  have hh := RegularPrefix.hazard hη
  have hmean : ContinuousAt (fun w : ProfileScale => meanHazard w.1.val w.2 η) z :=
    (hh.integral hz).div_const _
  have hc := (continuousAt_const (y:=(1+2/5:ℝ)) |>.mul ((hobs.prod hh).integral hz)).sub
    (((continuousAt_const (y:=(2/5:ℝ))).mul hmean).mul (hobs.integral hz))
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hz)] with w hw
  exact profile_gain_eq hη hw

lemma prefix_gain_eq (hη : η ∈ Ioc (0:ℝ) 1) (hz : 0 < z.2) :
    let μ := prefixLaw η
    let w := prefixWeight η
    let q := referenceSurvival
    let f := observed z
    prefixGain η f = (∫ t, f t * (f t * w t) ∂μ) -
      (intercept μ w q f)*(∫ t, f t*w t ∂μ) -
      (FreeOrder.Upper.slope μ w q f)*(∫ t, q t*(f t*w t) ∂μ) := by
  intro μ w q f
  have hf := observed_time z hz hη.1
  have hw : ContinuousOn w (Icc η 1) := (continuous_id.sub continuous_const).continuousOn
  have hq : ContinuousOn q (Icc η 1) := reference_survival_continuous.continuousOn
  have h₁ : Integrable (fun t => f t * (f t * w t)) μ := (hf.mul (hf.mul hw)).integrableOn_Icc
  have h₂ : Integrable (fun t => f t*w t) μ := (hf.mul hw).integrableOn_Icc
  have h₃ : Integrable (fun t => q t*(f t*w t)) μ := (hq.mul (hf.mul hw)).integrableOn_Icc
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub h₁ (h₂.const_mul _),
    ← integral_sub (h₁.sub' (h₂.const_mul _)) (h₃.const_mul _),prefixGain]
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [adjustment,residual,w,q,μ]
  ring

theorem prefix_gain_continuous (hη : η ∈ Ioo (0:ℝ) 1) (hz : 0 < z.2) :
    ContinuousAt (fun w : ProfileScale => prefixGain η (observed w)) z := by
  let μ := prefixLaw η
  let w := prefixWeight η
  let q := referenceSurvival
  have hobs := RegularPrefix.observe hη.1
  have hw : RegularPrefix η (fun _ => w) :=
    RegularPrefix.const (continuous_id.sub continuous_const)
  have hq : RegularPrefix η (fun _ => q) := RegularPrefix.const reference_survival_continuous
  have h₁ := (hobs.prod (hobs.prod hw)).integral hz
  have h₂ := (hobs.prod hw).integral hz
  have h₃ := (hq.prod (hobs.prod hw)).integral hz
  have hA : ContinuousAt (fun y => intercept μ w q (observed y)) z :=
    ((h₂.mul continuousAt_const).sub (h₃.mul continuousAt_const)).div_const _
  have hD : ContinuousAt (fun y => FreeOrder.Upper.slope μ w q (observed y)) z :=
    ((continuousAt_const.mul h₃).sub (continuousAt_const.mul h₂)).div_const _
  have hc := (h₁.sub (hA.mul h₂)).sub (hD.mul h₃)
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hz)] with y hy
  exact prefix_gain_eq (Ioo_subset_Ioc_self hη) hy

end FreeOrder.Upper.Pooling
end
