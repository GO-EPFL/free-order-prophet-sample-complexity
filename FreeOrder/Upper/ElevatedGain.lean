import FreeOrder.Upper.CompactAdjustment

/-! Joint continuity of the two gains under a small elevation of the
reference threshold. Elevation scales the reference path exactly. -/
noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology
namespace FreeOrder.Upper.Pooling
variable {η : ℝ} {z : ProfileScale × ProfileScale}

def crossBase (η : ℝ) (z : ProfileScale × ProfileScale) :=
  ∫ t in Icc η 1, observed z.1 t * (integratedTail z.1 t +
    2/5*(integratedTail z.2 t-meanHazard z.2.1.val z.2.2 η))
def crossProjection (η : ℝ) (z : ProfileScale × ProfileScale) :=
  ∫ t in Icc η 1, observed z.1 t *
    adjustment (prefixLaw η) (prefixWeight η) referenceSurvival (observed z.2) t

lemma cross_integral_continuous {F G : ProfileScale → ℝ → ℝ}
    (hF : RegularPrefix η F) (hG : RegularPrefix η G)
    (hz : 0 < z.1.2) (hw : 0 < z.2.2) :
    ContinuousAt (fun w : ProfileScale × ProfileScale => ∫ t in Icc η 1, F w.1 t * G w.2 t) z := by
  obtain ⟨M,hM,h₁⟩ := hF.bounded (z.1.2/2) (half_pos hz)
  obtain ⟨N,hN,h₂⟩ := hG.bounded (z.2.2/2) (half_pos hw)
  have hu : ∀ᶠ w in 𝓝 z, z.1.2/2 < w.1.2 ∧ z.2.2/2 < w.2.2 :=
    ((continuous_snd.comp continuous_fst).continuousAt.eventually (lt_mem_nhds (half_lt_self hz))).and
      ((continuous_snd.comp continuous_snd).continuousAt.eventually (lt_mem_nhds (half_lt_self hw)))
  apply continuousAt_of_dominated (bound:=fun _ => M*N)
  · filter_upwards [hu] with w h
    exact ((hF.time w.1 ((half_pos hz).trans h.1)).mul
      (hG.time w.2 ((half_pos hw).trans h.2))).aestronglyMeasurable measurableSet_Icc
  · filter_upwards [hu] with w h
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (h₁ _ h.1.le t ht) (h₂ _ h.2.le t ht) (abs_nonneg _) hM
  · exact integrable_const _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ((hF.level z.1 hz t ht).comp continuousAt_fst).mul
    ((hG.level z.2 hw t ht).comp continuousAt_snd)

theorem cross_base_continuous (hη : η ∈ Ioo (0:ℝ) 1) (hz : 0 < z.1.2) (hw : 0 < z.2.2) :
    ContinuousAt (crossBase η) z := by
  let C := fun w : ProfileScale × ProfileScale =>
    (∫ t in Icc η 1, observed w.1 t * integratedTail w.1 t) +
    2/5 * ((∫ t in Icc η 1, observed w.1 t * integratedTail w.2 t) -
      meanHazard w.2.1.val w.2.2 η * (∫ t in Icc η 1, observed w.1 t))
  have hF := RegularPrefix.observe hη.1
  have hG := RegularPrefix.hazard (Ioo_subset_Ioc_self hη)
  have hmean : ContinuousAt (fun y : ProfileScale => meanHazard y.1.val y.2 η) z.2 :=
    (hG.integral hw).div_const _
  have hc : ContinuousAt C z :=
    (((hF.prod hG).integral hz).comp continuousAt_fst).add
      (continuousAt_const.mul ((cross_integral_continuous hF hG hz hw).sub
        ((hmean.comp continuousAt_snd).mul ((hF.integral hz).comp continuousAt_fst))))
  apply hc.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hz),
    (continuous_snd.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hw)] with y hy hy'
  have hf := hF.time _ hy
  have hi : IntegrableOn (fun t => observed y.1 t * integratedTail y.1 t) (Icc η 1) :=
    (hf.mul (hG.time _ hy)).integrableOn_Icc
  have hj : IntegrableOn (fun t => observed y.1 t * integratedTail y.2 t) (Icc η 1) :=
    (hf.mul (hG.time _ hy')).integrableOn_Icc
  have hk : IntegrableOn (observed y.1) (Icc η 1) := hf.integrableOn_Icc
  unfold C crossBase
  rw [← integral_const_mul (meanHazard _ _ _),← integral_sub hj (hk.const_mul _),
    ← integral_const_mul,← integral_add hi ((hj.sub' (hk.const_mul _)).const_mul _)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  ring

theorem cross_projection_continuous (hη : η ∈ Ioo (0:ℝ) 1) (hz : 0 < z.1.2) (hw : 0 < z.2.2) :
    ContinuousAt (crossProjection η) z := by
  let μ := prefixLaw η
  let w := prefixWeight η
  let q := referenceSurvival
  let C := fun y : ProfileScale × ProfileScale =>
    (∫ t in Icc η 1, observed y.1 t * (observed y.2 t * w t)) -
    intercept μ w q (observed y.2)*(∫ t in Icc η 1, observed y.1 t * w t) -
    FreeOrder.Upper.slope μ w q (observed y.2)*(∫ t in Icc η 1, q t * (observed y.1 t * w t))
  have hobs := RegularPrefix.observe hη.1
  have hwt : RegularPrefix η (fun _ => w) :=
    RegularPrefix.const (continuous_id.sub continuous_const)
  have hq : RegularPrefix η (fun _ => q) := RegularPrefix.const reference_survival_continuous
  have h₂ := (hobs.prod hwt).integral hw
  have h₃ := (hq.prod (hobs.prod hwt)).integral hw
  have hA : ContinuousAt (fun y => intercept μ w q (observed y)) z.2 :=
    ((h₂.mul continuousAt_const).sub (h₃.mul continuousAt_const)).div_const _
  have hD : ContinuousAt (fun y => FreeOrder.Upper.slope μ w q (observed y)) z.2 :=
    ((continuousAt_const.mul h₃).sub (continuousAt_const.mul h₂)).div_const _
  have hc : ContinuousAt C z :=
    ((cross_integral_continuous hobs (hobs.prod hwt) hz hw).sub ((hA.comp continuousAt_snd).mul
      (((hobs.prod hwt).integral hz).comp continuousAt_fst))).sub
      ((hD.comp continuousAt_snd).mul (((hq.prod (hobs.prod hwt)).integral hz).comp continuousAt_fst))
  apply hc.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hz),
    (continuous_snd.comp continuous_snd).continuousAt.eventually (lt_mem_nhds hw)] with y hy hy'
  have h₁ : IntegrableOn (fun t => observed y.1 t*(observed y.2 t*w t)) (Icc η 1) :=
    ((hobs.time _ hy).mul ((hobs.prod hwt).time _ hy')).integrableOn_Icc
  have hi : IntegrableOn (fun t => observed y.1 t*w t) (Icc η 1) :=
    ((hobs.prod hwt).time _ hy).integrableOn_Icc
  have hj : IntegrableOn (fun t => q t*(observed y.1 t*w t)) (Icc η 1) :=
    ((hq.prod (hobs.prod hwt)).time _ hy).integrableOn_Icc
  unfold C crossProjection
  rw [← integral_const_mul,← integral_const_mul,← integral_sub h₁ (hi.const_mul _),
    ← integral_sub (h₁.sub' (hi.const_mul _)) (hj.const_mul _)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only [adjustment,residual,w,q,μ]
  ring

end FreeOrder.Upper.Pooling
end
