import FreeOrder.Upper.PilotChoice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Duration as sensitivity to the time payment. Along a competing
trajectory, the original clock has derivative 1 plus the change in
payment divided by the original generator. This gives an exact
finite-difference identity before taking a derivative. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace FreeOrder.Upper.Pooling
variable {N v : ℝ → ℝ} {b c t : ℝ}

def response (N : ℝ → ℝ) (b c : ℝ) :=
  ∫ t in Ioc (0:ℝ) 1, 1 / comparisonRate N b (threshold N c t)

lemma clock_difference (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hb : 0 < b) (hc : 0 < c) :
    elapsedTime (comparisonRate N b) (threshold N c 1) = 1 + (c-b)*response N b c := by
  obtain ⟨hv,_,h0,_,hd⟩ := threshold_flow hN hn hc
  let g := comparisonRate N b
  let f := fun t => 1 / g (threshold N c t)
  have hgp (x : ℝ) : 0 < g x := hb.trans_le (rate_lower hn b _)
  have hg : Continuous g := rate_continuous hN b
  have hf : Continuous f := continuous_const.div (hg.comp hv) (fun _ => (hgp _).ne')
  have hder (t : ℝ) (_ : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => elapsedTime g (threshold N c t)) (1+(c-b)*f t) t := by
    have h := (elapsed_derivative hg hgp _).comp _ (hd t)
    have he : comparisonRate N c (threshold N c t) = g (threshold N c t) + (c-b) := by
      unfold g comparisonRate
      ring
    rw [he,mul_add,one_div_mul_cancel (hgp _).ne',mul_comm (1 / g _)] at h
    exact h
  have hC : Continuous (fun t => 1+(c-b)*f t) :=
    continuous_const.add (continuous_const.mul hf)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    ((DualClock.clock_continuous hg hgp).comp hv).continuousOn hder
    (hC.intervalIntegrable 0 1)
  simp only [Function.comp_apply,h0,DualClock.clock_zero,sub_zero] at h
  rw [intervalIntegral.integral_of_le zero_le_one,integral_add (integrable_const _)
    (hf.integrableOn_Ioc.const_mul _),integral_const_mul,setIntegral_const,
    Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,smul_eq_mul,one_mul] at h
  exact h.symm

lemma response_continuous (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hb : 0 < b) : ContinuousAt (response N b) b := by
  let g := comparisonRate N b
  have hg : Continuous g := rate_continuous hN b
  have hgp (x : ℝ) : 0 < g x := hb.trans_le (rate_lower hn b _)
  apply continuousAt_of_dominated (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (F := fun c t => 1 / g (threshold N c t)) (bound:=fun _ => 1/b)
  · filter_upwards [lt_mem_nhds hb] with c hc
    have h : Continuous (fun t => 1 / g (threshold N c t)) :=
      continuous_const.div (hg.comp (threshold_flow hN hn hc).1) (fun _ => (hgp _).ne')
    exact h.aestronglyMeasurable
  · filter_upwards with c
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr (hgp _))]
    exact one_div_le_one_div_of_le hb (rate_lower hn b _)
  · exact integrable_const _
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hcont : ContinuousAt (fun c => threshold N c u) b := by
    apply ContinuousWithinAt.continuousAt _ (lt_mem_nhds hb)
    have hl : LipschitzOnWith 1 (fun c => threshold N c u) (Ioi 0) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro c hc d hd
      simp only [Real.dist_eq,NNReal.coe_one,one_mul]
      exact (threshold_lipschitz hN hn hc hd (Ioc_subset_Icc_self hu)).trans
        (mul_le_of_le_one_right (abs_nonneg _) hu.2)
    exact hl.continuousOn _ hb
  exact continuousAt_const.div (hg.continuousAt.comp hcont) (hgp _).ne'

lemma payment_shift_derivative (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hb : 0 < b) :
    HasDerivAt (fun c => 1 + (c-b)*response N b c) (response N b b) b := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hc := (response_continuous hN hn hb).tendsto
  have ht : Tendsto (fun t => b+t) (𝓝[≠] (0:ℝ)) (𝓝 b) := by
    simpa only [add_zero,id_eq] using
      (tendsto_const_nhds (x:=b)).add (tendsto_nhds_of_tendsto_nhdsWithin
        (by exact tendsto_id : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ))))
  apply (hc.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hne : t ≠ 0 := ht'
  simp only [Function.comp_apply,add_sub_cancel_left,sub_self,zero_mul,add_zero,
    smul_eq_mul,inv_mul_cancel_left₀ hne]

theorem threshold_derivative (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hb : 0 < b) :
    HasDerivAt (fun c => threshold N c 1)
      (comparisonRate N b (threshold N b 1) * response N b b) b := by
  obtain ⟨_,_,_,he,hd⟩ := threshold_flow hN hn hb
  let u := fun c => 1+(c-b)*response N b c
  have hu : u b = 1 := by simp [u]
  have h := (hd (u b)).comp b (payment_shift_derivative hN hn hb)
  rw [hu] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hb] with c hc
  apply (DualClock.clock_strict (rate_continuous hN b)
    (fun x => hb.trans_le (rate_lower hn b x))).injective
  simp only [Function.comp_apply,he,clock_difference hN hn hb hc,u]

end FreeOrder.Upper.Pooling
end
