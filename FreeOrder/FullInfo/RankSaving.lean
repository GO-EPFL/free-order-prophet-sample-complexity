import FreeOrder.FullInfo.QuadraticCap

/-! A rank-dependent improvement to the quadratic bound. At any rank
r, the second moment loses at least b(r) times the unspent winning
probability. The product need not vanish on a concentrated profile. -/
noncomputable section
open MeasureTheory Set Filter Real
open Cert Cert.Path Cert.RealBridge
open scoped Topology
namespace FreeOrder.FullInfo
variable (p : Profile) {α r c d : ℝ}

def saving (p : Profile) (r t : ℝ) := p.b r * (p.m (max t r)-p.m r)

lemma saving_start (hr : 0 ≤ r) : Tendsto (saving p r) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (saving p r) :=
    continuous_const.mul ((p.cm.comp (continuous_id.max continuous_const)).sub continuous_const)
  have hz : saving p r 0 = 0 := by rw [saving,max_eq_right hr,sub_self,mul_zero]
  simpa only [hz] using (hc.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto

lemma saving_end (r : ℝ) : Tendsto (saving p r) atTop (𝓝 (p.b r*(p.μ-p.m r))) := by
  refine ((p.mLimit.sub_const (p.m r)).const_mul (p.b r)).congr' ?_
  filter_upwards [eventually_ge_atTop r] with t ht
  rw [saving,max_eq_left ht]

lemma saving_deriv (hr : 0 ≤ r) {t : ℝ} (ht : 0 < t) (hne : t ≠ r) :
    ∃ q, HasDerivAt (saving p r) q t ∧ q ≤ v t*p.l t*p.b t := by
  rcases hne.lt_or_gt with h|h
  · refine ⟨0,(hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_,
      mul_nonneg (mul_pos (vp t) (p.lp t ht.le)).le (p.bn ht.le)⟩
    filter_upwards [gt_mem_nhds h] with x hx
    simp only [saving,max_eq_right (le_of_lt hx),sub_self,mul_zero]
  · refine ⟨_,(((p.dm t).sub_const (p.m r)).const_mul (p.b r)).congr_of_eventuallyEq ?_,?_⟩
    · filter_upwards [lt_mem_nhds h] with x hx
      simp only [saving,max_eq_left (le_of_lt hx)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (p.bStrict.monotoneOn hr ht.le h.le)
      (mul_pos (vp t) (p.lp t ht.le)).le

theorem load_of_quadratic_at (ha : Params α) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (h : ∀ x ∈ Icc 0 p.μ, 1-v (p.K α x) ≤ c*x + d*x^2) :
    IntegrableOn (p.rate α) (Ioi 0) ∧
      p.Load α ≤ c + d*((p.a+p.μ^2)/2-p.b r*(p.μ-p.m r)) := by
  let g := fun t => c*residualMass p t + d*(secondMass p t - saving p r t)
  have h₀ : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((residual_start p).const_mul c).add
      (((second_start p).sub (saving_start p hr)).const_mul d)
  have h₁ : Tendsto g atTop (𝓝 (c*(1-p.μ)+d*((p.a-p.μ^2)/2-p.b r*(p.μ-p.m r)))) :=
    ((residual_end p).const_mul c).add (((second_end p).sub (saving_end p r)).const_mul d)
  have hsave : Continuous (saving p r) :=
    continuous_const.mul ((p.cm.comp (continuous_id.max continuous_const)).sub continuous_const)
  have hc : ContinuousOn g (Ioi 0) := by
    have hs : ContinuousOn (secondMass p) (Ioi 0) := fun t ht =>
      (second_deriv p ht).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul (residual_continuous p)).add
      (continuousOn_const.mul (hs.sub hsave.continuousOn))
  have hd' (t : ℝ) (ht : 0 < t) (hne : t ∉ [r]) : ∃ e, HasDerivAt g e t ∧ p.rate α t ≤ e := by
    obtain ⟨q,hq,hu⟩ := saving_deriv p hr ht (by simpa using hne)
    refine ⟨_,((residual_deriv p ht).const_mul c).add (((second_deriv p ht).sub hq).const_mul d),?_⟩
    have hn := div_nonneg (mul_pos (vp (p.h t)) (p.lp t ht.le)).le (sq_nonneg (p.prob t))
    have hv := mul_le_mul_of_nonneg_left (h _ ⟨p.bn ht.le,(p.bu ht.le).le⟩) hn
    unfold Profile.rate
    linarith only [hv,mul_le_mul_of_nonneg_left hu hd]
  have hi := Cert.Path.integrate [r] (p.rateC ha) (fun _ ht => p.rateN ha ht)
    hc hd' h₀ (u:=g) (Filter.Eventually.of_forall (fun _ => le_rfl)) h₁
  refine ⟨hi.1,?_⟩
  rw [Profile.Load,Profile.terminal]
  linarith only [hi.2,h _ (right_mem_Icc.mpr p.μp.le)]
end FreeOrder.FullInfo
end
