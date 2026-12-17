import FreeOrder.Certificate.Hyperbolic

noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

def G (u : ℝ) := if u = 0 then 0 else (1+u)*log (1+u)/u-1

def aux (u : ℝ) := if u = 0 then 1/2 else (u-log (1+u))/u^2

variable {u : ℝ}

theorem logDeriv (hu : 0 ≤ u) : HasDerivAt (fun t => log (1+t)) (1/(1+u)) u := by
  have h := ((hasDerivAt_id' u).const_add 1).log (by positivity)
  exact h

theorem logLow (hu : 0 ≤ u) : u ≤ (1+u)*log (1+u) := by
  have hp : 0 < 1+u := by positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv,← one_div] at h
  have he := (le_div_iff₀ hp).mp (show -log (1+u)+1 ≤ 1/(1+u) by linarith only [h])
  linarith only [he]

theorem logHigh (hu : 0 ≤ u) : (1+u)*log (1+u) ≤ u+u^2/2 := by
  have h : 0 ≤ (fun t => t+t^2/2-(1+t)*log (1+t)) u := by
    apply rayPos _ _ hu
    · norm_num
    intro t ht
    have hi := hasDerivAt_id' t
    refine ⟨_,(hi.add ((hi.pow 2).div_const 2)).sub
      ((hi.const_add 1).mul (logDeriv ht)),?_⟩
    have h₀ : 0 < 1+t := by positivity
    norm_num
    rw [mul_inv_cancel₀ h₀.ne']
    linarith only [log_le_sub_one_of_pos h₀]
  linarith only [h]

theorem logQuad (hu : 0 ≤ u) : u-log (1+u) ≤ u^2/2 := by
  have h : 0 ≤ (fun t => t^2/2-t+log (1+t)) u := by
    apply rayPos _ _ hu
    · norm_num
    intro t ht
    have hi := hasDerivAt_id' t
    refine ⟨_,((((hi.pow 2).div_const 2).sub hi).add (logDeriv ht)),?_⟩
    have h₀ : 0 < 1+t := by positivity
    norm_num
    field_simp
    linarith only [sq_nonneg t]
  linarith only [h]

theorem grange (hu : 0 ≤ u) : 0 ≤ G u ∧ G u ≤ (1/2)*u := by
  rcases hu.eq_or_lt with h|h
  · subst u; norm_num [G]
  rw [G,if_neg h.ne']
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ h).mpr (by linarith only [logLow hu])),
    (sub_le_iff_le_add).mpr ((div_le_iff₀ h).mpr (by linarith only [logHigh hu]))⟩

theorem arange (hu : 0 ≤ u) : (1/2)*(1/(1+u)) ≤ aux u ∧ aux u ≤ 1/2 := by
  rcases hu.eq_or_lt with h|h
  · subst u; norm_num [aux]
  have h₀ : 0 < 1+u := by positivity
  rw [aux,if_neg h.ne',← mul_div_assoc]
  exact ⟨(div_le_div_iff₀ h₀ (by positivity)).mpr (by linarith only [logHigh hu]),
    (div_le_iff₀ (by positivity)).mpr (by linarith only [logQuad hu])⟩

theorem Gderiv (hu : 0 < u) : HasDerivAt G (aux u) u := by
  have hi := hasDerivAt_id' u
  have hd := ((((hi.const_add 1).mul (logDeriv hu.le)).div hi hu.ne').sub_const 1)
  have he : aux u = ((1*log (1+u)+(1+u)*(1/(1+u)))*u-((1+u)*log (1+u))*1)/u^2 := by
    rw [aux,if_neg hu.ne']
    have hh : 0 < 1+u := by positivity
    field_simp
    ring
  rw [he]
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with t ht
  exact if_neg (show 0 < t from ht).ne'

theorem Gcont : ContinuousOn G (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with h|h
  · subst t
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro x hx hh
    have hn : 0 ≤ x := hx
    obtain ⟨hl,hu⟩ := grange hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hn] at hh
    rw [Real.dist_eq,show G 0 = 0 by simp [G],sub_zero,abs_of_nonneg hl]
    linarith only [hu,hh,hn]
  · exact (Gderiv h).continuousAt.continuousWithinAt

theorem Gincr : Increasing G := by
  intro x y hx hxy
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [show G 0 = 0 by simp [G]]
    exact (grange hxy).1
  apply intervalRise hxy
  intro t ht
  have hh := h.trans_le ht.1
  exact ⟨aux t,Gderiv hh,le_trans (by positivity) (arange hh.le).1⟩

end Cert.RealBridge
