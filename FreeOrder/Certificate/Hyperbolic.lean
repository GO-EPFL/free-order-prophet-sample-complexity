import FreeOrder.Certificate.SeriesBounds

noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

variable (α : ℝ) (U : ℝ → ℝ) {x : ℝ}

theorem ratioLo (hx : 0 ≤ x) : 1/(1+x) ≤ Large.sinc (clk α U) x := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp x) (vp x).le
  rw [vrel] at h
  simp only [Large.sinc,clk]
  rcases hx.eq_or_lt with he|he
  · subst x; norm_num
  rw [if_neg he.ne']
  apply (div_le_div_iff₀ (by positivity) he).mpr
  linarith only [h]

theorem ratioPos (hx : 0 ≤ x) : 0 < Large.sinc (clk α U) x :=
  lt_of_lt_of_le (by positivity) (ratioLo α U hx)

theorem decStart {f : ℝ → ℝ} (h₀ : ∀ y, 0 < y → f y ≤ f 0)
    (hd : ∀ t, 0 < t → ∃ u, HasDerivAt f u t ∧ u ≤ 0) : Decreasing f := by
  intro x y hx hxy
  rcases hx.eq_or_lt with he|he
  · subst x
    rcases hxy.eq_or_lt with h|h
    · exact (congrArg f h).symm.le
    · exact h₀ y h
  apply neg_le_neg_iff.mp
  apply intervalRise (f:=fun t => -f t) hxy
  intro t ht
  obtain ⟨u,h₁,h₂⟩ := hd _ (he.trans_le ht.1)
  exact ⟨-u,h₁.neg,neg_nonneg.mpr h₂⟩

theorem ratioDown : Decreasing (Large.sinc (clk α U)) := by
  apply decStart
  · intro t ht
    simp only [Large.sinc,clk,if_true,if_neg ht.ne']
    exact (div_le_iff₀ ht).mpr (by linarith only [vLower t])
  intro t ht
  have hi := (((vDeriv t).const_sub 1).div (hasDerivAt_id' t) ht.ne')
  refine ⟨_,hi.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds ht] with x hx
    exact if_neg (show 0 < x from hx).ne'
  · apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp t) (vp t).le
    rw [vrel] at h
    linarith only [h]

theorem ratioTh : Decreasing (th (clk α U)) := by
  apply decStart
  · intro x hx
    have h := mul_nonneg (convex₂ hx.le) (vp x).le
    have hh := vrel x
    have hv := vp x
    simp only [th,Large.sinc,clk,if_true,if_neg hx.ne',v0]
    rw [div_le_div_iff₀ (by positivity) (by norm_num),div_mul_eq_mul_div,div_le_iff₀ hx]
    linarith only [h,congrArg (fun t => (x-2)*t) hh]
  intro x hx
  have hv := vp x
  have hi := (hasDerivAt_id' x).mul ((vDeriv x).const_add 1)
  have hd := ((vDeriv x).const_sub 1).div hi (by exact
    (mul_pos hx (add_pos zero_lt_one hv)).ne')
  refine ⟨_,hd.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds hx] with t ht
    simp only [th,Large.sinc,clk,if_neg (show 0 < t from ht).ne',Pi.div_apply,Pi.mul_apply]
    rw [div_div]
  · apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hl : 2*x ≤ exp x-v x := by
      linarith only [expLow hx.le,vUpper hx.le,pow_nonneg hx.le 3,pow_nonneg hx.le 4]
    simp only [Pi.mul_apply]
    linarith only [mul_le_mul_of_nonneg_left hl hv.le,vrel x]

end Cert.RealBridge
