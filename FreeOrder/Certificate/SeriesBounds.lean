import FreeOrder.Certificate.RealBasics

noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

variable {x : ℝ}

/-- No series remainders are needed for these exponential comparisons. -/
theorem convex₁ (hx : 0 ≤ x) : 0 ≤ (x-1)*exp x+1 := by
  apply rayPos (f:=fun t => (t-1)*exp t+1) _ _ hx
  · norm_num
  intro t ht
  refine ⟨_,((((hasDerivAt_id' t).sub_const 1).mul (hasDerivAt_exp t)).add_const 1),?_⟩
  linarith only [mul_nonneg ht (exp_pos t).le]

theorem convex₂ (hx : 0 ≤ x) : 0 ≤ (x-2)*exp x+x+2 := by
  apply rayPos (f:=fun t => (t-2)*exp t+t+2) _ _ hx
  · norm_num
  intro t ht
  refine ⟨_,((((hasDerivAt_id' t).sub_const 2).mul (hasDerivAt_exp t)).add
    (hasDerivAt_id' t)).add_const 2,?_⟩
  linarith only [convex₁ ht]

theorem convex₃ (hx : 0 ≤ x) : 0 ≤ (2*x-6)*exp x+x^2+4*x+6 := by
  apply rayPos (f:=fun t => (2*t-6)*exp t+t^2+4*t+6) _ _ hx
  · norm_num
  intro t ht
  have hi := hasDerivAt_id' t
  refine ⟨_,((((((hi.const_mul 2).sub_const 6).mul (hasDerivAt_exp t)).add
      (hi.pow 2)).add (hi.const_mul 4)).add_const 6),?_⟩
  norm_num
  linarith only [convex₂ ht]

theorem convex₄ (hx : 0 ≤ x) : 0 ≤ (x^2-2*x+2)*exp x-2 := by
  apply rayPos (f:=fun t => (t^2-2*t+2)*exp t-2) _ _ hx
  · norm_num
  intro t _
  have hi := hasDerivAt_id' t
  refine ⟨_,(((((hi.pow 2).sub (hi.const_mul 2)).add_const 2).mul
    (hasDerivAt_exp t)).sub_const 2),?_⟩
  norm_num
  linarith only [mul_nonneg (sq_nonneg t) (exp_pos t).le]

theorem convex₅ (hx : 0 ≤ x) : 0 ≤ (x^2-4*x+6)*exp x-2*x-6 := by
  apply rayPos (f:=fun t => (t^2-4*t+6)*exp t-2*t-6) _ _ hx
  · norm_num
  intro t ht
  have hi := hasDerivAt_id' t
  refine ⟨_,((((((hi.pow 2).sub (hi.const_mul 4)).add_const 6).mul
    (hasDerivAt_exp t)).sub (hi.const_mul 2)).sub_const 6),?_⟩
  norm_num
  linarith only [convex₄ ht]

def phi (x : ℝ) := if x = 0 then 1/2 else (exp x-1-x)/x/x
def grad (x : ℝ) := if x = 0 then 1/6 else (1+(x-2)*phi x)/x

theorem phiZero : phi 0 = 1/2 := by simp [phi]
theorem gradZero : grad 0 = 1/6 := by simp [grad]
theorem phiEq (α : ℝ) (U : ℝ → ℝ) : φ (clk α U) = phi := by
  ext t
  simp [φ,expP,clk,v,exp_neg,phi]

theorem gradEq (α : ℝ) (U : ℝ → ℝ) : dφ (clk α U) = grad := by
  ext t
  rw [dφ,phiEq,grad]

theorem phiLower (hx : 0 ≤ x) : 1/2+x/6+x^2/24 ≤ phi x := by
  rcases hx.eq_or_lt with h|h
  · subst x; rw [phiZero]; norm_num
  rw [phi,if_neg h.ne',le_div_iff₀ h,le_div_iff₀ h]
  linarith only [expLow hx]

theorem phiFloor (hx : 0 ≤ x) : 1/2 ≤ phi x :=
  le_trans (by linarith only [hx,sq_nonneg x]) (phiLower hx)

theorem phiHigh (hx : 0 ≤ x) : (1-x/3)*phi x ≤ 1/2 := by
  rcases hx.eq_or_lt with h|h
  · subst x; rw [phiZero]; norm_num
  rw [phi,if_neg h.ne',← mul_div_assoc,← mul_div_assoc,div_le_iff₀ h,div_le_iff₀ h]
  linarith only [convex₃ hx]

theorem gradLower (hx : 0 ≤ x) : (1/3)*phi x ≤ grad x := by
  rcases hx.eq_or_lt with h|h
  · subst x; rw [phiZero,gradZero];norm_num
  rw [grad,if_neg h.ne',le_div_iff₀ h]
  linarith only [phiHigh hx]

theorem gradUpper (hx : 0 ≤ x) : grad x ≤ (1/3+x)*phi x := by
  rcases hx.eq_or_lt with h|h
  · subst x; rw [phiZero,gradZero];norm_num
  rw [grad,if_neg h.ne',div_le_iff₀ h]
  have hl : 1/2+x/6 ≤ phi x := by linarith only [phiLower hx,sq_nonneg x]
  have hh : 0 ≤ 2-2*x/3+x^2 := by linarith only [sq_nonneg (x-1/3)]
  linarith only [mul_le_mul_of_nonneg_left hl hh,sq_nonneg x,pow_nonneg hx 3]

theorem phiDeriv (hx : 0 < x) : HasDerivAt phi (grad x) x := by
  have hi := hasDerivAt_id' x
  have h := (((((hasDerivAt_exp x).sub_const 1).sub hi).div hi hx.ne').div hi hx.ne')
  have he : grad x = (((exp x-1)*x-(exp x-1-x)*1)/x^2*x-((exp x-1-x)/x)*1)/x^2 := by
    rw [grad,if_neg hx.ne',phi,if_neg hx.ne']
    field_simp
    ring
  rw [he]
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with t ht
  exact if_neg (show 0 < t from ht).ne'

theorem gradDeriv (hx : 0 < x) : ∃ u, HasDerivAt grad u x ∧ 0 ≤ u := by
  have hi := hasDerivAt_id' x
  have hd := (((hi.sub_const 2).mul (phiDeriv hx)).const_add 1).div hi hx.ne'
  refine ⟨_,hd.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds hx] with t ht
    exact if_neg (show 0 < t from ht).ne'
  · simp only [Pi.mul_apply,one_mul,mul_one,grad,if_neg hx.ne',phi]
    field_simp
    linarith only [convex₅ hx.le]

theorem phiCont : ContinuousOn phi (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with he|he
  · subst t
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min 1 ε,lt_min zero_lt_one hε,?_⟩
    intro x hx hh
    have hn : 0 ≤ x := hx
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hn,lt_min_iff] at hh
    have hl := phiFloor hn
    have h : phi x ≤ 1 := by
      linarith only [phiHigh hn,mul_le_mul_of_nonneg_right hh.1.le
        (show 0 ≤ phi x by linarith only [hl])]
    rw [Real.dist_eq,phiZero,abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [phiHigh hn,mul_le_mul_of_nonneg_left h hn,hh.2,hn]
  · exact (phiDeriv he).continuousAt.continuousWithinAt

theorem gradIncr : Increasing grad := by
  intro x y hx hxy
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [gradZero]
    linarith only [gradLower hxy,phiFloor hxy]
  exact intervalRise hxy (fun _ ht => gradDeriv (h.trans_le ht.1))

theorem phiIncr : Increasing phi := by
  intro x y hx hxy
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [phiZero]
    exact phiFloor hxy
  apply intervalRise hxy
  intro t ht
  have ht' := h.trans_le ht.1
  exact ⟨_,phiDeriv ht',by linarith only [gradLower ht'.le,phiFloor ht'.le]⟩

theorem phiSecant : Secant phi grad := secant phiCont (fun _ ht => phiDeriv ht)

theorem lengthBounds (α : ℝ) (U : ℝ → ℝ) (hx : 0 ≤ x) :
    x+x^2/3+x^3/12 ≤ 2*ell (clk α U) x ∧
    ell (clk α U) x ≤ x/2+x*ell (clk α U) x/3 := by
  unfold ell
  rw [phiEq]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left (phiLower hx) hx],
    by linarith only [mul_le_mul_of_nonneg_left (phiHigh hx) hx]⟩

end Cert.RealBridge
