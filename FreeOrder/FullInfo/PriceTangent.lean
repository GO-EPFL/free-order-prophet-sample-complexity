import FreeOrder.FullInfo.PriceSeries

/-! A supporting line of the truncated logarithm gives a rational
certificate between two adjacent mass levels. -/
noncomputable section
open Set
namespace FreeOrder.FullInfo

private theorem monomial_support (n : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    t^(n+1) + ((n:ℝ)+1)*t^n*(x-t) ≤ x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih hx
    have he := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (pow_nonneg ht n))
      (sq_nonneg (x-t))
    push_cast
    simp only [pow_succ] at h ⊢
    linarith only [h,he]

theorem series_tangent (n : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    seriesPrice n t + (∑ i ∈ Finset.range n, t^i)*(x-t) ≤ seriesPrice n x := by
  unfold seriesPrice
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hi : 0 < (i:ℝ)+1 := by positivity
  rw [le_div_iff₀ hi,add_mul,div_mul_cancel₀ _ hi.ne']
  linarith only [monomial_support i ht hx]

theorem series_chord (n : ℕ) {x y z w t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (he : x = (1-w)*y+w*z) :
    (1-w)*(seriesPrice n t+(∑ i ∈ Finset.range n, t^i)*(y-t)) +
      w*(seriesPrice n t+(∑ i ∈ Finset.range n, t^i)*(z-t)) ≤ seriesPrice n x := by
  refine le_trans (le_of_eq ?_) (series_tangent n ht hx)
  rw [he]
  ring
end FreeOrder.FullInfo
end
