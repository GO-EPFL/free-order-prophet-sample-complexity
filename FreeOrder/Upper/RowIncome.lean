import FreeOrder.Upper.MainBellman

/-! The Bellman residual for one label is integrable as a difference
of payments, stopped continuation and the pooled excess. This avoids
separate integrability assumptions on the expanded correction terms. -/
noncomputable section
open MeasureTheory Set Finset
namespace FreeOrder.Upper.Main
variable {I : Type*} [Fintype I] [DecidableEq I]

def rowIncome (c : I → ℝ) (d pay h : I → ℝ → ℝ) (v : ℝ → ℝ) (i : I) (t : ℝ) :=
  omitOne c d i t * (pay i t - d i t * v t) - alive c d t * h i t

theorem row_integrable (c : I → ℝ) (d pay h : I → ℝ → ℝ) (v : ℝ → ℝ)
    (hd : ∀ i, IntervalIntegrable (d i) volume 0 1)
    (hp : ∀ i, IntervalIntegrable (pay i) volume 0 1)
    (hh : ∀ i, IntervalIntegrable (h i) volume 0 1)
    (hv : ContinuousOn v (uIcc (0:ℝ) 1)) (i : I) :
    IntervalIntegrable (rowIncome c d pay h v i) volume 0 1 :=
  (((hp i).sub ((hd i).mul_continuousOn hv)).continuousOn_mul
    (ac_survival c d hd (univ.erase i)).continuousOn).sub
      ((hh i).continuousOn_mul (ac_survival c d hd univ).continuousOn)

theorem correction_rows (c r : I → ℝ) (d pay ρ U h : I → ℝ → ℝ) (v : ℝ → ℝ)
    (hd : ∀ i, IntervalIntegrable (d i) volume 0 1)
    (hp : ∀ i, IntervalIntegrable (pay i) volume 0 1)
    (hh : ∀ i, IntervalIntegrable (h i) volume 0 1)
    (hv : ContinuousOn v (uIcc (0:ℝ) 1))
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, pay i t - d i t * v t = (1-r i) * ρ i t * U i t) :
    (∫ t in (0:ℝ)..1, correction c r d ρ U h t) =
      ∑ i, ∫ t in (0:ℝ)..1, rowIncome c d pay h v i t := by
  rw [← intervalIntegral.integral_finsetSum (fun i _ => row_integrable c d pay h v hd hp hh hv i)]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne volume (1:ℝ)] with t ht hmem
  have hi : t ∈ Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using hmem
  have hio : t ∈ Ioo (0:ℝ) 1 := ⟨hi.1,lt_of_le_of_ne hi.2 ht⟩
  rw [correction_eq c r d pay ρ U h t _ (he t hio)]
  simp only [rowIncome,income,Finset.sum_sub_distrib,mul_sub,← mul_assoc,
    ← Finset.sum_mul,← Finset.mul_sum]

theorem row_comparison {u q x y v r ρ p h U A W L M E : ℝ}
    (hact : x - y*v = (1-r)*ρ*U)
    (hL : h-U = L) (hL0 : 0 ≤ L)
    (hM : u*(1-r)*ρ ≤ M)
    (hfirst : |(u*(1-r)*ρ-q)-A| * |h| ≤ E)
    (hsecond : |A| * |h-W| ≤ p) :
    A*W - E - p - M*L ≤ u*(x-y*v) - q*h := by
  have h1 := (neg_le_abs ((u*(1-r)*ρ-q-A)*h))
  rw [abs_mul] at h1
  have h2 := neg_le_abs (A*(h-W))
  rw [abs_mul] at h2
  rw [hact,show U = h-L by linarith only [hL]]
  linarith only [h1,h2,hfirst,hsecond,mul_le_mul_of_nonneg_right hM hL0]

end FreeOrder.Upper.Main
end
