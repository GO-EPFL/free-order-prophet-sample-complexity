import FreeOrder.FullInfo.PriceCap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Finite rational tests for the direct load bound. -/
noncomputable section
open MeasureTheory Set Filter Real
open Cert Cert.Path Cert.RealBridge
open scoped Topology
namespace FreeOrder.FullInfo

def seriesPrice (n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range n, x^(i+1) / ((i:ℝ)+1)

theorem series_cap {x K : ℝ} (n : ℕ) (hx : 0 ≤ x) (h : K ≤ seriesPrice n x) :
    1-v K ≤ x := by
  rcases le_or_gt 1 x with h₁|h₁
  · exact (sub_le_self _ (vp K).le).trans h₁
  have ht := Real.hasSum_pow_div_log_of_abs_lt_one (show |x| < 1 by rwa [abs_of_nonneg hx])
  have hs : seriesPrice n x ≤ -Real.log (1-x) := by
    refine ge_of_tendsto ht.tendsto_sum_nat ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      (fun _ _ _ => div_nonneg (pow_nonneg hx _) (by positivity))
  have he := Real.exp_le_exp.mpr (show Real.log (1-x) ≤ -K by linarith only [h,hs])
  rw [Real.exp_log (sub_pos.mpr h₁)] at he
  exact sub_le_comm.mp he

theorem load_of_series (p : Profile) {α : ℝ} (ha : Params α) (n : ℕ)
    (h : ∀ x ∈ Icc 0 p.μ, p.K α x ≤ seriesPrice n (1999/2000*x)) :
    IntegrableOn (p.rate α) (Ioi 0) ∧ p.Load α ≤ 1-p.a/2000 := by
  apply load_of_price_cap p ha
  intro x hx
  refine (series_cap n (by have := hx.1; positivity) (h x hx)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [p.au]) hx.1

end FreeOrder.FullInfo
end
