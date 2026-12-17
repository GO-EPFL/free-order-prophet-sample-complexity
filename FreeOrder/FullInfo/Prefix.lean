import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The weighted scheduling step in Appendix A

The functions 'cost' and 'budget' are indexed in decreasing order of
the separating linear functional.  The comparison is valid for arbitrary
task lengths.  It does not invoke a numerical optimizer.
-/

open Finset

namespace FreeOrder.FullInfo

theorem weighted_prefix_bound (n : ℕ) (cost budget weight : ℕ → ℝ)
    (hprefix : ∀ k ≤ n, ∑ i ∈ range k, cost i ≤ ∑ i ∈ range k, budget i)
    (nonneg : ∀ i < n, 0 ≤ weight i)
    (sorted : ∀ i, i + 1 < n → weight (i + 1) ≤ weight i) :
    ∑ i ∈ range n, weight i * cost i ≤ ∑ i ∈ range n, weight i * budget i := by
  by_cases hn : n = 0
  · simp [hn]
  have a := Finset.sum_range_by_parts weight cost n
  have b := Finset.sum_range_by_parts weight budget n
  simp only [smul_eq_mul] at a b
  rw [a, b]
  refine sub_le_sub
    (mul_le_mul_of_nonneg_left (hprefix n le_rfl) (nonneg _ (by omega))) ?_
  refine Finset.sum_le_sum ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonpos_left (hprefix (i+1) (by omega))
    (sub_nonpos.mpr (sorted i (by omega)))

/-- If each consecutive interval has a quoted cumulative price, the subset
condition on budgets implies the separating weights cannot witness a deficit. -/
theorem no_strict_separator (n : ℕ) (mass budget weight price : ℕ → ℝ)
    (zero : price 0 = 0)
    (cover : ∀ k ≤ n, price k ≤ ∑ i ∈ range k, budget i)
    (nonneg : ∀ i < n, 0 ≤ weight i)
    (sorted : ∀ i, i + 1 < n → weight (i + 1) ≤ weight i)
    (increments : ∀ i < n, mass i = price (i+1) - price i) :
    ¬ (∑ i ∈ range n, weight i * budget i < ∑ i ∈ range n, weight i * mass i) := by
  apply not_lt.mpr
  refine weighted_prefix_bound n mass budget weight ?_ nonneg sorted
  intro k hk
  refine le_trans (le_of_eq ?_) (cover k hk)
  calc
    ∑ i ∈ range k, mass i = ∑ i ∈ range k, (price (i+1) - price i) := by
      exact Finset.sum_congr rfl fun i hi => increments i ((Finset.mem_range.mp hi).trans_le hk)
    _ = price k := by rw [Finset.sum_range_sub, zero, sub_zero]

end FreeOrder.FullInfo
