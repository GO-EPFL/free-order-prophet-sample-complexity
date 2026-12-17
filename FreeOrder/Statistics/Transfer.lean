import FreeOrder.Statistics.Restriction

/-! The uniform budget is determined by arbitrarily long finite horizons.
The lower bound can use one large horizon for each error. The upper bound
also covers all shorter horizons by simulating deterministic zeros. -/
open FreeOrder.Model
open scoped Classical

namespace FreeOrder.Statistics

theorem uniform_from_large_horizons {n₀ : ℕ} {ε c K : ℝ} (hε : 0 < ε)
    (hK : 0 < K)
    (h : ∀ n ≥ n₀, sampleComplexityAt ε n < ⊤ ∧
      c * horizonScale ε n ≤ ((sampleComplexityAt ε n).toNat : ℝ) ∧
      ((sampleComplexityAt ε n).toNat : ℝ) ≤ K * horizonScale ε n) :
    sampleComplexity ε < ⊤ ∧ c / ε ≤ ((sampleComplexity ε).toNat : ℝ) ∧
    ((sampleComplexity ε).toNat : ℝ) ≤ K / ε := by
  let k := ⌊K/ε⌋₊
  have hupper (n : ℕ) : sampleComplexityAt ε n ≤ (k : ℕ∞) := by
    let m := max n n₀
    obtain ⟨hfinite,_,hub⟩ := h m (le_max_right _ _)
    have hscale : horizonScale ε m ≤ 1/ε := by
      rw [horizonScale,if_neg hε.ne']
      exact min_le_right _ _
    have hb : (sampleComplexityAt ε m).toNat ≤ k := by
      apply Nat.le_floor
      exact hub.trans ((mul_le_mul_of_nonneg_left hscale hK.le).trans_eq (by ring))
    refine le_trans (budget_monotone_in_horizon ε (show n ≤ m from le_max_left _ _)) ?_
    rw [← ENat.coe_toNat hfinite.ne]
    exact_mod_cast hb
  have hu : sampleComplexity ε ≤ (k : ℕ∞) := by
    rw [uniform_budget_eq_supremum]
    exact iSup_le hupper
  have hfin := hu.trans_lt (ENat.coe_lt_top k)
  refine ⟨hfin,?_,?_⟩
  · let m := max ⌈1/ε⌉₊ n₀
    have hm : 1/ε ≤ (m:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈1/ε⌉₊ ≤ m from le_max_left _ _))
    have hl := (h m (le_max_right _ _)).2.1
    rw [horizonScale, if_neg hε.ne', min_eq_right hm, ← mul_div_assoc,mul_one] at hl
    have hsub : sampleComplexityAt ε m ≤ sampleComplexity ε := by
      rw [uniform_budget_eq_supremum]
      exact le_iSup (sampleComplexityAt ε) m
    exact hl.trans (by exact_mod_cast ENat.toNat_le_toNat hsub hfin.ne)
  · have hh := ENat.toNat_le_toNat hu (ENat.coe_ne_top _)
    rw [ENat.toNat_coe] at hh
    exact (show ((sampleComplexity ε).toNat : ℝ) ≤ k by exact_mod_cast hh).trans
      (Nat.floor_le (by positivity))

theorem uniform_of_finite
    (h : ∃ c K ε₀ : ℝ, ∃ n₀ : ℕ, 0 < c ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        sampleComplexityAt ε n < ⊤ ∧
        c * horizonScale ε n ≤ ((sampleComplexityAt ε n).toNat : ℝ) ∧
        ((sampleComplexityAt ε n).toNat : ℝ) ≤ K * horizonScale ε n) :
    ∃ c K ε₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        sampleComplexity ε < ⊤ ∧
        c / ε ≤ ((sampleComplexity ε).toNat : ℝ) ∧
        ((sampleComplexity ε).toNat : ℝ) ≤ K / ε := by
  obtain ⟨c,K,e,n₀,hc,hK,he,hb⟩ := h
  exact ⟨c,K,e,hc,hK,he,fun ε hε he' =>
    uniform_from_large_horizons (n₀ := n₀) hε hK (fun n hn => hb n hn ε hε.le he')⟩

end FreeOrder.Statistics
