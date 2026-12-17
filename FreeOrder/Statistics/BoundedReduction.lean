import FreeOrder.Statistics.AtBenchmark
import FreeOrder.Upper.BottomCombine

/-! The bounded simultaneous guarantee alone implies both sample
complexity results at the actual free-order benchmark. -/
open FreeOrder.Model FreeOrder.Statistics FreeOrder.Upper.Bottom
namespace FreeOrder

theorem reduce_to_bounded (h : BoundedRate Cert.IID.Scalar.fraction) :
    optimalCompetitiveRatio = Cert.IID.Scalar.fraction ∧
    (∃ c K ε₀ : ℝ, ∃ n₀ : ℕ, 0 < c ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        sampleComplexityAt ε n < ⊤ ∧
        c * horizonScale ε n ≤ ((sampleComplexityAt ε n).toNat : ℝ) ∧
        ((sampleComplexityAt ε n).toNat : ℝ) ≤ K * horizonScale ε n) ∧
    (∃ c K ε₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        sampleComplexity ε < ⊤ ∧
        c / ε ≤ ((sampleComplexity ε).toNat : ℝ) ∧
        ((sampleComplexity ε).toNat : ℝ) ≤ K / ε) := by
  have hC : 0 ≤ Cert.IID.Scalar.fraction := by linarith [Cert.IID.Scalar.fractionBounds.1]
  obtain ⟨K,n₀,hK,hbudget⟩ := prescribed_of_bounded hC h
  refine ⟨ratio_of_large_horizons (n₀:=n₀) ?_,finite_of_prescribed hK hbudget,
    uniform_of_prescribed hK hbudget⟩
  intro n hn
  obtain ⟨k,_,L,hL⟩ := hbudget.2 n hn
  exact ⟨k,L,hL⟩

theorem reduce_to_branches (h : BranchRates Cert.IID.Scalar.fraction) :
    optimalCompetitiveRatio = Cert.IID.Scalar.fraction ∧
    (∃ c K ε₀ : ℝ, ∃ n₀ : ℕ, 0 < c ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        sampleComplexityAt ε n < ⊤ ∧
        c * horizonScale ε n ≤ ((sampleComplexityAt ε n).toNat : ℝ) ∧
        ((sampleComplexityAt ε n).toNat : ℝ) ≤ K * horizonScale ε n) ∧
    (∃ c K ε₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        sampleComplexity ε < ⊤ ∧
        c / ε ≤ ((sampleComplexity ε).toNat : ℝ) ∧
        ((sampleComplexity ε).toNat : ℝ) ≤ K / ε) := by
  have hC : Cert.IID.Scalar.fraction ≤ 3/4 := by linarith [Cert.IID.Scalar.fractionBounds.2]
  exact reduce_to_bounded (bounded_of_branches hC h)

end FreeOrder
