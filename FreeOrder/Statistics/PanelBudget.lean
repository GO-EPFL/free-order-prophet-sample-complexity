import FreeOrder.Upper.ActualRows
import FreeOrder.FullInfo.SearchReduction
import FreeOrder.Statistics.BoundedReduction

/-! The two statistical bounds and the benchmark identification from
the remaining finite interval searches alone. -/
open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
open Cert Cert.Large
namespace FreeOrder

theorem sample_bounds_of_panels
    (panels : ∀ p ∈ smallerPanels, ∀ j, CheckedPanel p j)
    (top : CheckedPanel p14 .long) :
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
        ((sampleComplexity ε).toNat : ℝ) ≤ K / ε) :=
  reduce_to_branches (branches_of_load Upper.Clock.Design.small_rate (load_from_panels panels top))

end FreeOrder
