import FreeOrder.Statistics.MiddleThree
import FreeOrder.Statistics.LowerIntervals
import FreeOrder.FullInfo.MidTenSmallComplete
import FreeOrder.FullInfo.MidTenPostComplete

namespace FreeOrder.FullInfo
open Cert Cert.Large

def remaining31 : List (Panel × Kind) := regions firstTen ++ [(pMidTen,.long)]

theorem remaining31_length : remaining31.length = 31 := by decide +kernel

theorem reduce_to_31 (h : Covers remaining31) : Covers remaining33 := by
  refine transfer_except (f:=pMidTen) (js:=[.long]) (ps:=firstTen) (qs:=[p10])
    midTen_valid midTen_xy (by decide +kernel) ?_ h
  intro j hj
  cases j
  · exact Packed.GenMidTenSmall.complete
  · simp at hj
  · exact Packed.GenMidTenPost.complete

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
namespace FreeOrder

theorem sample_bounds_of_31
    (h : ∀ r ∈ remaining31, Resolved r) :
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
  sample_bounds_of_33 (reduce_to_31 h)

end FreeOrder
