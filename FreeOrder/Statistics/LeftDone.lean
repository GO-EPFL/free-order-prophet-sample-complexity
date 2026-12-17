import FreeOrder.Statistics.TwoPosts
import FreeOrder.FullInfo.ZeroLongComplete

namespace FreeOrder.FullInfo
open Cert Cert.Large Packed

def pending23 : List (Panel × Kind) :=
  regions nextSeven ++ [(pMiddleOne,.long),(pMidNine,.long)]

theorem pending23_length : pending23.length = 23 := by decide +kernel

theorem reduce_23 (h : Outstanding pending23) : Outstanding pending24 := by
  have he : pending24 = (regions nextSeven ++ [(pMiddleOne,Kind.long)]) ++
      [(pMiddleZero,.long),(pMidNine,.long)] := by
    rw [List.append_assoc]
    rfl
  rw [he]
  apply Outstanding.insert
  · rw [List.append_assoc]
    exact h
  · exact Or.inr GenZeroLong.complete

theorem first_slab : SlabBound Cert.Scalar.root pMiddleZero := by
  refine adaptive_slab Cert.Scalar.calibrated Cert.Scalar.calibratedMean
    middleZero_valid middleZero_xy ?_
  intro j
  cases j
  · exact GenZeroSmall.complete
  · exact GenZeroLong.complete
  · exact GenZeroPost.complete

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
namespace FreeOrder

theorem sample_bounds_of_23_cases
    (h : ∀ r ∈ pending23, Adaptive r) :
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
  sample_bounds_of_24_cases (reduce_23 h)

end FreeOrder
