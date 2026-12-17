import FreeOrder.Statistics.MiddleTwo
import FreeOrder.FullInfo.WideLongComplete

namespace FreeOrder.FullInfo
open Cert Cert.Large

theorem middle_three (h : ∀ r ∈ remaining33, Resolved r) :
    ∀ r ∈ remaining34, Resolved r := by
  intro r hr
  rcases List.mem_append.mp hr with hlow | hlast
  · exact h r hlow
  obtain rfl := List.mem_singleton.mp hlast
  exact Or.inr Packed.GenWideLong.complete

theorem middle_slab : SlabBound Cert.Scalar.root pWide := by
  apply Middle.slab_from_replacement Cert.Scalar.calibrated Cert.Scalar.calibratedMean
    wide_valid wide_xy
  intro j
  cases j
  · exact Packed.GenWideSmall.complete
  · exact Packed.GenWideLong.complete
  · exact Packed.GenWidePost.complete

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
namespace FreeOrder

theorem sample_bounds_of_33
    (h : ∀ r ∈ remaining33, Resolved r) :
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
  sample_bounds_of_34 (middle_three h)

end FreeOrder
