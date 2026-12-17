import FreeOrder.Statistics.UpperFifth
import FreeOrder.FullInfo.MidTenLongComplete

namespace FreeOrder.FullInfo
open Cert Cert.Large

def remaining30 := regions firstTen

theorem remaining30_length : remaining30.length = 30 := by decide +kernel

theorem tenth_slab : SlabBound Cert.Scalar.root pMidTen := by
  apply Middle.slab_from_replacement Cert.Scalar.calibrated Cert.Scalar.calibratedMean
    midTen_valid midTen_xy
  intro j
  cases j
  · exact Packed.GenMidTenSmall.complete
  · exact Packed.GenMidTenLong.complete
  · exact Packed.GenMidTenPost.complete

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
namespace FreeOrder

theorem sample_bounds_of_30
    (h : ∀ r ∈ remaining30, Resolved r) :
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
  sample_bounds_of_33 (transfer_ten_all tenth_slab h)

end FreeOrder
