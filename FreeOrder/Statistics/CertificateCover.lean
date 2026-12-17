import FreeOrder.Statistics.AdaptiveCover
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.MiddleOneValid
import FreeOrder.FullInfo.MiddleTwoValid
import FreeOrder.FullInfo.MiddleThreeValid
import FreeOrder.FullInfo.MiddleFourValid
import FreeOrder.FullInfo.MidFiveValid
import FreeOrder.FullInfo.MidSixValid
import FreeOrder.FullInfo.MidSevenValid
import FreeOrder.FullInfo.MidEightValid
import FreeOrder.FullInfo.MidNinePanel
import FreeOrder.FullInfo.ZeroSmallComplete
import FreeOrder.FullInfo.ZeroLongComplete
import FreeOrder.FullInfo.ZeroPostComplete
import FreeOrder.FullInfo.OneSmallComplete
import FreeOrder.FullInfo.OneLongComplete
import FreeOrder.FullInfo.OnePostComplete
import FreeOrder.FullInfo.TwoSmallComplete
import FreeOrder.FullInfo.TwoLongComplete
import FreeOrder.FullInfo.TwoPostComplete
import FreeOrder.FullInfo.ThreeSmallComplete
import FreeOrder.FullInfo.ThreeLongComplete
import FreeOrder.FullInfo.ThreePostComplete
import FreeOrder.FullInfo.FourSmallComplete
import FreeOrder.FullInfo.FourLongComplete
import FreeOrder.FullInfo.FourPostComplete
import FreeOrder.FullInfo.FiveSmallComplete
import FreeOrder.FullInfo.FiveLongComplete
import FreeOrder.FullInfo.FivePostComplete
import FreeOrder.FullInfo.SixSmallComplete
import FreeOrder.FullInfo.SixLongComplete
import FreeOrder.FullInfo.SixPostComplete
import FreeOrder.FullInfo.SevenSmallComplete
import FreeOrder.FullInfo.SevenLongComplete
import FreeOrder.FullInfo.SevenPostComplete
import FreeOrder.FullInfo.EightSmallComplete
import FreeOrder.FullInfo.EightLongComplete
import FreeOrder.FullInfo.EightPostComplete
import FreeOrder.FullInfo.MidNineSmallComplete
import FreeOrder.FullInfo.RawNineLongComplete
import FreeOrder.FullInfo.MidNinePostComplete

namespace FreeOrder.FullInfo
open Cert Cert.Large Packed

def certificates : List Panel :=
  [pMiddleZero, pMiddleOne, pMiddleTwo, pMiddleThree, pMiddleFour, pMidFive, pMidSix, pMidSeven, pMidEight, pMidNine]

theorem certificates_cover : firstTen.all (fun g => certificates.any (fun f =>
    decide (f.low ≤ g.low) && decide (g.high ≤ f.high))) = true := by decide +kernel

theorem certificates_valid : ∀ f ∈ certificates, Checks f := by
  unfold certificates
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => True.intro⟩
  · refine ⟨middleZero_valid,middleZero_xy,?_⟩
    intro j
    cases j
    · exact GenZeroSmall.complete
    · exact GenZeroLong.complete
    · exact GenZeroPost.complete
  · refine ⟨middleOne_valid,middleOne_xy,?_⟩
    intro j
    cases j
    · exact GenOneSmall.complete
    · exact GenOneLong.complete
    · exact GenOnePost.complete
  · refine ⟨middleTwo_valid,middleTwo_xy,?_⟩
    intro j
    cases j
    · exact GenTwoSmall.complete
    · exact GenTwoLong.complete
    · exact GenTwoPost.complete
  · refine ⟨middleThree_valid,middleThree_xy,?_⟩
    intro j
    cases j
    · exact GenThreeSmall.complete
    · exact GenThreeLong.complete
    · exact GenThreePost.complete
  · refine ⟨middleFour_valid,middleFour_xy,?_⟩
    intro j
    cases j
    · exact GenFourSmall.complete
    · exact GenFourLong.complete
    · exact GenFourPost.complete
  · refine ⟨midFive_valid,midFive_xy,?_⟩
    intro j
    cases j
    · exact GenFiveSmall.complete
    · exact GenFiveLong.complete
    · exact GenFivePost.complete
  · refine ⟨midSix_valid,midSix_xy,?_⟩
    intro j
    cases j
    · exact GenSixSmall.complete
    · exact GenSixLong.complete
    · exact GenSixPost.complete
  · refine ⟨midSeven_valid,midSeven_xy,?_⟩
    intro j
    cases j
    · exact GenSevenSmall.complete
    · exact GenSevenLong.complete
    · exact GenSevenPost.complete
  · refine ⟨midEight_valid,midEight_xy,?_⟩
    intro j
    cases j
    · exact GenEightSmall.complete
    · exact GenEightLong.complete
    · exact GenEightPost.complete
  · refine ⟨midNine_valid,midNine_xy,?_⟩
    intro j
    cases j
    · exact Certified.leaf (d:=90) GenMidNineSmall.complete
    · exact GenRawNineLong.complete
    · exact Certified.leaf (d:=90) GenMidNinePost.complete

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo
namespace FreeOrder

theorem sharp_sample_bounds :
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
  sample_bounds_of_cover certificates_cover certificates_valid

theorem full_information_constant :
    optimalCompetitiveRatio = Cert.IID.Scalar.fraction :=
  sharp_sample_bounds.1

theorem uniform_budget_bounds :
    ∃ c K ε₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        sampleComplexity ε < ⊤ ∧
        c / ε ≤ ((sampleComplexity ε).toNat : ℝ) ∧
        ((sampleComplexity ε).toNat : ℝ) ≤ K / ε :=
  sharp_sample_bounds.2.2

theorem finite_budget_bounds :
    ∃ c K ε₀ : ℝ, ∃ n₀ : ℕ, 0 < c ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        sampleComplexityAt ε n < ⊤ ∧
        c * horizonScale ε n ≤ ((sampleComplexityAt ε n).toNat : ℝ) ∧
        ((sampleComplexityAt ε n).toNat : ℝ) ≤ K * horizonScale ε n :=
  sharp_sample_bounds.2.1

end FreeOrder
