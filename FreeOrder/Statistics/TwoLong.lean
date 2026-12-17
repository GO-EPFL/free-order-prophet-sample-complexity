import FreeOrder.Statistics.AdaptiveTail
import FreeOrder.FullInfo.ZeroPostComplete
import FreeOrder.FullInfo.MidNinePostComplete

namespace FreeOrder.FullInfo
open Cert Cert.Large Packed

def open26 : List (Panel × Kind) := edges [.long] [.long]

theorem open26_length : open26.length = 26 := by
  rw [open26,edges_size]
  rfl

theorem restore_26 (h : Outstanding open26) : Outstanding pending28 := by
  refine restore_edges (l:=[.long]) (r:=[.long]) ?_ ?_ h
  · intro j hj he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact GenZeroPost.complete
    · exact (he List.mem_cons_self).elim
  · intro j hj he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact Certified.leaf (d:=90) GenMidNinePost.complete
    · exact (he List.mem_cons_self).elim

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
namespace FreeOrder

theorem sample_bounds_of_26
    (h : ∀ r ∈ open26, Adaptive r) :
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
  sample_bounds_of_28 (restore_26 h)

end FreeOrder
