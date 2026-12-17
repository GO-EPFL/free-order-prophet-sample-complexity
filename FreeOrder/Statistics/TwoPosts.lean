import FreeOrder.Statistics.OneEdge
import FreeOrder.FullInfo.OnePostComplete

namespace FreeOrder.FullInfo
open Cert Cert.Large Packed

def pending24 : List (Panel × Kind) := regions nextSeven ++ [(pMiddleOne,.long),(pMiddleZero,.long),(pMidNine,.long)]

theorem pending24_length : pending24.length = 24 := by decide +kernel

theorem reduce_24 (h : Outstanding pending24) : Outstanding pending25 := by
  have hi : Outstanding (regions nextSeven) := fun t ht => h t (List.mem_append_left _ ht)
  apply hi.append
  unfold Outstanding
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  refine ⟨?_,?_,?_,?_,fun _ => True.intro⟩
  · apply h
    apply List.mem_append_right
    exact List.mem_cons_self
  · exact Or.inr GenOnePost.complete
  · apply h
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    exact List.mem_cons_self
  · apply h
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_cons_self

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
namespace FreeOrder

theorem sample_bounds_of_24_cases
    (h : ∀ r ∈ pending24, Adaptive r) :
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
  sample_bounds_of_25_cases (reduce_24 h)

end FreeOrder
