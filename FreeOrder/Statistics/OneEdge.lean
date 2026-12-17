import FreeOrder.Statistics.TwoLong
import FreeOrder.FullInfo.MiddleOneValid
import FreeOrder.FullInfo.OneSmallComplete

namespace FreeOrder.FullInfo
open Cert Cert.Large Packed

def nextSeven := [p02,p03,p04,p05,p06,p07,p08]

def pending25 : List (Panel × Kind) :=
  regions nextSeven ++ [(pMiddleOne,.long),(pMiddleOne,.post),(pMiddleZero,.long),(pMidNine,.long)]

theorem pending25_length : pending25.length = 25 := by decide +kernel

theorem reduce_25 (h : Outstanding pending25) : Outstanding open26 := by
  have ht : ∀ t ∈ [(pMiddleOne,Kind.long),(pMiddleOne,.post),(pMiddleZero,.long),(pMidNine,.long)],
      Adaptive t := fun t ht => h t (List.mem_append_right _ ht)
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at ht
  have hs : SlabBound Cert.Scalar.root pMiddleOne := by
    apply adaptive_close middleOne_valid middleOne_xy
    intro j
    cases j
    · exact Or.inr GenOneSmall.complete
    · exact ht.1
    · exact ht.2.1
  have h₁ : SlabBound Cert.Scalar.root p01 :=
    Middle.subslab (f:=pMiddleOne) (by decide +kernel) (by decide +kernel) hs
  have hi : Outstanding interior := by
    intro t ht
    obtain ⟨f,hf,hr⟩ := List.mem_flatMap.mp ht
    have hf' : f ∈ p01 :: nextSeven := hf
    rcases List.mem_cons.mp hf' with rfl|hf'
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl <;> exact Or.inl h₁
    exact h t (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f,hf',hr⟩))
  have hz : Outstanding [(pMiddleZero,Kind.long)] := by
    intro t h
    obtain rfl := List.mem_singleton.mp h
    exact ht.2.2.1
  have hn : Outstanding [(pMidNine,Kind.long)] := by
    intro t h
    obtain rfl := List.mem_singleton.mp h
    exact ht.2.2.2.1
  exact (hi.append hz).append hn

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
namespace FreeOrder

theorem sample_bounds_of_25_cases
    (h : ∀ r ∈ pending25, Adaptive r) :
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
  sample_bounds_of_26 (reduce_25 h)

end FreeOrder
