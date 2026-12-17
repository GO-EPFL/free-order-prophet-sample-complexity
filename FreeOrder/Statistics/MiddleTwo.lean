import FreeOrder.Statistics.MiddleCover
import FreeOrder.FullInfo.WideSmallComplete
import FreeOrder.FullInfo.WidePostComplete

namespace FreeOrder.FullInfo
open Cert Cert.Large

def remaining34 : List (Panel × Kind) :=
  remaining33 ++ [(pWide,.long)]

theorem remaining34_length : remaining34.length = 34 := by decide +kernel

theorem middle_two (h : ∀ r ∈ remaining34, Resolved r) :
    ∀ r ∈ remaining38, Resolved r := by
  have hw := h (pWide,.long) (List.mem_append_right _ List.mem_cons_self)
  have hl : ∀ r ∈ remaining33, Resolved r := fun r hr => h r (List.mem_append_left _ hr)
  rcases hw with slab|done
  · have h₁ : SlabBound Cert.Scalar.root p11 :=
      Middle.subslab (f:=pWide) (by decide +kernel) (by decide +kernel) slab
    have h₂ : SlabBound Cert.Scalar.root p12 :=
      Middle.subslab (f:=pWide) (by decide +kernel) (by decide +kernel) slab
    intro r hr
    rcases List.mem_append.mp hr with hlow | hlast
    · obtain ⟨f,hf,hr⟩ := List.mem_flatMap.mp hlow
      have hf' : f ∈ belowFifth ++ [p11] := hf
      rcases List.mem_append.mp hf' with hpre | hend
      · exact hl r (List.mem_flatMap.mpr ⟨f,hpre,hr⟩)
      obtain rfl := List.mem_singleton.mp hend
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl <;> exact Or.inl h₁
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hlast
    rcases hlast with rfl|rfl <;> exact Or.inl h₂
  · apply middle_cover _ hl
    intro j
    cases j
    · exact Packed.GenWideSmall.complete
    · exact done
    · exact Packed.GenWidePost.complete

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
namespace FreeOrder

theorem sample_bounds_of_34
    (h : ∀ r ∈ remaining34, Resolved r) :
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
  sample_bounds_of_38 (middle_two h)

end FreeOrder
