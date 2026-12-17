import FreeOrder.Statistics.TenthSlab
import FreeOrder.Statistics.AdaptivePanel
import FreeOrder.FullInfo.MidNinePanel
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.ZeroSmallComplete
import FreeOrder.FullInfo.MidNineSmallComplete

namespace FreeOrder.FullInfo
open Cert Cert.Large Packed

def pending28 : List (Panel × Kind) :=
  regions [p01,p02,p03,p04,p05,p06,p07,p08] ++
    ([.post,.long] : List Kind).map (fun j => (pMiddleZero,j)) ++
    ([.post,.long] : List Kind).map (fun j => (pMidNine,j))

theorem pending28_length : pending28.length = 28 := by decide +kernel

theorem from_28 (h : ∀ r ∈ pending28, Adaptive r) : Covers remaining30 := by
  have hz : SlabBound Cert.Scalar.root pMiddleZero := by
    apply adaptive_close middleZero_valid middleZero_xy
    intro j
    cases j
    · exact Or.inr GenZeroSmall.complete
    · apply h
      apply List.mem_append_left
      exact List.mem_append_right _ (List.mem_map.mpr ⟨.long,by simp,rfl⟩)
    · apply h
      apply List.mem_append_left
      exact List.mem_append_right _ (List.mem_map.mpr ⟨.post,by simp,rfl⟩)
  have hn : SlabBound Cert.Scalar.root pMidNine := by
    apply adaptive_close midNine_valid midNine_xy
    intro j
    cases j
    · exact Or.inr (Certified.leaf (d:=90) GenMidNineSmall.complete)
    · apply h
      exact List.mem_append_right _ (List.mem_map.mpr ⟨.long,by simp,rfl⟩)
    · apply h
      exact List.mem_append_right _ (List.mem_map.mpr ⟨.post,by simp,rfl⟩)
  have low : SlabBound Cert.Scalar.root p00 :=
    Middle.subslab (f:=pMiddleZero) (by decide +kernel) (by decide +kernel) hz
  have high : SlabBound Cert.Scalar.root p09 :=
    Middle.subslab (f:=pMidNine) (by decide +kernel) (by decide +kernel) hn
  apply covers_cases.mpr
  intro f hf j
  have hm : f ∈ p00 :: ([p01,p02,p03,p04,p05,p06,p07,p08] ++ [p09]) := hf
  rcases List.mem_cons.mp hm with rfl|ht
  · exact Or.inl low
  rcases List.mem_append.mp ht with ht|ht
  · have hf' : f ∈ panels := by
      apply List.mem_cons_of_mem
      exact List.mem_append_left [p09,p10,p11,p12,p13,p14] ht
    have hall : ∀ k, Adaptive (f,k) := by
      intro k
      apply h
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨f,ht,?_⟩
      cases k <;> simp
    exact Or.inl (adaptive_close (List.all_eq_true.mp panels_valid f hf')
      (List.all_eq_true.mp arityCheck f hf') hall)
  obtain rfl := List.mem_singleton.mp ht
  exact Or.inl high

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
namespace FreeOrder

theorem sample_bounds_of_28
    (h : ∀ r ∈ pending28, Adaptive r) :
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
  sample_bounds_of_30 (from_28 h)

end FreeOrder
