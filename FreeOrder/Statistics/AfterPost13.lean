import FreeOrder.Statistics.TopSlab
import FreeOrder.FullInfo.Post13Complete

namespace FreeOrder.FullInfo
open Cert Cert.Large

def remaining39 : List (Panel × Kind) :=
  lowPanels.flatMap (fun p => [(p,.small),(p,.long),(p,.post)]) ++
    [(p12,.long),(p12,.post),(p13,.long)]

theorem remaining39_length : remaining39.length = 39 := by decide +kernel

theorem discharge_Post13 (h : ∀ r ∈ remaining39, Resolved r) :
    ∀ r ∈ remaining40, Resolved r := by
  intro r hr
  have he : remaining40 = remaining39 ++ [(p13,Kind.post)] := by
    unfold remaining40 remaining39
    rw [List.append_assoc]
    rfl
  rw [he] at hr
  rcases List.mem_append.mp hr with hm | hm
  · exact h r hm
  obtain rfl := List.mem_singleton.mp hm
  exact Or.inr Packed.GenPost13.complete

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
namespace FreeOrder

theorem sample_bounds_of_39
    (h : ∀ r ∈ remaining39, Resolved r) :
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
  sample_bounds_of_40 (discharge_Post13 h)

end FreeOrder
