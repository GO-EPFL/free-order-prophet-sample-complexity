import FreeOrder.Statistics.AfterSmall12
import FreeOrder.FullInfo.DirectLarge

/-! The direct inequality on the last slab eliminates its last search.
The stated hypothesis ranges only over unresolved regions. -/
namespace FreeOrder.FullInfo
open Cert Cert.Large

theorem last_slab : SlabBound Cert.Scalar.root p14 := by
  intro p _ h _
  apply direct_large p Cert.Scalar.calibrated
  change ((720:Int):ℝ)/1000 ≤ p.a at h
  norm_num at h ⊢
  exact h

def remaining40 : List (Panel × Kind) :=
  lowPanels.flatMap (fun p => [(p,.small),(p,.long),(p,.post)]) ++
    [(p12,.long),(p12,.post),(p13,.long),(p13,.post)]

theorem remaining40_length : remaining40.length = 40 := by decide +kernel

theorem discharge_last (h : ∀ r ∈ remaining40, Resolved r) :
    ∀ r ∈ remaining41, Resolved r := by
  intro r hr
  have he : remaining41 = remaining40 ++ [(p14,Kind.long)] := by
    unfold remaining41 remaining40
    rw [List.append_assoc]
    rfl
  rw [he] at hr
  rcases List.mem_append.mp hr with hm | hm
  · exact h r hm
  obtain rfl := List.mem_singleton.mp hm
  exact Or.inl last_slab

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
namespace FreeOrder

theorem sample_bounds_of_40
    (h : ∀ r ∈ remaining40, Resolved r) :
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
  sample_bounds_of_41 (discharge_last h)

end FreeOrder
