import FreeOrder.FullInfo.Small13Complete
import FreeOrder.Statistics.PanelBudget

/-! The low-height part of the penultimate slab is now discharged.
The remaining list contains each unresolved root exactly once. -/
namespace FreeOrder.FullInfo
open Cert Cert.Large

def lowerThirteen : List Panel := [p00,p01,p02,p03,p04,p05,p06,p07,p08,p09,p10,p11,p12]

def remaining42 : List (Panel × Kind) :=
  (lowerThirteen.flatMap (fun p => [(p,.small),(p,.long),(p,.post)])) ++
    [(p13,.long),(p13,.post),(p14,.long)]

theorem remaining42_length : remaining42.length = 42 := by decide +kernel

theorem complete_of_42 (h : ∀ r ∈ remaining42, CheckedPanel r.1 r.2) :
    (∀ p ∈ smallerPanels, ∀ j, CheckedPanel p j) ∧ CheckedPanel p14 .long := by
  have ht : ∀ r ∈ ([(p13,Kind.long),(p13,.post),(p14,.long)] : List (Panel × Kind)),
      CheckedPanel r.1 r.2 := fun r hr => h r (List.mem_append_right _ hr)
  constructor
  · intro p hp j
    change p ∈ lowerThirteen ++ [p13] at hp
    rcases List.mem_append.mp hp with hm|hm
    · apply h (p,j)
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨p,hm,?_⟩
      cases j
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain rfl := List.mem_singleton.mp hm
    cases j with
    | small => exact Packed.GenSmall13.complete
    | long => exact ht (p13,.long) List.mem_cons_self
    | post => exact ht (p13,.post) (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact ht (p14,.long) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo
namespace FreeOrder

theorem sample_bounds_of_remaining
    (h : ∀ r ∈ remaining42, CheckedPanel r.1 r.2) :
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
  sample_bounds_of_panels (complete_of_42 h).1 (complete_of_42 h).2

end FreeOrder
