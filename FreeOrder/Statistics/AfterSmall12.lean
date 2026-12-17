import FreeOrder.FullInfo.Small12Complete
import FreeOrder.FullInfo.LocalPanel
import FreeOrder.Statistics.AfterSmall13

/-! The two low-height subtrees at weights from 0.30 to 0.72 have
closed proofs. The remaining cases can be closed either by a price cap
on the whole slab or by checking its outstanding search roots. -/
namespace FreeOrder.FullInfo
open Cert Cert.Large

def lowPanels : List Panel := [p00,p01,p02,p03,p04,p05,p06,p07,p08,p09,p10,p11]
def remaining41 : List (Panel × Kind) :=
  lowPanels.flatMap (fun p => [(p,.small),(p,.long),(p,.post)]) ++
    [(p12,.long),(p12,.post),(p13,.long),(p13,.post),(p14,.long)]

theorem remaining41_length : remaining41.length = 41 := by decide +kernel

def Resolved (r : Panel × Kind) :=
  SlabBound Cert.Scalar.root r.1 ∨ CheckedPanel r.1 r.2

theorem by_cases_panel {f : Panel} (hf : f ∈ panels) (h : ∀ j, Resolved (f,j)) :
    SlabBound Cert.Scalar.root f := by
  by_cases hs : SlabBound Cert.Scalar.root f
  · exact hs
  exact from_local_search Cert.Scalar.calibrated Cert.Scalar.calibratedMean hf
    (fun j => (h j).resolve_left hs)

theorem load_of_remaining (h : ∀ r ∈ remaining41, Resolved r) : loadEstimate Cert.Scalar.root := by
  apply load_by_slabs
  intro f hf
  apply by_cases_panel hf
  intro j
  have hm : f ∈ lowPanels ++ [p12,p13,p14] := hf
  rcases List.mem_append.mp hm with hx | hx
  · apply h
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨f,hx,?_⟩
    cases j
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ht : ∀ r ∈ ([(p12,Kind.long),(p12,.post),(p13,.long),(p13,.post),(p14,.long)] :
      List (Panel × Kind)), Resolved r := fun r hr => h r (List.mem_append_right _ hr)
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at ht
  rcases List.mem_cons.mp hx with rfl | hx
  · cases j
    · exact Or.inr Packed.GenSmall12.complete
    · exact ht.1
    · exact ht.2.1
  rcases List.mem_cons.mp hx with rfl | hx
  · cases j
    · exact Or.inr Packed.GenSmall13.complete
    · exact ht.2.2.1
    · exact ht.2.2.2.1
  obtain rfl := List.mem_singleton.mp hx
  cases j
  · exact Or.inr Oracle.Slab14.checked_small
  · exact ht.2.2.2.2.1
  · exact Or.inr Oracle.Post14.checked_post

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
namespace FreeOrder

theorem sample_bounds_of_41
    (h : ∀ r ∈ remaining41, Resolved r) :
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
  reduce_to_branches (branches_of_load Upper.Clock.Design.small_rate (load_of_remaining h))

end FreeOrder
