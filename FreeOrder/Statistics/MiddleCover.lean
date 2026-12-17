import FreeOrder.Statistics.AfterLong13
import FreeOrder.FullInfo.MiddlePanels
import FreeOrder.FullInfo.WidePanel

/-! The certificate on [0.20,0.48] uses the same potential on both
sides of 0.30. It may replace five separate sign checks. -/
namespace FreeOrder.FullInfo
open Cert Cert.Large

def belowFifth : List Panel := [p00,p01,p02,p03,p04,p05,p06,p07,p08,p09,p10]
def remaining33 : List (Panel × Kind) :=
  belowFifth.flatMap (fun p => [(p,.small),(p,.long),(p,.post)])

theorem remaining33_length : remaining33.length = 33 := by decide +kernel

theorem middle_cover (hw : ∀ j, CheckedPanel pWide j)
    (h : ∀ r ∈ remaining33, Resolved r) : ∀ r ∈ remaining38, Resolved r := by
  have hc := Middle.cover_many (gs:=[p11,p12]) wide_valid wide_xy (by decide +kernel) hw
  have h₁ := hc p11 List.mem_cons_self
  have h₂ := hc p12 (List.mem_cons_of_mem _ List.mem_cons_self)
  intro r hr
  rcases List.mem_append.mp hr with hlow | hlast
  · obtain ⟨f,hf,hr⟩ := List.mem_flatMap.mp hlow
    have hf' : f ∈ belowFifth ++ [p11] := hf
    rcases List.mem_append.mp hf' with hpre | hend
    · exact h r (List.mem_flatMap.mpr ⟨f,hpre,hr⟩)
    obtain rfl := List.mem_singleton.mp hend
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> exact Or.inl h₁
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hlast
  rcases hlast with rfl|rfl <;> exact Or.inl h₂

end FreeOrder.FullInfo
