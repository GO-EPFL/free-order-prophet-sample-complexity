import FreeOrder.FullInfo.Panels
import FreeOrder.FullInfo.Slab14Small

/-! Only unsolved panels and branches occur on the right side. -/
namespace FreeOrder.FullInfo
open Cert Cert.Large

def smallerPanels := [p00,p01,p02,p03,p04,p05,p06,p07,p08,p09,p10,p11,p12,p13]

def CheckedPanel (p : Panel) (j : Kind) : Prop := search make p j (start p j) 90 = none

theorem split_large :
    verify make panels = true ↔
      (∀ p ∈ smallerPanels, ∀ j, CheckedPanel p j) ∧
      CheckedPanel p14 .long ∧ CheckedPanel p14 .post := by
  rw [large_check_iff_search,show panels = smallerPanels ++ [p14] from rfl]
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append_left _ hp),
      h _ (List.mem_append_right _ (List.mem_singleton_self p14)) .long,
      h _ (List.mem_append_right _ (List.mem_singleton_self p14)) .post⟩
  · rintro ⟨h,hl,hp⟩ p hmem j
    rcases List.mem_append.mp hmem with hm|hm
    · exact h p hm j
    obtain rfl := List.mem_singleton.mp hm
    cases j with
    | small => exact Oracle.Slab14.checked_small
    | long => exact hl
    | post => exact hp
end FreeOrder.FullInfo
