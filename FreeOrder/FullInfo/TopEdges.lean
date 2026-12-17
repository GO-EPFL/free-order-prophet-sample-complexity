import FreeOrder.FullInfo.Remaining
import FreeOrder.FullInfo.Post14Complete
namespace FreeOrder.FullInfo
open Cert Cert.Large

/-- All remaining branches beyond the certified small and post regions
of the top slab. -/
theorem beyond_top_edges :
    verify make panels = true ↔
      (∀ p ∈ smallerPanels, ∀ j, CheckedPanel p j) ∧ CheckedPanel p14 .long := by
  rw [split_large]
  exact ⟨fun ⟨h,hl,_⟩ => ⟨h,hl⟩,
    fun ⟨h,hl⟩ => ⟨h,hl,Oracle.Post14.checked_post⟩⟩
end FreeOrder.FullInfo
