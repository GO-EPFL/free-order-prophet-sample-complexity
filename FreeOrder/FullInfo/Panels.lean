import FreeOrder.FullInfo.LargeCache
import FreeOrder.Certificate.PanelData
import FreeOrder.Certificate.BigSearch

/-!
# The fifteen large-weight panels

For each panel the proof checks all coefficient and weight bounds, its
net margin, and the 256 interval evaluations of the univariate polynomial.
The final equivalence leaves precisely the three subdivision searches
per panel.
-/

namespace FreeOrder.FullInfo
open Cert Cert.Large

namespace PanelChecks
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

theorem valid00 : p00.valid = true := by decide +kernel
theorem valid01 : p01.valid = true := by decide +kernel
theorem valid02 : p02.valid = true := by decide +kernel
theorem valid03 : p03.valid = true := by decide +kernel
theorem valid04 : p04.valid = true := by decide +kernel
theorem valid05 : p05.valid = true := by decide +kernel
theorem valid06 : p06.valid = true := by decide +kernel
theorem valid07 : p07.valid = true := by decide +kernel
theorem valid08 : p08.valid = true := by decide +kernel
theorem valid09 : p09.valid = true := by decide +kernel
theorem valid10 : p10.valid = true := by decide +kernel
theorem valid11 : p11.valid = true := by decide +kernel
theorem valid12 : p12.valid = true := by decide +kernel
theorem valid13 : p13.valid = true := by decide +kernel
theorem valid14 : p14.valid = true := by decide +kernel

end PanelChecks

open PanelChecks

theorem panels_valid : Cert.panels.all Cert.Panel.valid = true := by
  simp only [Cert.panels, List.all_cons, List.all_nil, Bool.and_self,
    valid00, valid01, valid02, valid03, valid04, valid05, valid06, valid07,
    valid08, valid09, valid10, valid11, valid12, valid13, valid14]

/-- The remaining forty-five checks, without the cache or coefficient conditions. -/
theorem large_check_iff_search :
    Cert.Large.verify Cert.Large.make Cert.panels = true ↔
      ∀ p ∈ Cert.panels, ∀ j : Cert.Large.Kind,
        Cert.Large.search Cert.Large.make p j (Cert.Large.start p j) 90 = none := by
  rw [Cert.Large.verify, large_cache_valid, Bool.true_and, List.all_eq_true]
  have hv := List.all_eq_true.mp panels_valid
  constructor
  · intro h p hp j
    have h' := h p hp
    simp only [doneWith, checked, Bool.and_eq_true, Option.isNone_iff_eq_none] at h'
    cases j
    · exact h'.1.1.2
    · exact h'.1.2
    · exact h'.2
  · intro h p hp
    simp only [doneWith, checked, Bool.and_eq_true, Option.isNone_iff_eq_none]
    exact ⟨⟨⟨hv p hp,h p hp .small⟩,h p hp .long⟩,h p hp .post⟩

end FreeOrder.FullInfo
