import FreeOrder.Statistics.PanelTransfer
import FreeOrder.FullInfo.MidTenPanel

namespace FreeOrder.FullInfo
open Cert Cert.Large

def firstTen : List Panel := [p00,p01,p02,p03,p04,p05,p06,p07,p08,p09]

def pendingTen (js : List Kind) : List (Panel × Kind) :=
  regions firstTen ++ js.map (fun j => (pMidTen,j)) ++ [(pWide,.long)]

theorem pending_count (js : List Kind) : (pendingTen js).length = 31 + js.length := by
  rw [pendingTen,List.length_append,List.length_append,List.length_map,
    show (regions firstTen).length = 30 by decide +kernel]
  simp only [List.length_cons,List.length_nil]
  omega

theorem transfer_ten {js : List Kind}
    (hc : ∀ j, j ∉ js → CheckedPanel pMidTen j)
    (h : Covers (pendingTen js)) :
    Covers (remaining33 ++ [(pWide,.long)]) := by
  obtain ⟨hl,hr⟩ := covers_append.mp h
  apply covers_append.mpr
  exact ⟨transfer_except (ps:=firstTen) (qs:=[p10]) midTen_valid midTen_xy
    (by decide +kernel) hc hl, hr⟩

theorem transfer_ten_all (hs : SlabBound Cert.Scalar.root pMidTen)
    (h : Covers (regions firstTen)) : Covers remaining33 :=
  transfer_panel (ps:=firstTen) (qs:=[p10]) (by decide +kernel) hs h

end FreeOrder.FullInfo
