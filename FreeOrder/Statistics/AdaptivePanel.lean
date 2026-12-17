import FreeOrder.FullInfo.FreeSplitSound
import FreeOrder.Statistics.PanelTransfer

/-! A single panel may mix predetermined and adaptive subdivisions.
Each proof concerns all admissible states on the same interval. -/
namespace FreeOrder.FullInfo
open Cert Cert.Large Packed

def Adaptive (r : Panel × Kind) : Prop :=
  SlabBound Cert.Scalar.root r.1 ∨ Certified r.1 r.2 (start r.1 r.2)

theorem Resolved.adaptive {r : Panel × Kind} (hr : Resolved r) : Adaptive r :=
  hr.imp_right fun h => Certified.leaf (d:=90) h

theorem adaptive_close {f : Panel} (hv : f.valid = true) (ha : xy f.a = true)
    (hr : ∀ j, Adaptive (f,j)) : SlabBound Cert.Scalar.root f := by
  by_cases h : SlabBound Cert.Scalar.root f
  · exact h
  exact adaptive_slab Cert.Scalar.calibrated Cert.Scalar.calibratedMean hv ha
    fun j => (hr j).resolve_left h

theorem transfer_adaptive {ps qs : List Panel} {f : Panel} {js : List Kind}
    (hv : f.valid = true) (ha : xy f.a = true)
    (hc : qs.all (fun g => decide (f.low ≤ g.low) && decide (g.high ≤ f.high)) = true)
    (hclosed : ∀ j, j ∉ js → Certified f j (start f j))
    (h : Covers (regions ps)) (hh : ∀ j ∈ js, Adaptive (f,j)) :
    Covers (regions (ps ++ qs)) := by
  refine transfer_panel hc (adaptive_close hv ha ?_) h
  intro j
  by_cases hj : j ∈ js
  · exact hh j hj
  exact Or.inr (hclosed j hj)

end FreeOrder.FullInfo
