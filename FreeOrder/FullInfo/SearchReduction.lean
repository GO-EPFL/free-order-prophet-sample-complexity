import FreeOrder.FullInfo.TopEdges
import FreeOrder.FullInfo.SmallComplete
import FreeOrder.FullInfo.StrongMean
import FreeOrder.FullInfo.RootAgreement

/-! All small-weight comparisons follow by kernel reduction. Only the
remaining large-weight branches are parameters to the implications. -/
namespace FreeOrder.FullInfo
open Cert Cert.Large

theorem small_complete : Cert.accepted Cert.makeTable = true :=
  small_check_iff_search.mpr Leaf.exhaustive

theorem small_profile (p : Cert.Path.Profile) (h : p.a ≤ 1/500) :
    MeasureTheory.IntegrableOn (p.rate Cert.Scalar.root) (Set.Ioi 0) ∧
      p.Load Cert.Scalar.root ≤ 1-p.a/2000 := by
  obtain ⟨e,k,hc⟩ := p.hasControlSmall Cert.Scalar.calibrated
    Cert.Scalar.calibratedMean small_complete h
  exact p.controlled Cert.Scalar.calibrated Cert.Scalar.calibratedMean hc

theorem load_from_panels (hp : ∀ p ∈ smallerPanels, ∀ j, CheckedPanel p j)
    (hl : CheckedPanel p14 .long) : loadEstimate Cert.Scalar.root :=
  fun p => p.individual Cert.Scalar.calibrated Cert.Scalar.calibratedMean
    small_complete (beyond_top_edges.mpr ⟨hp,hl⟩)

theorem ratio_from_panels (hp : ∀ p ∈ smallerPanels, ∀ j, CheckedPanel p j)
    (hl : CheckedPanel p14 .long) :
    FreeOrder.Model.optimalCompetitiveRatio = Cert.IID.Scalar.fraction := by
  rw [fraction_eq]
  exact actual_ratio_eq small_complete (beyond_top_edges.mpr ⟨hp,hl⟩)

end FreeOrder.FullInfo
