import FreeOrder.Statistics.ProofInputs
import FreeOrder.Upper.BottomFarJoin
import FreeOrder.Upper.DesignChoice

/-! A single local input remains on the learning side. The far and
large-mean branches, sample splitting and averaging are supplied here. -/
open FreeOrder.FullInfo FreeOrder.Upper.Bottom FreeOrder.Upper.Small FreeOrder.Upper.Clock
open Cert Cert.Large
namespace FreeOrder

theorem branch_rates_of_near
    (h : ∀ l, Far.RateFloor l → ∀ _ : Design l, NearEstimate l)
    (panels : ∀ p ∈ smallerPanels, ∀ j, CheckedPanel p j)
    (top : CheckedPanel p14 .long) :
    BranchRates Cert.IID.Scalar.fraction := by
  obtain ⟨l,hl⟩ := Far.rate_exists
  obtain ⟨D⟩ := Design.exists_design hl.1
  exact branch_rates_of_local_estimate (estimate_of_near hl (h l hl D)) panels top

end FreeOrder
