import FreeOrder.FullInfo.SearchReduction
import FreeOrder.Upper.BottomFirst

/-! Remaining mathematical and computational inputs to the sample bounds.
The complete small-weight search, the two top-edge searches and the
large-mean learner are discharged internally. -/
open FreeOrder.FullInfo FreeOrder.Upper.Bottom FreeOrder.Upper.Small
open Cert Cert.Large
namespace FreeOrder

theorem branch_rates_of_local_estimate
    (h : LocalEstimate Cert.IID.Scalar.fraction)
    (panels : ∀ p ∈ smallerPanels, ∀ j, CheckedPanel p j)
    (top : CheckedPanel p14 .long) :
    BranchRates Cert.IID.Scalar.fraction := by
  have hc : Cert.IID.Scalar.fraction ∈ Set.Icc (1/2:ℝ) (3/4) := by
    constructor <;> linarith only [Cert.IID.Scalar.fractionBounds.1,Cert.IID.Scalar.fractionBounds.2]
  exact branches_of_load (first_rate hc h) (load_from_panels panels top)

end FreeOrder
