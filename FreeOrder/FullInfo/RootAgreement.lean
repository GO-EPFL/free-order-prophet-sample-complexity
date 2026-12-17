import FreeOrder.FullInfo.ClockLoss
import FreeOrder.FullInfo.Benchmark

noncomputable section
namespace FreeOrder.FullInfo
open FreeOrder.Model MeasureTheory Set Real

/-- The two proof routes use the same root. This identification uses only
the integral equation and its uniqueness, not the large interval tests. -/
theorem fraction_eq : Cert.IID.Scalar.fraction = Cert.Scalar.fraction := by
  have he : Cert.IID.Scalar.root = Cert.Scalar.root :=
    Cert.Scalar.unique (show Cert.Scalar.Root Cert.IID.Scalar.root from
      ⟨Cert.IID.Scalar.isRoot.1, Cert.IID.Scalar.isRoot.2⟩) Cert.Scalar.isRoot
  unfold Cert.IID.Scalar.fraction Cert.Scalar.fraction
  rw [he]
  rfl

/-- The normalized strict gain interpreted at the optimal universal
free-order ratio, conditional on the full-information sign checks. -/
theorem actual_gain_exceeds_loss
    (small : Cert.accepted Cert.makeTable = true)
    (large : Cert.Large.verify Cert.Large.make Cert.panels = true) :
    let c := optimalCompetitiveRatio
    (1/2:ℝ) * (∫ y : ℝ in Ioo 0 1, lossIntegrand c y) + 7/10000 <
      ∫ y : ℝ in Ioo 0 1, gainIntegrand c (clockCoordinate y) := by
  rw [actual_ratio_eq small large, ← fraction_eq]
  exact iid_gain_exceeds_loss

end FreeOrder.FullInfo
end
