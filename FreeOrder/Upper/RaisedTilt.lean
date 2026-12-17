import FreeOrder.Upper.HazardTransfer

/-! The two adjustments to the inspection density in reversed time. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Pooling
variable {n : ℕ} (P : Instance n) (i : Fin n) (X : ℝ → ℝ)

def raisedHazard (t : ℝ) := ∫ u in Icc t 1, tail P (X u) i

def raisedMean (η : ℝ) := (∫ t in Icc η 1, raisedHazard P i X t)/(1-η)

def raisedExcess (t : ℝ) := referenceSurvival t * excess P i (X t)

def raisedTilt (η D t : ℝ) :=
  2/5 * (raisedHazard P i X t - raisedMean P i X η) +
    D * adjustment (prefixLaw η) (prefixWeight η) referenceSurvival (raisedExcess P i X) t

def idealTilt (z : ProfileScale) (η D t : ℝ) :=
  2/5 * (integratedTail z t - meanHazard z.1.val z.2 η) +
    D * adjustment (prefixLaw η) (prefixWeight η) referenceSurvival (observed z) t

end FreeOrder.Upper.Pooling
end
