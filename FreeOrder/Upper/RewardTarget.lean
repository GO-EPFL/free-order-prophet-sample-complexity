import FreeOrder.Upper.BottomNearEstimate
import FreeOrder.Upper.RewardWindow

/-! The aggregate correction before subtracting the duration bonus. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main FreeOrder.Upper.Bottom
namespace FreeOrder.Upper.Clock.Design
open TimeLaw
local notation "C₀" => Cert.IID.Scalar.fraction

def RewardTarget {l : ℝ} (D : Design l) : Prop :=
  ∃ τ ∈ Ioc (0:ℝ) D.τ,
    ∀ {n m : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ} {ν : Fin n → Measure S}
      [∀ i, IsProbabilityMeasure (ν i)] (B : TimeLaw T ν) (P : Instance n) (y : Reservoir n m)
      {a b θ : ℝ} (hP : domain P m) (hT : ∀ i, Measurable (T i))
      (H : InspectionBounds B P y a b l θ D.δ D.η D.K (D.amplitude P)),
      P.totalFirstMoment ≤ 6 → (∀ i, moment P i ≤ τ) →
      pilotError P y ≤ τ → |θ-1| ≤ τ →
      0 < a → a = D.A*objective (empiricalTail y a) b → objective (empiricalTail y a) b ≤ τ →
      tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y →
      (∀ i, B.r i = reserveChance P i a D.x D.p D.q) →
      let L := B.run P hP.1 hT a H.meas
      let Y := censored P a
      (terminalCoefficient-D.e)*(∑ i, reserveChance P i a D.x D.p D.q * moment P i) ≤ L.terminal →
      threshold Y.tailCount b 1 + D.κ/2*squareMass P +
        C₀*(∫ t in Icc D.x 1, poissonCDF Y t * (∑ i, (tail Y t i)^2)/2) +
        K₂ l*cappedMass Y D.x - 2*deployedLoss P y a b θ ≤
      (placement T hT a (inspectionPath y a b θ) H.meas).schedule.plan.payoff P
        (Measure.pi (TimeLaw.draw ν)) + b*(∫ t in (0:ℝ)..1, alive L.c L.d t)

end FreeOrder.Upper.Clock.Design
end
