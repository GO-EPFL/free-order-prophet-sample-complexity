import FreeOrder.Upper.BottomNearCal
import FreeOrder.Upper.DesignModel
import FreeOrder.Upper.PilotDevice

/-! Local reward estimate required after all calibration and sampling
arguments. The threshold multiplier is fixed, and the realized duration
remains affine in the conclusion. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main FreeOrder.Upper.Clock.TimeLaw
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Near
local notation "C₀" => Cert.IID.Scalar.fraction

def Estimate {l : ℝ} (G : Design l) : Prop :=
  ∃ K τ : ℝ, 0 < K ∧ 0 < τ ∧
    ∀ {n m : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ} {ν : Fin n → Measure S}
      [∀ i, IsProbabilityMeasure (ν i)] (B : TimeLaw T ν) (P : Instance n) (y : Reservoir n m)
      {a b θ : ℝ} (hP : domain P m) (hT : ∀ i, Measurable (T i))
      (H : InspectionBounds B P y a b l θ G.δ G.η G.K (G.amplitude P)),
      P.totalFirstMoment ≤ 6 → (∀ i, moment P i ≤ τ) →
      pilotError P y ≤ τ → |θ-1| ≤ τ →
      0 < a → a = G.A*objective (empiricalTail y a) b → objective (empiricalTail y a) b ≤ τ →
      tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y →
      deployedLoss P y a b θ ≤ (8/b)*(72*(pilotError P y)^2 / b^2 + 2*(θ-1)^2)*P.totalFirstMoment →
      B.τ = terminalSplit G.ξ →
      (∀ i, B.r i = reserveChance P i a G.x G.p G.q) →
      (∀ i, B.ρ i = meanDensity P i G.m G.η a G.ζ (empiricalPath y a b (1+G.δ))) →
      let L := B.run P hP.1 hT a H.meas
      (terminalCoefficient-G.e)*(∑ i, reserveChance P i a G.x G.p G.q * moment P i) ≤ L.terminal →
      C₀*P.expectedMaximum + G.κ/4*energy P - K*(pilotError P y)^2 - K*(θ-1)^2 +
          b*(C₀ - ∫ t in (0:ℝ)..1, alive L.c L.d t) ≤
        (placement T hT a (inspectionPath y a b θ) H.meas).schedule.plan.payoff P
          (Measure.pi (TimeLaw.draw ν))

end FreeOrder.Upper.Small.Near
end
