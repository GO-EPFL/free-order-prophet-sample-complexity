import FreeOrder.Upper.TrainedInspection
import FreeOrder.Upper.SplitClock

/-! Instantiate the comparison with the sampling rule obtained from
the main density and the two independent reserve coins. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
open scoped Topology
namespace FreeOrder.Upper.Clock
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main TimeLaw
variable {n k m : ℕ} (P : Instance n) (y : Reservoir n k)
    {a b l θ δ η K ε ξ p q x A τ ζ r : ℝ}

theorem amplitude_window (m : ℕ) (ζ : ℝ) (hr : 0 < r) :
    ∃ d > 0, ∀ s ∈ Icc (0:ℝ) d, |ζ*amplification m s-ζ*m| < r := by
  have hc : ContinuousAt (fun s => ζ*amplification m s) 0 :=
    (continuous_const.mul (amp_continuous m)).continuousAt
  obtain ⟨u,hu,hh⟩ := Metric.continuousAt_iff.mp hc r hr
  refine ⟨u/2,half_pos hu,?_⟩
  intro s hs
  have h := hh (show dist s (0:ℝ) < u by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    exact hs.2.trans_lt (half_lt_self hu))
  simpa only [Real.dist_eq,amp_at_zero] using h

variable (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1)
    (ha : 0 ≤ a) (hax : 2*a ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q*x ≤ 1)
    (hξ : 0 < ξ) (hb : 0 < b) (hη : η ∈ Ico (0:ℝ) 1)
    (hζ : |ζ| * (projectionNorm η*2) ≤ 1/5) (δ : ℝ)
    (F : Draws m × unitInterval → ℝ) (hF : Measurable F)
    (havg : ∀ i (g : ℝ → ℝ), Measurable g → (∀ t, g t ∈ Icc (0:ℝ) 1) →
      (∫ z, g (F z) ∂(drawLaw P i m).prod volume) =
        ∫ t in (0:ℝ)..1, g t * meanDensity P i m η a ζ (empiricalPath y a b (1+δ)) t)

include hP ha hax hp hpq hq hξ hb hη hζ hF havg in
def trainedModel :
    TimeLaw (fun _ : Fin n => reservedTime a x p q (terminalSplit ξ) F)
      (fun i => timeDraw P i ((drawLaw P i m).prod volume)) :=
  timeModel P hP ha hax hp hpq hq (terminalSplit_unit hξ.le)
    (fun i => (drawLaw P i m).prod volume) (fun _ => F) (fun _ => hF)
    (fun i => meanDensity P i m η a ζ (empiricalPath y a b (1+δ)))
    (fun i => mean_int P i m a hη (empiricalPath_measurable y a (1+δ) hb) hζ) havg

theorem trainedModel_bounds
    (limits : InspectionLimits l η K ξ p q x A τ ε)
    (hcap : 2*a < 1) (hl : 0 < l) (hbl : b ∈ Icc l (1/4))
    (hδ : δ ∈ Icc (0:ℝ) 1) (hη' : η ∈ Icc (0:ℝ) (1/100))
    (hm : θ ∈ Icc (1/2) (1+δ)) (hθ : |θ-1| ≤ τ) (hqK : q ≤ K)
    (hK : 2/5/l+2*(|ζ| *m)*projectionNorm η ≤ K)
    (hM : poissonValue (pilotTail y) ≤ 1/100) (hD : pilotError P y ≤ τ)
    (hpilot : ∀ u ∈ Icc (0:ℝ) 1, |threshold (empiricalTail y a) b u -
      threshold (censored P a).tailCount b u| ≤ 3*pilotError P y*u) :
    InspectionBounds (trainedModel P y hP ha hax hp hpq hq hξ hb hη hζ δ F hF havg)
      P y a b l θ δ η K (fun i => ζ*amplification m (moment P i)) :=
  TimeLaw.trained_bounds _ hP limits ha hcap hl hbl hδ hη' hm hθ hp hpq
    (by linarith only [ha,hax]) hqK hK hζ hM hD hpilot (fun _ => rfl) (fun _ => rfl)

end FreeOrder.Upper.Clock
end
