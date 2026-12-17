import FreeOrder.Upper.InspectionDuration

/-! A small deletion does not force the empirical Poisson optimum to
the lower endpoint of the bonus interval. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock.TimeLaw
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main FreeOrder.Upper.Bottom FreeOrder.Upper.Small
local notation "C₀" => Cert.IID.Scalar.fraction
variable {n k : ℕ} {l a b : ℝ}

theorem empirical_duration_of_domain (P : Instance n) (y : Reservoir n k)
    (hl : FreeOrder.Upper.Small.Far.RateFloor l) (hP : domain P k) (hM : P.totalFirstMoment ≤ 6)
    (hy : ∀ i j, y i j ≤ 1) (hD : pilotError P y ≤ 1/4000000)
    (hQ : energy P ≤ (1/8000000:ℝ)^2) (ha : 0 ≤ a) (ha' : 2*a ≤ 1/4000000)
    (hopt : b = optimalRate (empiricalTail y a) l (1/4))
    (hs : objective (empiricalTail y a) b < 4*l) :
    (∫ u in Icc (0:ℝ) 1, flowSurvival (empiricalTail y a)
      (threshold (empiricalTail y a) b) u) = C₀ := by
  obtain ⟨hm,_,hu,he⟩ := FreeOrder.Upper.Small.Far.pilot_regular P y hP hM hy hD hQ
  have hq : Real.sqrt (energy P) ≤ 1/8000000 := Real.sqrt_le_iff.mpr ⟨by norm_num,hQ⟩
  exact empirical_duration hl hy hm (by linarith only [hP.2.1,hD,he,hq,ha']) hu ha hopt hs

end FreeOrder.Upper.Clock.TimeLaw
end
