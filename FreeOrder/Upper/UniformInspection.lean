import FreeOrder.Upper.InspectionLimits

/-! The main clock reach and the terminal reward follow simultaneously
from primitive pilot conditions at a single fixed tolerance. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock.TimeLaw
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main
local notation "C₀" => Cert.IID.Scalar.fraction
variable {n k : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ}
    {ν : Fin n → Measure S} [∀ i, IsProbabilityMeasure (ν i)]
variable {B : TimeLaw T ν} {P : Instance n} {y : Reservoir n k}
    {a b l θ δ η K ε e ξ p q A x τ : ℝ} {D : Fin n → ℝ}

theorem InspectionBounds.uniform (H : InspectionBounds B P y a b l θ δ η K D)
    (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hT : ∀ i, Measurable (T i))
    (limits : InspectionLimits l η K ξ p q x A τ ε)
    (hM : P.totalFirstMoment ≤ 6) (hK : 0 ≤ K) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hx : x ≤ l) (hA : 0 < A) (hξ : 0 < ξ)
    (hτ : B.τ = terminalSplit ξ) (he : terminalCoefficient-e ≤ terminalSplit ξ*(1-C₀-ξ/2))
    (hr : ∀ i, B.r i = reserveChance P i a x p q)
    (ha : 0 < a) (hroot : a = A*objective (empiricalTail y a) b)
    (hd : tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y)
    (hobj : objective (empiricalTail y a) b ≤ τ)
    (hpilot : pilotError P y ≤ τ) (hθ : |θ-1| ≤ τ) (hμ : ∀ i, moment P i ≤ τ) :
    let L := B.run P hP hT a H.meas
    (terminalCoefficient-e)*(∑ i, B.r i * moment P i) ≤ L.terminal ∧
    ∀ i, B.r i*C₀ + (1-B.r i)*(∫ t in (0:ℝ)..1, alive L.c L.d t) ≤
      (placement T hT a (inspectionPath y a b θ) H.meas).schedule.plan.reachProbability P
        (Measure.pi (draw ν)) i := by
  have ht : |θ| ≤ 2 := abs_le.mpr ⟨by linarith only [H.mult.1],
    by linarith only [H.mult.2,H.elevation.2]⟩
  obtain ⟨hQ,hE,hE'⟩ := inspection_costs P y hP hM H.hl H.hb.1 hK ht hpilot hθ hμ
  obtain ⟨hB,hB'⟩ := empirical_mass_bound P y hP hM H.hb.2 hd (hpilot.trans limits.small)
  have hnear := limits.terminal_limit _ b H.hb.1 a ha (empirical_integrable y a)
    (empirical_nonneg y a) (empirical_antitone y a) hB
    (fun _ hu => censor_flat _ ha.le hu) hroot hobj
  have hax : a ≤ x :=
    hroot.trans_le ((mul_le_mul_of_nonneg_left hobj hA.le).trans limits.cutoff)
  have hs := H.terminal_margin hP hT hK hd hnear ha hax (hx.trans H.hb.1) hA hroot hB
    hp hpq hr ((add_le_add (add_le_add hE' le_rfl) (add_le_add
      (mul_le_mul_of_nonneg_left hM hp) (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpilot (by norm_num : (0:ℝ) ≤ 3)))
        (hp.trans hpq)))).trans limits.terminal)
  have hcost : K*squareMass P ≤ B.τ*ξ/2 := by
    rw [hτ]
    exact (mul_le_mul_of_nonneg_left hQ hK).trans limits.caps
  refine H.guarantee hP hT hξ hτ he hcost hs
    (fun i => (mul_le_mul_of_nonneg_left (hμ i) hK).trans limits.means)
    (Ioc_subset_Icc_self limits.reach) ?_ ?_
  · intro i
    have hu : 2*|D i| *projectionNorm η ≤ K :=
      (le_add_of_nonneg_left (div_nonneg (by norm_num : (0:ℝ) ≤ 2/5) H.hl.le)).trans (H.norm i)
    exact (mul_le_mul_of_nonneg_right hu limits.reach.1.le).trans limits.factor
  intro t ht'
  let Y := censored P a
  have hY := censored_bounded P a hP
  have hv := limits.prefix_limit _ b H.hb.1 (tail_supported Y hY) Y.tailCount_nonnegative
    Y.tailCount_antitone (fun _ h => tail_vanishes Y hY h.le) hB'
    (objective_small P y hP H.positive hd hpilot hobj) t ht'
  exact (add_le_add hv (hE.trans limits.error)).trans_eq (add_halves _)

end FreeOrder.Upper.Clock.TimeLaw
end
