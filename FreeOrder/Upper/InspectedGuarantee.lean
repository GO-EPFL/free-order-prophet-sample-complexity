import FreeOrder.Upper.InspectedReach
import FreeOrder.Upper.InspectedPilot
import FreeOrder.Upper.ReserveMass

/-! The reach guarantee keeps the duration affine. This lets the
checkpoint calibration average over the chosen multiplier. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock.TimeLaw
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main
local notation "C₀" => Cert.IID.Scalar.fraction
variable {n k : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ}
    {ν : Fin n → Measure S}

def terminalSplit (ξ : ℝ) := (1-C₀)/(C₀+ξ)

lemma terminalSplit_unit {ξ : ℝ} (hξ : 0 ≤ ξ) : terminalSplit ξ ∈ Icc (0:ℝ) 1 := by
  have hh := add_pos_of_pos_of_nonneg fraction_pos hξ
  exact ⟨div_nonneg (sub_nonneg.mpr fraction_lt.le) hh.le,(div_le_one hh).mpr
    (by linarith only [Cert.IID.Scalar.fractionBounds.1,hξ])⟩

lemma terminalSplit_margin {e : ℝ} (he : 0 < e) :
    ∃ ξ > 0, terminalCoefficient-e ≤ terminalSplit ξ*(1-C₀-ξ/2) := by
  let f := fun ξ => terminalSplit ξ*(1-C₀-ξ/2)
  have hc : ContinuousAt f 0 :=
    (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (by simpa using fraction_pos.ne')).mul (continuousAt_const.sub (continuousAt_id.div_const _))
  have hf : f 0 = terminalCoefficient := by unfold f terminalSplit terminalCoefficient; ring
  have h := hc.eventually (lt_mem_nhds (show terminalCoefficient-e < f 0 by
    rw [hf]; exact sub_lt_self _ he))
  have hr : ∀ᶠ ξ in nhdsWithin (0:ℝ) (Ioi 0), 0 < ξ ∧ terminalCoefficient-e ≤ f ξ :=
    Filter.Eventually.and self_mem_nhdsWithin (h.filter_mono nhdsWithin_le_nhds |>.mono fun _ hu => hu.le)
  exact hr.exists

namespace InspectionBounds
variable {B : TimeLaw T ν} {P : Instance n} {y : Reservoir n k}
    {a b l θ δ η K ε e ξ p q A x M σ : ℝ} {D : Fin n → ℝ}
    (H : InspectionBounds B P y a b l θ δ η K D)
    (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hT : ∀ i, Measurable (T i))

variable [∀ i, IsProbabilityMeasure (ν i)]

include H hP hT in
theorem terminal_margin (hK : 0 ≤ K)
    (hd : tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y)
    (hnear : |flowSurvival (empiricalTail y a) (threshold (empiricalTail y a) b) 0 -
      (1-C₀)| ≤ σ)
    (ha : 0 < a) (hax : a ≤ x) (hx : x ≤ b) (hA : 0 < A)
    (hroot : a = A*objective (empiricalTail y a) b)
    (hM : b + (∫ t in Ioi 0, empiricalTail y a t) ≤ M)
    (hp : 0 ≤ p) (hpq : p ≤ q)
    (hr : ∀ i, B.r i = reserveChance P i a x p q)
    (hs : pilotInspectionError P y b l θ K + σ +
      (p*P.totalFirstMoment+q*(32*M/A+smallRemainder M x+3*pilotError P y)) ≤ ξ/2) :
    let L := B.run P hP hT a H.meas
    1-C₀-ξ/2 ≤ alive L.c L.d 1 - ∑ i, B.r i := by
  intro L
  have h := H.terminal_survival hP hT hK hd hnear
  have hsum := reserve_mass P y hP ha hax hx hA hroot hM hd hp hpq
  simp_rw [hr]
  linarith only [h,hsum,hs]

include H hP hT in
theorem guarantee (hξ : 0 < ξ) (hτ : B.τ = terminalSplit ξ)
    (he : terminalCoefficient-e ≤ terminalSplit ξ*(1-C₀-ξ/2))
    (hcap : K*squareMass P ≤ B.τ*ξ/2)
    (hterminal : let L := B.run P hP hT a H.meas
                 1-C₀-ξ/2 ≤ alive L.c L.d 1 - ∑ i, B.r i)
    (hi : ∀ i, K*moment P i ≤ 1/1000) (hε : ε ∈ Icc (0:ℝ) (1/1000))
    (hsmall : ∀ i, 2*|D i| *projectionNorm η*ε ≤ 1/100)
    (hclose : ∀ t ∈ Icc η 1,
      |flowSurvival (censored P a).tailCount (threshold (censored P a).tailCount b) t -
        referenceSurvival t| + inspectionError P y b l θ K ≤ ε) :
    let L := B.run P hP hT a H.meas
    (terminalCoefficient-e)*(∑ i, B.r i * moment P i) ≤ L.terminal ∧
    ∀ i, B.r i*C₀ + (1-B.r i)*(∫ t in (0:ℝ)..1, alive L.c L.d t) ≤
      (placement T hT a (inspectionPath y a b θ) H.meas).schedule.plan.reachProbability P
        (Measure.pi (draw ν)) i := by
  intro L
  have hz : 1-C₀-ξ/2 ≤ alive L.c L.d 1 - ∑ i, L.r i := hterminal
  have hc : (∑ i, L.c i) ≤ L.τ*ξ/2 := by
    refine le_trans ?_ hcap
    rw [squareMass,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (B.cap_cost P hP hT H.meas H.reserve a i).2
  have ht : L.τ = terminalSplit ξ := hτ
  constructor
  · have hE : terminalCoefficient-e ≤ L.τ*(1-C₀-ξ/2) := by rw [ht]; exact he
    exact (mul_le_mul_of_nonneg_right hE (Finset.sum_nonneg (fun i _ =>
      mul_nonneg (L.reserve i).1 (L.nonneg i)))).trans (L.terminal_lower hz)
  intro i
  rw [L.reach_exact]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (L.reserve_bound ⟨fraction_pos.le,fraction_lt.le⟩ hξ ht hc hz i) (B.reserve i).1)
    (mul_le_mul_of_nonneg_left (H.reach hP hT i (hi i) hε (hsmall i) hclose)
      (sub_nonneg.mpr (B.reserve i).2))

end InspectionBounds
end FreeOrder.Upper.Clock.TimeLaw
end
