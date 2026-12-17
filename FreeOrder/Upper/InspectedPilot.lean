import FreeOrder.Upper.InspectedProcess
import FreeOrder.Upper.PilotSurvival

/-! The pilot's survival curve controls the deployed survival, including
the probability of surviving all main inspections. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock.TimeLaw
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main
variable {n k : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ}
    {ν : Fin n → Measure S} [∀ i, IsProbabilityMeasure (ν i)]

def pilotInspectionError (P : Instance n) (y : Reservoir n k) (b l θ K : ℝ) :=
  productError (l/2) K*squareMass P + (4*|θ-1| *P.totalFirstMoment+3*pilotError P y)/b

namespace InspectionBounds
variable {B : TimeLaw T ν} {P : Instance n} {y : Reservoir n k}
    {a b l θ δ η K t : ℝ} {D : Fin n → ℝ}
    (H : InspectionBounds B P y a b l θ δ η K D)
    (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hT : ∀ i, Measurable (T i))

include H hP hT in
theorem pilot_survival (hK : 0 ≤ K)
    (hd : tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y)
    (ht : t ∈ Icc (0:ℝ) 1) :
    let L := B.run P hP hT a H.meas
    let N := empiricalTail y a
    |alive L.c L.d (1-t)-flowSurvival N (threshold N b) t| ≤ pilotInspectionError P y b l θ K := by
  intro L N
  let Y := censored P a
  have hh := B.run_perturbation P hP hT H.meas H.ha H.cap (empiricalPath_measurable y a θ H.positive)
    (fun _ hu => inspection_path_lower y H.hl H.hb.1 H.mult.1 a hu.1)
    (fun _ _ => rfl) (fun _ hu => H.relevant hu) (half_pos H.hl) hK H.reserve
    (fun i _ hu => H.density_control hP i hu) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [sub_sub_cancel] at hh
  have hθ : |θ-1| ≤ 1/2 := by
    have he : 0 ≤ pilotError P y := integral_nonneg fun _ => abs_nonneg _
    have := H.positive
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ |θ| * (3*pilotError P y)/b)).trans H.deviation
  have hY := censored_bounded P a hP
  have hu := tilted_flow_distance (tail_supported Y hY) Y.tailCount_nonnegative
    Y.tailCount_antitone (empirical_integrable y a) (empirical_antitone y a)
    (empirical_nonneg y a) H.positive hθ ht.1
  have hM : Y.totalFirstMoment ≤ P.totalFirstMoment :=
    Finset.sum_le_sum (fun i _ => moment_censored_le P a i hP)
  refine (abs_sub_le _ (flowSurvival Y.tailCount (empiricalPath y a b θ) t) _).trans
    (add_le_add hh (hu.trans ?_))
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left ((intensity_bound Y hY).trans hM) (by positivity)) hd) H.positive.le

include H hP hT in
theorem terminal_survival (hK : 0 ≤ K)
    (hd : tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y)
    {ε : ℝ} (hnear :
      |flowSurvival (empiricalTail y a) (threshold (empiricalTail y a) b) 0 -
        (1-Cert.IID.Scalar.fraction)| ≤ ε) :
    let L := B.run P hP hT a H.meas
    1-Cert.IID.Scalar.fraction - (pilotInspectionError P y b l θ K + ε) ≤ alive L.c L.d 1 := by
  intro L
  have hh := H.pilot_survival hP hT hK hd (left_mem_Icc.mpr zero_le_one)
  rw [sub_zero] at hh
  linarith only [(abs_le.mp hh).1,(abs_le.mp hnear).1]

end InspectionBounds
end FreeOrder.Upper.Clock.TimeLaw
end
