import FreeOrder.Upper.InspectionPath

/-! Verification of the deployed inspection density on the good pilot
event. The error bound covers every time, including both endpoints. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock.TimeLaw
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main
variable {n k : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ}
    {ν : Fin n → Measure S}

structure InspectionBounds (B : TimeLaw T ν) (P : Instance n) (y : Reservoir n k)
    (a b l θ δ η K : ℝ) (D : Fin n → ℝ) : Prop where
  ha : 0 ≤ a
  cap : 2*a < 1
  hl : 0 < l
  hb : b ∈ Icc l (1/4)
  mult : θ ∈ Icc (1/2) (1+δ)
  elevation : δ ∈ Icc (0:ℝ) 1
  window : η ∈ Icc (0:ℝ) (1/100)
  small : poissonValue (empiricalTail y a) ≤ 1/100
  pilot : ∀ u ∈ Icc (0:ℝ) 1, |threshold (empiricalTail y a) b u -
    threshold (censored P a).tailCount b u| ≤ 3*pilotError P y*u
  deviation : relativeDeviation P y b θ ≤ 1/2
  norm : ∀ i, 2/5/l+2*|D i| *projectionNorm η ≤ K
  reserve : ∀ i, B.r i ≤ K*moment P i
  tilt : ∀ i, ∀ t ∈ Icc η 1,
    B.ρ i (1-t) = 1 + raisedTilt (censored P a) i (empiricalPath y a b (1+δ)) η (D i) t
  outside : ∀ i, ∀ u ∈ Ioc (1-η) 1, B.ρ i u = 1

def inspectionError (P : Instance n) (y : Reservoir n k) (b l θ K : ℝ) :=
  productError (l/2) K*squareMass P + 4*relativeDeviation P y b θ*P.totalFirstMoment/b

namespace InspectionBounds
variable {B : TimeLaw T ν} {P : Instance n} {y : Reservoir n k}
    {a b l θ δ η K t : ℝ} {D : Fin n → ℝ}
    (H : InspectionBounds B P y a b l θ δ η K D)
    (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hT : ∀ i, Measurable (T i))

include H in
lemma positive : 0 < b := H.hl.trans_le H.hb.1

include H in
lemma hη : η ∈ Ico (0:ℝ) 1 := ⟨H.window.1,H.window.2.trans_lt (by norm_num)⟩

include H in
lemma relevant (ht : t ∈ Icc (0:ℝ) 1) : inspectionPath y a b θ t ∈ Ico (0:ℝ) 1 :=
  inspection_range y ⟨H.positive,H.hb.2⟩ ⟨by linarith only [H.mult.1],
    by linarith only [H.mult.2,H.elevation.2]⟩ H.small ht

include H hP in
lemma density_control (i : Fin n) (ht : t ∈ Icc (0:ℝ) 1) :
    |B.ρ i t-1| ≤ K*moment P i :=
  empirical_density P y hP H.hl H.hb.1 H.elevation.1 H.hη H.norm H.tilt H.outside i ht

include H in
lemma coefficient_nonneg (i : Fin n) : 0 ≤ K := by
  have h := zero_le_one.trans (projectionNorm_one H.hη)
  have := H.hl
  exact le_trans (by positivity) (H.norm i)

include H in
lemma meas : Measurable (inspectionPath y a b θ) := inspection_measurable y a θ H.positive

variable [∀ i, IsProbabilityMeasure (ν i)]
include H hP hT in
theorem survival_bound (hK : 0 ≤ K) (ht : t ∈ Icc (0:ℝ) 1) :
    let L := B.run P hP hT a H.meas
    let N := (censored P a).tailCount
    |alive L.c L.d (1-t)-flowSurvival N (threshold N b) t| ≤ inspectionError P y b l θ K := by
  intro L N
  have hh := B.run_perturbation P hP hT H.meas H.ha H.cap (empiricalPath_measurable y a θ H.positive)
    (fun _ hu => inspection_path_lower y H.hl H.hb.1 H.mult.1 a hu.1)
    (fun _ _ => rfl) (fun _ hu => H.relevant hu) (half_pos H.hl) hK H.reserve
    (fun i _ hu => H.density_control hP i hu) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [sub_sub_cancel] at hh
  exact (abs_sub_le _ (flowSurvival N (empiricalPath y a b θ) t) _).trans
    (add_le_add hh (empirical_survival P y hP H.positive H.pilot H.deviation ht.1))

end InspectionBounds
end FreeOrder.Upper.Clock.TimeLaw
end
