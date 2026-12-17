import FreeOrder.Upper.InspectedProcess

/-! The reach comparison for the full main block under the actual
deployed inspection law. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock.TimeLaw.InspectionBounds
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main
variable {n k : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ}
    {ν : Fin n → Measure S}
variable {B : TimeLaw T ν} {P : Instance n} {y : Reservoir n k}
    {a b l θ δ η K t ε : ℝ} {D : Fin n → ℝ}
    (H : InspectionBounds B P y a b l θ δ η K D)
    (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hT : ∀ i, Measurable (T i))

include H hP in
lemma density_lower (i : Fin n) (hi : K*moment P i ≤ 1/1000) (ht : t ∈ Icc (0:ℝ) 1) :
    999/1000 ≤ B.ρ i t := by
  linarith only [(abs_le.mp (H.density_control hP i ht)).1,hi]

variable [∀ i, IsProbabilityMeasure (ν i)]
include H hP hT in
lemma cumulative_nonneg (i : Fin n) (hi : K*moment P i ≤ 1/1000) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ cumulative (B.run P hP hT a H.meas).d i t := by
  refine intervalIntegral.integral_nonneg ht.1 ?_
  intro u hu
  have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans ht.2⟩
  rw [B.run_rate P hP hT H.meas H.ha H.cap hu' (H.relevant hu') i]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (B.reserve i).2)
    ((by norm_num : (0:ℝ) ≤ 999/1000).trans (H.density_lower hP i hi hu'))) measureReal_nonneg

include H hP hT in
theorem reach (i : Fin n) (hi : K*moment P i ≤ 1/1000)
    (he : ε ∈ Icc (0:ℝ) (1/1000)) (hsmall : 2*|D i| *projectionNorm η*ε ≤ 1/100)
    (hclose : ∀ t ∈ Icc η 1,
      |flowSurvival (censored P a).tailCount (threshold (censored P a).tailCount b) t -
        referenceSurvival t| + inspectionError P y b l θ K ≤ ε) :
    let L := B.run P hP hT a H.meas
    (∫ t in (0:ℝ)..1, alive L.c L.d t) ≤
      ∫ t in (0:ℝ)..1, omitOne L.c L.d i t * B.ρ i t := by
  intro L
  let Y := censored P a
  let X := empiricalPath y a b (1+δ)
  have hX := empiricalPath_measurable y a (1+δ) H.positive
  have hlow (t : ℝ) (ht : t ∈ Icc η 1) : 0 ≤ X t := by
    have h := H.hη.1.trans ht.1
    exact (mul_nonneg H.hl.le h).trans (raised_path_lower y H.hl H.hb.1 H.elevation.1 a h)
  have hs (t : ℝ) (ht : t ∈ Icc η 1) : 1-t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ (H.hη.1.trans ht.1)⟩
  have ha (t : ℝ) (ht : t ∈ Icc η 1) :
      |alive L.c L.d (1-t) - referenceSurvival t| ≤ ε := by
    have hh := H.survival_bound hP hT (H.coefficient_nonneg i)
      (show t ∈ Icc (0:ℝ) 1 from ⟨H.hη.1.trans ht.1,ht.2⟩)
    exact (abs_sub_le _ (flowSurvival Y.tailCount (threshold Y.tailCount b) t) _).trans
      ((add_le_add hh le_rfl).trans ((add_comm _ _).trans_le (hclose t ht)))
  have hqual (u : ℝ) (hu : u ∈ Ioo (0:ℝ) (1-η)) :
      997/1000 * tail Y (X (1-u)) i ≤ L.d i u := by
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.le.trans (sub_le_self _ H.hη.1)⟩
    exact qualification_lower Y i (inspect_below_raised y H.positive H.mult.2 a hu')
      (H.density_lower hP i hi hu') ((H.reserve i).trans hi)
      (B.run_rate P hP hT H.meas H.ha H.cap hu' (H.relevant hu') i)
  refine (main_reach Y i L.c L.d (censored_bounded P a hP) H.window hX hlow
    L.hd (B.density i) (fun _ h => B.run_unit P hP hT H.meas a h)
    (L.cap i).1 (fun _ h => H.cumulative_nonneg hP hT i hi h) he ha hsmall (H.tilt i)
    (fun t ht => H.density_lower hP i hi (hs t ht)) (fun u hu => H.outside i u ⟨hu.1,hu.2.le⟩)
    hqual).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro t _
  exact mul_comm _ _

end FreeOrder.Upper.Clock.TimeLaw.InspectionBounds
end
