import FreeOrder.Upper.DesignModel
import FreeOrder.Upper.BottomFarPilot

/-! Duration at multiplier one. The lower endpoint test is applied to
the censored empirical intensity, not to the uncensored pilot. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock.TimeLaw
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main
local notation "C₀" => Cert.IID.Scalar.fraction
variable {n k : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ}
    {ν : Fin n → Measure S} [∀ i, IsProbabilityMeasure (ν i)]
variable {B : TimeLaw T ν} {P : Instance n} {y : Reservoir n k}
    {a b l θ δ η K t : ℝ} {D : Fin n → ℝ}

theorem InspectionBounds.duration_error (H : InspectionBounds B P y a b l 1 δ η K D)
    (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hT : ∀ i, Measurable (T i)) (hK : 0 ≤ K)
    (hd : tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y)
    (hC : (∫ u in Icc (0:ℝ) 1, flowSurvival (empiricalTail y a)
      (threshold (empiricalTail y a) b) u) = C₀) :
    let L := B.run P hP hT a H.meas
    |(∫ t in (0:ℝ)..1, alive L.c L.d t)-C₀| ≤
      productError (l/2) K*squareMass P + 3*pilotError P y/l := by
  intro L
  let N := empiricalTail y a
  let v := threshold N b
  let E := pilotInspectionError P y b l 1 K
  have hi : ContinuousOn (fun t => alive L.c L.d (1-t)) (Icc (0:ℝ) 1) := by
    have ha : ContinuousOn (alive L.c L.d) (uIcc (0:ℝ) 1) :=
      (ac_survival L.c L.d L.hd Finset.univ).continuousOn
    rw [uIcc_of_le zero_le_one] at ha
    exact ha.comp (continuous_const.sub continuous_id).continuousOn
      (fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
  have hj : ContinuousOn (flowSurvival N v) (Icc (0:ℝ) 1) := by
    have hN := empirical_integrable y a
    have hn := empirical_nonneg y a
    obtain ⟨hc,_,hz,_,hder⟩ := threshold_flow hN hn H.positive
    have hh : Continuous (fun t => comparisonRate N b (v 1)/comparisonRate N b (v t)) :=
      continuous_const.div ((rate_continuous hN b).comp hc)
        (fun _ => (H.positive.trans_le (rate_lower hn _ _)).ne')
    exact hh.continuousOn.congr fun _ ht =>
      survival_identity hN hn (empirical_antitone y a) H.positive hc hz hder ht
  have he : (∫ t in Icc (0:ℝ) 1, alive L.c L.d (1-t)) = ∫ t in (0:ℝ)..1, alive L.c L.d t := by
    rw [reverse_integral _ zero_le_one,sub_zero]
  rw [← he,← hC,← integral_sub hi.integrableOn_Icc hj.integrableOn_Icc]
  have ht := setIntegral_mono_on (hi.integrableOn_Icc.sub' hj.integrableOn_Icc).abs
    (integrable_const E (μ:=volume.restrict (Icc (0:ℝ) 1))) measurableSet_Icc
    (fun _ hu => H.pilot_survival hP hT hK hd hu)
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left zero_le_one,one_smul] at ht
  refine abs_integral_le_integral_abs.trans (ht.trans ?_)
  dsimp only [E,pilotInspectionError]
  rw [sub_self,abs_zero,mul_zero,zero_mul,zero_add]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left
    (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)) H.hl H.hb.1)

theorem empirical_duration (hl : FreeOrder.Upper.Small.Far.RateFloor l)
    (hy : ∀ i j, y i j ≤ 1)
    (hM : (∫ t in Ioi 0, pilotTail y t) ≤ 7)
    (hlo : 1/4000000+2*a ≤ poissonValue (pilotTail y))
    (hhi : poissonValue (pilotTail y) ≤ 1/100)
    (ha : 0 ≤ a)
    (hopt : b = optimalRate (empiricalTail y a) l (1/4))
    (hs : objective (empiricalTail y a) b < 4*l) :
    (∫ u in Icc (0:ℝ) 1, flowSurvival (empiricalTail y a)
      (threshold (empiricalTail y a) b) u) = C₀ := by
  subst b
  have hn := pilot_nonneg y
  have hm := pilot_antitone y
  have hi := pilot_integrable y
  have hdom (t : ℝ) : empiricalTail y a t ≤ pilotTail y t := censor_dom hn hm a t
  have hzero (t : ℝ) (ht : 1 < t) : empiricalTail y a t = 0 :=
    le_antisymm ((hdom t).trans_eq (FreeOrder.Upper.Small.Far.pilot_zero y hy t ht))
      (empirical_nonneg y a t)
  have hs' := (minimizing_rate (empirical_integrable y a) (empirical_nonneg y a)
    hl.1 (hl.2.1.le.trans (by norm_num : (1:ℝ)/100 ≤ 1/4))).2.1
  have hlow : 1/4000000 ≤ poissonValue (empiricalTail y a) := by
    have hc := (poisson_censor_price hi hn hm ha).trans
      (mul_le_of_le_one_right (by positivity : 0 ≤ 2*a)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hn _))))
    unfold empiricalTail
    linarith only [hc,hlo]
  exact ((hl.2.2 _ (empirical_integrable y a) (empirical_nonneg y a)
    (empirical_antitone y a) hzero ((integral_mono (empirical_integrable y a) hi hdom).trans hM)
    hlow ((empirical_value_mono y a).trans hhi)).2.2 (hs'.symm.trans_lt hs)).2

end FreeOrder.Upper.Clock.TimeLaw
end
