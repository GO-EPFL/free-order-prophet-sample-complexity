import FreeOrder.Upper.InspectionDuration

/-! A positive survival floor for all checkpoints. The score at the zero
profile forces the chosen terminal split to give positive terminal income. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main TimeLaw
local notation "C₀" => Cert.IID.Scalar.fraction
variable {l a b θ : ℝ} {n k : ℕ}
    {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ} {ν : Fin n → Measure S}

namespace Design
variable (D : Design l)

theorem xi_small (hl : l ≤ 1/4) : D.ξ ≤ 2 := by
  have hzero : (fun _ : ℝ => (0:ℝ)) ∈ profiles := by
    simp [profiles]
  let z : State := ((⟨fun _ => 0,hzero⟩,l),1,0,0)
  have hz : z ∈ admissible l D.x := by
    simp [z,admissible,SupportsTail]; simpa only [one_div] using hl
  have hh := D.score 0 ⟨le_rfl,D.hτ.le⟩ z hz
  simp [z,elevatedScore,liftPair,crossBase,crossProjection,observed,weightedProfile,
    profileLoss,profileTail] at hh
  have hpos : 0 < terminalCoefficient-D.e := pos_of_mul_pos_right (D.hκ.1.trans_le hh) D.hp.1.le
  have hs := hpos.trans_le D.split
  have ht := pos_of_mul_pos_right hs (terminalSplit_unit D.hξ.le).1
  linarith only [ht,fraction_pos]

variable [∀ i, IsProbabilityMeasure (ν i)]
variable (B : TimeLaw T ν) (P : Instance n) (y : Reservoir n k)

theorem alive_lower (H : InspectionBounds B P y a b l θ D.δ D.η D.K (D.amplitude P))
    (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hT : ∀ i, Measurable (T i))
    (hM : P.totalFirstMoment ≤ 6)
    (ha : 0 < a) (hroot : a = D.A*objective (empiricalTail y a) b)
    (hd : tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y)
    (hobj : objective (empiricalTail y a) b ≤ D.τ)
    (hpilot : pilotError P y ≤ D.τ) (hθ : |θ-1| ≤ D.τ) (hμ : ∀ i, moment P i ≤ D.τ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let L := B.run P hP hT a H.meas
    1/10 ≤ alive L.c L.d t := by
  intro L
  have hθ' : |θ| ≤ 2 := abs_le.mpr ⟨by linarith only [H.mult.1],
    by linarith only [H.mult.2,H.elevation.2]⟩
  have hcost := (inspection_costs P y hP hM D.hl H.hb.1 D.positive_K.le hθ'
    hpilot hθ hμ).2.2.trans D.limits.error
  have hB := (empirical_mass_bound P y hP hM H.hb.2 hd (hpilot.trans D.limits.small)).1
  let N := empiricalTail y a
  let v := threshold N b
  have hN := empirical_integrable y a
  have hn := empirical_nonneg y a
  have hm := empirical_antitone y a
  have hnear := D.limits.terminal_limit N b H.hb.1 a ha hN hn hm hB
    (fun _ hu => censor_flat _ ha.le hu) hroot hobj
  have hprev : flowSurvival N v 0 ≤ flowSurvival N v (1-t) := by
    have hi : IntegrableOn (fun u => N (v u)) (Icc 0 1) :=
      ((hm.comp_monotone (threshold_flow hN hn H.positive).2.1.monotone).antitoneOn
        _).integrableOn_isCompact isCompact_Icc
    exact Real.exp_le_exp.mpr (neg_le_neg (setIntegral_mono_set hi
      (Filter.Eventually.of_forall fun _ => hn _) (Icc_subset_Icc (sub_nonneg.mpr ht.2)
        le_rfl).eventuallyLE))
  have hh := H.pilot_survival hP hT D.positive_K.le hd
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [sub_sub_cancel] at hh
  change |alive L.c L.d t - flowSurvival N v (1-t)| ≤ _ at hh
  change |flowSurvival N v 0 - (1-C₀)| ≤ _ at hnear
  linarith only [(abs_le.mp hh).1,(abs_le.mp hnear).1,hcost,hprev,D.limits.reach.2,
    D.xi_small (H.hb.1.trans H.hb.2),Cert.IID.Scalar.fractionBounds.2]

end Design
end FreeOrder.Upper.Clock
end
