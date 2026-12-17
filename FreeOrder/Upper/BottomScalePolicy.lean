import FreeOrder.Upper.BottomBlocks

/-! One fresh scale block followed by one fixed bounded learner.
All three sources of randomness are integrated over their actual product law. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Ranks
open scoped Classical
namespace FreeOrder.Upper.Bottom
variable {n k m : ℕ} (L : Learner n k)

theorem payoff_nonneg {S : Type} [MeasurableSpace S] (π : Plan n S) (P : Instance n)
    (ν : Measure S) [IsProbabilityMeasure ν] : 0 ≤ π.payoff P ν := by
  apply integral_nonneg_of_ae
  filter_upwards [(measurePreserving_fst (μ:=P.valuesLaw) (ν:=ν)).quasiMeasurePreserving.ae
    P.ae_nonnegative] with z hz
  apply Finset.sum_nonneg
  intro i _
  by_cases h : z ∈ π.selected i
  · rw [indicator_of_mem h]
    exact hz i
  rw [indicator_of_notMem h]

def withScale (b : ℝ) : Plan n (Reservoir n k × L.Seed) :=
  if b = 0 then (firstAbove 0).changeSeed (fun _ => ()) measurable_const
  else liftPlan L (1000*b)

theorem withScale_zero (P : Instance n) :
    (withScale L 0).payoff P (dataLaw L P) = (firstAbove 0).payoff P (Measure.dirac ()) := by
  have hp : MeasurePreserving (fun _ => ()) (dataLaw L P) (Measure.dirac ()) :=
    ⟨measurable_const, by simp⟩
  have h := (MeasurePreserving.id P.valuesLaw).prod hp
  have hh := integral_map (μ:=P.valuesLaw.prod (dataLaw L P)) h.measurable.aemeasurable
    (firstAbove (n:=n) 0).measurable_reward.aestronglyMeasurable
  rw [h.map_eq] at hh
  rw [withScale,if_pos rfl,Plan.payoff]
  simp_rw [Plan.changeSeed_reward]
  exact hh.symm

abbrev ScaleSeed (L : Learner n k) (m : ℕ) := ScaleData n m × (Reservoir n k × L.Seed)

def selectedSeed (hm : 1 ≤ m) (s : ScaleSeed L m) :=
  normalizeSeed L (1000 * scale hm s.1) s.2

theorem selectedSeed_measurable (hm : 1 ≤ m) : Measurable (selectedSeed L hm) := by
  have hs : Measurable (fun s : ScaleSeed L m => 1000 * scale hm s.1) :=
    ((measurable_scale hm).comp measurable_fst).const_mul _
  have hx (i : Fin n) (j : Fin k) : Measurable (fun s : ScaleSeed L m => s.2.1 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  exact (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    ((hx i j).min hs).div hs).prodMk (measurable_snd.comp measurable_snd)

def selectedInput (hm : 1 ≤ m) (z : Values n × ScaleSeed L m) :=
  normalizeInput L (1000 * scale hm z.2.1) (z.1,z.2.2)

theorem selectedInput_measurable (hm : 1 ≤ m) : Measurable (selectedInput L hm) := by
  have hs : Measurable (fun z : Values n × ScaleSeed L m => 1000 * scale hm z.2.1) :=
    ((measurable_scale hm).comp (measurable_fst.comp measurable_snd)).const_mul _
  exact (measurable_pi_lambda _ fun i =>
    (((measurable_pi_apply i).comp measurable_fst).min hs).div hs).prodMk
    ((selectedSeed_measurable L hm).comp measurable_snd)

def scalePlan (hm : 1 ≤ m) : Plan n (ScaleSeed L m) where
  rank s := (withScale L (scale hm s.1)).rank s.2
  accept s x i := (withScale L (scale hm s.1)).accept s.2 x i
  observable s := (withScale L (scale hm s.1)).observable s.2
  earlier i j := by
    let A : Set (ScaleSeed L m) := {s | scale hm s.1 = 0}
    have ha : MeasurableSet A := measurableSet_eq_fun
      ((measurable_scale hm).comp measurable_fst) measurable_const
    have h₀ : MeasurableSet {s : ScaleSeed L m | i < j} := by
      by_cases h : i < j <;> simp [h]
    have h₁ := (L.policy.earlier i j).preimage (selectedSeed_measurable L hm)
    convert (ha.inter h₀).union (ha.compl.inter h₁) using 1
    ext s
    by_cases h : scale hm s.1 = 0 <;> simp [A,withScale,h,Plan.changeSeed,liftPlan,firstAbove,selectedSeed]
  measurable i := by
    let A : Set (Values n × ScaleSeed L m) := {z | scale hm z.2.1 = 0}
    have ha : MeasurableSet A := measurableSet_eq_fun
      ((measurable_scale hm).comp (measurable_fst.comp measurable_snd)) measurable_const
    have h₀ : MeasurableSet {z : Values n × ScaleSeed L m | 0 < z.1 i} :=
      measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)
    have h₁ := (L.policy.measurable i).preimage (selectedInput_measurable L hm)
    convert (ha.inter h₀).union (ha.compl.inter h₁) using 1
    ext z
    by_cases h : scale hm z.2.1 = 0 <;>
      simp [A,withScale,h,Plan.changeSeed,liftPlan,firstAbove,selectedInput,normalizeInput]

def scaleLearner (hm : 1 ≤ m) : Learner n (m+k) :=
  pilotLearner m k (Sample.clocksLaw m) L.seedLaw (scalePlan L hm)

theorem scaleLearner_payoff (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hm : 1 ≤ m) :
    Integrable (fun z => (withScale L (scale hm z)).payoff P (dataLaw L P)) (scaleLaw P m) ∧
    (scaleLearner L hm).expectedReward P =
      ∫ z, (withScale L (scale hm z)).payoff P (dataLaw L P) ∂scaleLaw P m := by
  have he (d : ScaleData n m) : freezePilot (scalePlan L hm) d = withScale L (scale hm d) := by
    rfl
  have h := pilot_payoff P hP (Sample.clocksLaw m) L.seedLaw (scalePlan L hm)
  simp_rw [he] at h
  exact h


def boundedGuarantee (C ρ e T : ℝ) : Prop :=
  L.policy.TakesCap 1 ∧
  ∀ Z : Instance n, (∀ i, ∀ᵐ x ∂Z.law i, x ≤ 1) →
    1/1000000 ≤ Z.expectedMaximum → Z.expectedMaximum ≤ 5/1000 →
    Z.valuesLaw.real {x | Instance.maximum x = 1} ≤ 3/1000 →
    Z.positiveCount ≤ T →
    C * Z.expectedMaximum + ρ - e ≤ L.expectedReward Z ∧
    ∀ i, C + ρ - e ≤ L.policy.reachProbability Z (dataLaw L Z) i

theorem reliable_measurable (P : Instance n) :
    MeasurableSet {B | reliableScale P B} := by
  have h1 : Antitone (fun B => (maximumLaw P).real (Ioi B)) :=
    fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  have h2 : Antitone (fun B => (maximumLaw P).real (Ici B)) :=
    fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
  exact (measurableSet_le h1.measurable measurable_const).inter
    (measurableSet_le measurable_const h2.measurable)

theorem withScale_guarantee (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {C ρ e T : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ ρ) (he : 0 ≤ e) (hc : C+ρ ≤ 997/1000)
    (hT : P.positiveCount ≤ T) (hl : boundedGuarantee L C ρ e T)
    {B : ℝ} (hb : 0 ≤ B) (h : reliableScale P B) :
    (C+ρ-1000002*e)*P.expectedMaximum ≤ (withScale L B).payoff P (dataLaw L P) := by
  rcases hb.eq_or_lt with h0|hp
  · rw [← h0,withScale_zero]
    exact (mul_le_mul_of_nonneg_right (by linarith) P.expectedMaximum_nonnegative).trans
      (firstPositive_pay P hP (h0.symm ▸ h))
  let H := 1000*B
  have hH : 0 < H := by unfold H; positivity
  let Z := normalized P hH
  obtain ⟨hu,hcount,hm,hM,hatom,_⟩ := normalize_at_reliable_scale P hP h hp
  obtain ⟨hc',hq⟩ := hl.2 Z hu hm (hM.trans (by norm_num)) hatom (hcount.le.trans hT)
  rw [withScale,if_neg hp.ne']
  exact lift_guarantee L P hP h hp hH rfl hl.1 hC hr he hc' hq

theorem scaleLearner_guarantee (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hm : 1 ≤ m) {C ρ e T : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ ρ) (he : 0 ≤ e) (hc : C+ρ ≤ 997/1000)
    (hT : P.positiveCount ≤ T) (hl : boundedGuarantee L C ρ e T) :
    (C+ρ-1000002*e-2000000/m)*P.expectedMaximum ≤
      (scaleLearner L hm).expectedReward P := by
  obtain ⟨hi,heq⟩ := scaleLearner_payoff L P hP hm
  rw [heq]
  let A := {z : ScaleData n m | ¬ reliableScale P (scale hm z)}
  let μ := scaleLaw P m
  have hA : MeasurableSet A := ((reliable_measurable P).preimage (measurable_scale hm)).compl
  have hbad := scale_failure P hm
  have hM := P.expectedMaximum_nonnegative
  let u := (C+ρ-1000002*e)*P.expectedMaximum
  have hle := integral_mono ((integrable_const (μ:=μ) u).sub
      ((integrable_const P.expectedMaximum).indicator hA)) hi (fun z => by
    change u - A.indicator (fun _ => P.expectedMaximum) z ≤ _
    by_cases h : z ∈ A
    · rw [indicator_of_mem h]
      exact (sub_nonpos.mpr (mul_le_of_le_one_left hM (by linarith : C+ρ-1000002*e ≤ 1))).trans
        (payoff_nonneg _ _ _)
    rw [indicator_of_notMem h,sub_zero]
    exact withScale_guarantee L P hP hC hr he hc hT hl (scale_nonneg hm z) (not_not.mp h))
  simp only [Pi.sub_apply] at hle
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator hA),
    integral_const,probReal_univ,one_smul,integral_indicator_const _ hA,smul_eq_mul] at hle
  rw [sub_mul]
  exact (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hbad hM)).trans hle

end FreeOrder.Upper.Bottom
end
