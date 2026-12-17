import FreeOrder.Upper.BottomScalePolicy

/-! Applying a learner to retained observations. An independent uniform tag
is available for every training and live value. Acceptance pays the original
live value even when the retained value is zero. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Ranks
open scoped Classical
namespace FreeOrder.Upper.Bottom

variable {n m k : ℕ} (L : Learner n k)

abbrev RetentionSeed (L : Learner n k) := Reservoir n k × (Values n × L.Seed)
abbrev RetentionData (L : Learner n k) := Reservoir n k × RetentionSeed L

def retentionLaw := (Measure.pi (fun _ : Fin n => Sample.clocksLaw k)).prod
  ((Sample.clocksLaw n).prod L.seedLaw)

instance retentionLaw_probability : IsProbabilityMeasure (retentionLaw L) := by
  unfold retentionLaw
  infer_instance

def retainSeed (t : ℝ × ℝ) (y : RetentionData L) : Reservoir n k × L.Seed :=
  (fun i j => retainAboveTag t (y.1 i j,y.2.1 i j),y.2.2.2)

def retainVector (t : ℝ × ℝ) (z : Values n × RetentionData L) : Values n :=
  fun i => retainAboveTag t (z.1 i,z.2.2.2.1 i)

def retainInput (t : ℝ × ℝ) (z : Values n × RetentionData L) :=
  (retainVector L t z,retainSeed L t z.2)

lemma retainVector_preserves (P : Instance n) (t : ℝ × ℝ) :
    MeasurePreserving (fun z : Values n × Values n => fun i => retainAboveTag t (z.1 i,z.2 i))
      (P.valuesLaw.prod (Sample.clocksLaw n)) (P.retainedAtTag t).valuesLaw :=
  (P.taggedRetainedValues_measurePreserving t).comp
    ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) P.law (fun _ => Sample.uniformClock)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)))

lemma retainArray_preserves (P : Instance n) (t : ℝ × ℝ) :
    MeasurePreserving (fun z : Reservoir n k × Reservoir n k =>
      fun i j => retainAboveTag t (z.1 i j,z.2 i j))
      ((P.reservoirLaw k).prod (Measure.pi (fun _ : Fin n => Sample.clocksLaw k)))
      ((P.retainedAtTag t).reservoirLaw k) := by
  have hperm := (measurePreserving_arrowProdEquivProdArrow (Fin k → ℝ) (Fin k → ℝ) (Fin n)
    (fun i => Measure.pi fun _ => P.law i) (fun _ => Sample.clocksLaw k)).symm
    (MeasurableEquiv.arrowProdEquivProdArrow (Fin k → ℝ) (Fin k → ℝ) (Fin n))
  have hrow (i : Fin n) :
      MeasurePreserving (fun z : (Fin k → ℝ) × (Fin k → ℝ) =>
        fun j => retainAboveTag t (z.1 j,z.2 j))
        ((Measure.pi (fun _ => P.law i)).prod (Sample.clocksLaw k))
        (Measure.pi (fun _ => (P.retainedAtTag t).law i)) := by
    have h := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)
      (fun _ => P.law i) (fun _ => Sample.uniformClock)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k))
    exact (measurePreserving_pi (fun _ : Fin k => (P.law i).prod Sample.uniformClock)
      (fun _ => (P.retainedAtTag t).law i) (f:=fun _ => retainAboveTag t)
      (fun _ => ⟨measurable_retainAboveTag_fixed _,rfl⟩)).comp h
  exact (measurePreserving_pi _ _ hrow).comp hperm

lemma retainInput_preserves (P : Instance n) (t : ℝ × ℝ) :
    MeasurePreserving (retainInput L t)
      (P.valuesLaw.prod ((P.reservoirLaw k).prod (retentionLaw L)))
      ((P.retainedAtTag t).valuesLaw.prod (dataLaw L (P.retainedAtTag t))) := by
  let A := P.reservoirLaw k
  let B := Measure.pi (fun _ : Fin n => Sample.clocksLaw k)
  let C := Sample.clocksLaw n
  let D := L.seedLaw
  have h₁ := (measurePreserving_prodAssoc A B (C.prod D)).symm MeasurableEquiv.prodAssoc
  have h₂ := (measurePreserving_prodAssoc (A.prod B) C D).symm MeasurableEquiv.prodAssoc
  have h₃ := (Measure.measurePreserving_swap (μ:=A.prod B) (ν:=C)).prod (MeasurePreserving.id D)
  have h₄ := measurePreserving_prodAssoc C (A.prod B) D
  have h₅ := (MeasurePreserving.id P.valuesLaw).prod
    (h₄.comp (h₃.comp (h₂.comp h₁)))
  have h₆ := (measurePreserving_prodAssoc P.valuesLaw C ((A.prod B).prod D)).symm
    MeasurableEquiv.prodAssoc
  exact ((retainVector_preserves P t).prod
    ((retainArray_preserves P t).prod (MeasurePreserving.id D))).comp (h₆.comp h₅)

abbrev BottomData (n m : ℕ) := Reservoir n m × (Fin m → Fin n → ℝ)
abbrev FullData (L : Learner n k) (m : ℕ) := BottomData n m × RetentionData L

def cutoffSeed (hm : 1 ≤ m) (z : FullData L m) := retainSeed L (outerCutoff m hm z.1) z.2

def cutoffInput (hm : 1 ≤ m) (z : Values n × FullData L m) :=
  retainInput L (outerCutoff m hm z.2.1) (z.1,z.2.2)

lemma cutoffSeed_measurable (hm : 1 ≤ m) : Measurable (cutoffSeed L hm) := by
  have ht := (measurable_outerCutoff (n:=n) m hm).comp
    (measurable_fst : Measurable (Prod.fst : FullData L m → _))
  refine Measurable.prodMk (measurable_pi_lambda _ ?_) ?_
  · intro i
    apply measurable_pi_lambda
    intro j
    have h (p : FullData L m → Reservoir n k) (hp : Measurable p) :
        Measurable (fun z => p z i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hp)
    exact measurable_retainAboveTag.comp (ht.prodMk
      ((h _ (measurable_fst.comp measurable_snd)).prodMk
        (h _ (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
  exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

lemma cutoffInput_measurable (hm : 1 ≤ m) : Measurable (cutoffInput L hm) := by
  have ht := (measurable_outerCutoff (n:=n) m hm).comp (measurable_fst.comp
    (measurable_snd : Measurable (Prod.snd : Values n × FullData L m → _)))
  refine Measurable.prodMk (measurable_pi_lambda _ ?_) ((cutoffSeed_measurable L hm).comp measurable_snd)
  intro i
  exact measurable_retainAboveTag.comp (ht.prodMk
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))

def bottomPlan (hm : 1 ≤ m) : Plan n (FullData L m) where
  rank s := L.policy.rank (cutoffSeed L hm s)
  earlier i j := (L.policy.earlier i j).preimage (cutoffSeed_measurable L hm)
  accept s x i := L.policy.accept (cutoffSeed L hm s) (cutoffInput L hm (x,s)).1 i
  observable s i x y h := by
    apply L.policy.observable
    intro j hj
    change retainAboveTag _ (x j,_) = retainAboveTag _ (y j,_)
    rw [h j hj]
  measurable i := (L.policy.measurable i).preimage (cutoffInput_measurable L hm)

def bottomLearner (hm : 1 ≤ m) : Learner n (m+k) :=
  pilotLearner m k (outerTagRowsLaw n m) (retentionLaw L) (bottomPlan L hm)

theorem realized_dominates (hm : 1 ≤ m) (d : BottomData n m)
    (z : Values n × RetentionData L) (hz : ∀ i, 0 ≤ z.1 i) :
    L.policy.reward (retainInput L (outerCutoff m hm d) z) ≤
      (freezePilot (bottomPlan L hm) d).reward z := by
  unfold Plan.reward
  apply Finset.sum_le_sum
  intro i _
  by_cases h : z ∈ (freezePilot (bottomPlan L hm) d).selected i
  · rw [indicator_of_mem h,indicator_of_mem
      (show retainInput L (outerCutoff m hm d) z ∈ L.policy.selected i from h)]
    exact retainAboveTag_le_value _ _ (hz i)
  rw [indicator_of_notMem h,indicator_of_notMem
    (show retainInput L (outerCutoff m hm d) z ∉ L.policy.selected i from h)]

theorem frozen_lower (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hm : 1 ≤ m) (d : BottomData n m) :
    L.expectedReward (P.retainedAtTag (outerCutoff m hm d)) ≤
      (freezePilot (bottomPlan L hm) d).payoff P ((P.reservoirLaw k).prod (retentionLaw L)) := by
  let μ := (P.reservoirLaw k).prod (retentionLaw L)
  let t := outerCutoff m hm d
  have hp := retainInput_preserves L P t
  have hh := integral_map (μ:=P.valuesLaw.prod μ) hp.measurable.aemeasurable
    L.policy.measurable_reward.aestronglyMeasurable
  rw [hp.map_eq] at hh
  change L.policy.payoff (P.retainedAtTag t) (dataLaw L (P.retainedAtTag t)) ≤ _
  rw [Plan.payoff,hh]
  exact integral_mono_ae (hp.integrable_comp_of_integrable
    (L.policy.reward_integrable _ _ (P.retainedAtTag_integrable_maximum hP t)))
    ((freezePilot (bottomPlan L hm) d).reward_integrable P μ hP)
    (((measurePreserving_fst (μ:=P.valuesLaw) (ν:=μ)).quasiMeasurePreserving.ae P.ae_nonnegative).mono
      (realized_dominates L hm d))


/-- Paying for an unsuccessful first pilot costs at most M/m in
expectation. This argument does not divide by the retained maximum. -/
theorem bottom_guarantee (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hm : 1 ≤ m) {r : ℝ} (hr : r ≤ 1)
    (hl : ∀ Q : Instance n, Integrable Instance.maximum Q.valuesLaw →
      Q.positiveCount ≤ 2*Real.log (m:ℝ) → r * Q.expectedMaximum ≤ L.expectedReward Q) :
    (r-2/m)*P.expectedMaximum ≤ (bottomLearner L hm).expectedReward P := by
  obtain ⟨hi,he⟩ := pilot_payoff P hP (outerTagRowsLaw n m) (retentionLaw L) (bottomPlan L hm)
  unfold bottomLearner
  rw [he]
  let μ := outerCutoffDataLaw P m
  let Y := fun d : BottomData n m => P.retainedAtTag (outerCutoff m hm d)
  let A := {d | 2*Real.log (m:ℝ) < (Y d).positiveCount}
  let M := P.expectedMaximum
  have hM : 0 ≤ M := P.expectedMaximum_nonnegative
  have hA : MeasurableSet A := measurableSet_outerCutoff_positiveCount_failure P m hm
  obtain ⟨hup,hint,hcost,_,hbad⟩ := bottom_cutoff P hP m hm
  have hbb : μ.real A ≤ 1/(m:ℝ) := hbad
  let D := fun d => M - (Y d).expectedMaximum
  have hD : Integrable D μ := hint
  have hgoal (d : BottomData n m) :
      r*M - D d - A.indicator (fun _ => M) d ≤
        (freezePilot (bottomPlan L hm) d).payoff P ((P.reservoirLaw k).prod (retentionLaw L)) := by
    have hpos : 0 ≤ D d := sub_nonneg.mpr (hup d)
    by_cases hd : d ∈ A
    · rw [indicator_of_mem hd]
      exact (by linarith only [hpos,mul_le_of_le_one_left hM hr] :
        r*M-D d-M ≤ 0).trans (payoff_nonneg _ _ _)
    rw [indicator_of_notMem hd,sub_zero]
    have hk := (hl (Y d) (P.retainedAtTag_integrable_maximum hP _) (not_lt.mp hd)).trans
      (frozen_lower L P hP hm d)
    refine le_trans ?_ hk
    have hu := mul_le_of_le_one_left hpos hr
    unfold D at *
    linarith only [hu]
  have hh := integral_mono
    (((integrable_const (μ:=μ) (r*M)).sub hD).sub ((integrable_const M).indicator hA)) hi hgoal
  simp only [Pi.sub_apply] at hh
  have hdiff : Integrable (fun x => r*M-D x) μ := (integrable_const _).sub hD
  rw [integral_sub hdiff ((integrable_const M).indicator hA),
    integral_sub (integrable_const _) hD,integral_const,probReal_univ,one_smul,
    integral_indicator_const _ hA,smul_eq_mul] at hh
  change (∫ d, D d ∂μ) ≤ M / (m+1) at hcost
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hdiv : M / (m+1) ≤ M / m :=
    div_le_div_of_nonneg_left hM hm0 (by linarith)
  have hh' := mul_le_mul_of_nonneg_right hbb hM
  rw [one_div,inv_mul_eq_div] at hh'
  refine le_trans ?_ hh
  change (r-2/(m:ℝ))*M ≤ _
  rw [sub_mul,div_mul_eq_mul_div]
  linarith only [hcost,hdiv,hh',show 2*M/(m:ℝ) = 2*(M/m) by ring]

/-- A bounded guarantee at the common scale gives an actual learner on
all unbounded products, using exactly two additional blocks of m draws. -/
theorem unbounded_of_bounded (hm : 1 ≤ m) {C ρ e : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ ρ) (he : 0 ≤ e) (hc : C+ρ ≤ 997/1000)
    (hl : boundedGuarantee L C ρ e (2*(1+Real.log (m:ℝ)))) :
    (bottomLearner (scaleLearner L hm) hm).Guarantees
      (C+ρ-1000002*e-2000002/m) := by
  intro P hP
  have htarget : C+ρ-1000002*e-2000000/m ≤ 1 := by
    linarith only [hc,he,show (0:ℝ) ≤ 2000000/(m:ℝ) by positivity]
  rw [show C+ρ-1000002*e-2000002/m = C+ρ-1000002*e-2000000/m-2/m by ring]
  exact bottom_guarantee (scaleLearner L hm) P hP.1 hm htarget
    (fun Q hQ hcount => scaleLearner_guarantee L Q hQ hm hC hr he hc (by linarith only [hcount]) hl)

end FreeOrder.Upper.Bottom
end
