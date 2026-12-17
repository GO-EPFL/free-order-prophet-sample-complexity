import FreeOrder.Upper.BottomBranch
import FreeOrder.Upper.BottomBudget
import FreeOrder.Upper.HeavyScore

/-! A measurable pilot selects one of two fresh learners. Each selectable
learner sees only its own training samples and its own random seed. -/
open MeasureTheory Set FreeOrder.Model
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Bottom
variable {n m k j : ℕ} {D S S' : Type} [MeasurableSpace D] [MeasurableSpace S] [MeasurableSpace S']

def result (π : Plan n S) (P : Instance n) (μ : Measure S) (i : Option (Fin n)) : ℝ :=
  i.elim (π.payoff P μ) (π.reachProbability P μ)

def achievement (L : Learner n k) (P : Instance n) (i : Option (Fin n)) : ℝ :=
  result L.policy P (dataLaw L P) i

def test (π : Plan n S) (i : Option (Fin n)) (z : Values n × S) : ℝ :=
  i.elim (π.reward z) (fun j => (π.reached j).indicator (fun _ => 1) z)

lemma test_meas (π : Plan n S) (i : Option (Fin n)) : Measurable (test π i) := by
  cases i with
  | none => exact π.measurable_reward
  | some j => exact measurable_const.indicator (π.reached_measurable j)

lemma test_int (π : Plan n S) (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (μ : Measure S) [IsProbabilityMeasure μ] (i : Option (Fin n)) :
    Integrable (test π i) (P.valuesLaw.prod μ) := by
  cases i with
  | none => exact π.reward_integrable P μ hP
  | some j => exact (integrable_const _).indicator (π.reached_measurable j)

lemma result_int (π : Plan n S) (P : Instance n) (μ : Measure S) (i : Option (Fin n)) :
    result π P μ i = ∫ z, test π i z ∂P.valuesLaw.prod μ := by
  cases i with
  | none => rfl
  | some j =>
    exact (integral_indicator_one (π.reached_measurable j)).symm

lemma result_nonneg (π : Plan n S) (P : Instance n) (μ : Measure S) [IsProbabilityMeasure μ]
    (i : Option (Fin n)) : 0 ≤ result π P μ i := by
  cases i with
  | none => exact payoff_nonneg π P μ
  | some j => exact measureReal_nonneg

lemma test_changeSeed (π : Plan n S) (f : S' → S) (hf : Measurable f) (i : Option (Fin n))
    (z : Values n × S') :
    test (π.changeSeed f hf) i z = test π i (z.1,f z.2) := by
  cases i with
  | none => exact π.changeSeed_reward f hf z
  | some j =>
    by_cases h : z ∈ (π.changeSeed f hf).reached j
    · exact (indicator_of_mem h (fun _ => (1:ℝ))).trans
        (indicator_of_mem (show (z.1,f z.2) ∈ π.reached j from h) (fun _ => (1:ℝ))).symm
    exact (indicator_of_notMem h (fun _ => (1:ℝ))).trans
      (indicator_of_notMem (show (z.1,f z.2) ∉ π.reached j from h) (fun _ => (1:ℝ))).symm

lemma result_changeSeed (π : Plan n S) (P : Instance n) {μ : Measure S} {ν : Measure S'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : S' → S) (hf : MeasurePreserving f ν μ) (i : Option (Fin n)) :
    result (π.changeSeed f hf.measurable) P ν i = result π P μ i := by
  have hp := (MeasurePreserving.id P.valuesLaw).prod hf
  have hh := integral_map (μ:=P.valuesLaw.prod ν) hp.measurable.aemeasurable
    (test_meas π i).aestronglyMeasurable
  rw [hp.map_eq] at hh
  rw [result_int,result_int]
  simp_rw [test_changeSeed]
  exact hh.symm

lemma result_freeze (π : Plan n (D × S)) (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (μ : Measure D) (ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (i : Option (Fin n)) :
    Integrable (fun d => result (freezePilot π d) P ν i) μ ∧
    result π P (μ.prod ν) i = ∫ d, result (freezePilot π d) P ν i ∂μ := by
  have hp : MeasurePreserving (fun z : D × (Values n × S) => (z.2.1,z.1,z.2.2))
      (μ.prod (P.valuesLaw.prod ν)) (P.valuesLaw.prod (μ.prod ν)) :=
    (measurePreserving_prodAssoc P.valuesLaw μ ν).comp
      (((Measure.measurePreserving_swap (μ:=μ) (ν:=P.valuesLaw)).prod
        (MeasurePreserving.id ν)).comp ((measurePreserving_prodAssoc μ P.valuesLaw ν).symm
        MeasurableEquiv.prodAssoc))
  have hmap := integral_map (μ:=μ.prod (P.valuesLaw.prod ν)) hp.measurable.aemeasurable
    (test_meas π i).aestronglyMeasurable
  rw [hp.map_eq] at hmap
  have hi := hp.integrable_comp_of_integrable (test_int π P hP (μ.prod ν) i)
  simp_rw [result_int,freezePilot,test_changeSeed]
  exact ⟨hi.integral_prod_left,hmap.trans (integral_prod _ hi)⟩

variable {A : Type} [MeasurableSpace A] (L : Learner n j) (R : Learner n k)
abbrev sharedSeed (L : Learner n j) (R : Learner n k) := Reservoir n (j+k) × (L.Seed × R.Seed)
abbrev pairSeed (L : Learner n j) (R : Learner n k) (A : Type) (m : ℕ) :=
  (Reservoir n m × A) × sharedSeed L R

def leftPlan : Plan n (sharedSeed L R) := L.policy.changeSeed (fun s => (splitData j k s).1)
    (measurable_fst.comp (splitData_measurable j k))

def rightPlan : Plan n (sharedSeed L R) := R.policy.changeSeed (fun s => (splitData j k s).2)
    (measurable_snd.comp (splitData_measurable j k))

def select (E : Set (Reservoir n m × A)) (hE : MeasurableSet E) : Plan n (pairSeed L R A m) where
  rank s := (if s.1 ∈ E then leftPlan L R else rightPlan L R).rank s.2
  accept s := (if s.1 ∈ E then leftPlan L R else rightPlan L R).accept s.2
  observable s := (if s.1 ∈ E then leftPlan L R else rightPlan L R).observable s.2
  earlier i j := by
    have h₀ := hE.preimage (measurable_fst : Measurable (Prod.fst : pairSeed L R A m → _))
    have h₁ := ((leftPlan L R).earlier i j).preimage
      (measurable_snd : Measurable (Prod.snd : pairSeed L R A m → _))
    have h₂ := ((rightPlan L R).earlier i j).preimage
      (measurable_snd : Measurable (Prod.snd : pairSeed L R A m → _))
    convert (h₀.inter h₁).union (h₀.compl.inter h₂) using 1
    ext s
    by_cases h : s.1 ∈ E <;> simp [h]
  measurable i := by
    have h₀ := hE.preimage (measurable_fst.comp
      (measurable_snd : Measurable (Prod.snd : Values n × pairSeed L R A m → _)))
    have h₁ := ((leftPlan L R).measurable i).preimage
      ((measurable_fst : Measurable (Prod.fst : Values n × pairSeed L R A m → _)).prodMk
        (measurable_snd.comp measurable_snd))
    have h₂ := ((rightPlan L R).measurable i).preimage
      ((measurable_fst : Measurable (Prod.fst : Values n × pairSeed L R A m → _)).prodMk
        (measurable_snd.comp measurable_snd))
    convert (h₀.inter h₁).union (h₀.compl.inter h₂) using 1
    ext z
    by_cases h : z.2.1 ∈ E <;> simp [h]

def combined (μ : Measure A) [IsProbabilityMeasure μ] (E : Set (Reservoir n m × A))
    (hE : MeasurableSet E) : Learner n (m+(j+k)) :=
  pilotLearner m (j+k) μ (L.seedLaw.prod R.seedLaw) (select L R E hE)

lemma combined_cap (μ : Measure A) [IsProbabilityMeasure μ] (E : Set (Reservoir n m × A))
    (hE : MeasurableSet E) (hl : L.policy.TakesCap 1) (hr : R.policy.TakesCap 1) :
    (combined L R μ E hE).policy.TakesCap 1 := by
  intro s x i hi
  change (select L R E hE).accept (splitData m (j+k) s) x i
  generalize splitData m (j+k) s = z
  change (if z.1 ∈ E then leftPlan L R else rightPlan L R).accept z.2 x i
  split
  · exact hl _ _ _ hi
  exact hr _ _ _ hi

theorem result_combined (μ : Measure A) [IsProbabilityMeasure μ] (E : Set (Reservoir n m × A))
    (hE : MeasurableSet E) (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (i : Option (Fin n)) :
    let p := ((P.reservoirLaw m).prod μ).real E
    achievement (combined L R μ E hE) P i = p*achievement L P i + (1-p)*achievement R P i := by
  let ν := (P.reservoirLaw (j+k)).prod (L.seedLaw.prod R.seedLaw)
  let η := (P.reservoirLaw m).prod μ
  have hs := splitData_preserves P j k L.seedLaw R.seedLaw
  have hl : result (leftPlan L R) P ν i = achievement L P i :=
    result_changeSeed L.policy P _ (measurePreserving_fst.comp hs) i
  have hr : result (rightPlan L R) P ν i = achievement R P i :=
    result_changeSeed R.policy P _ (measurePreserving_snd.comp hs) i
  have hh := result_changeSeed (select L R E hE) P _
    (splitData_preserves P m (j+k) μ (L.seedLaw.prod R.seedLaw)) i
  have he (d : Reservoir n m × A) : freezePilot (select L R E hE) d =
      if d ∈ E then leftPlan L R else rightPlan L R := by rfl
  have heq : (fun d => result (freezePilot (select L R E hE) d) P ν i) =
      fun d => E.indicator (fun _ => achievement L P i) d +
        Eᶜ.indicator (fun _ => achievement R P i) d := by
    funext d
    by_cases hd : d ∈ E <;> simp [he,hd,hl,hr,indicator]
  refine hh.trans (((result_freeze (select L R E hE) P hP η ν i).2).trans ?_)
  rw [heq,integral_add ((integrable_const _).indicator hE) ((integrable_const _).indicator hE.compl),
    integral_indicator_const _ hE,integral_indicator_const _ hE.compl,
    probReal_compl_eq_one_sub hE,smul_eq_mul,smul_eq_mul]

def bonusCoin (p : ℝ) : Set (Reservoir n 0 × ℝ) := Prod.snd ⁻¹' Iic p

def capLearner (n : ℕ) : Learner n 0 where
  Seed := Unit
  seedLaw := Measure.dirac ()
  policy := (capOnly n).changeSeed (fun _ => ()) measurable_const

theorem capLearner_result (P : Instance n) (i : Option (Fin n)) :
    achievement (capLearner n) P i = result (capOnly n) P (Measure.dirac ()) i := by
  have h : MeasurePreserving (fun _ : Reservoir n 0 × Unit => ())
      ((P.reservoirLaw 0).prod (Measure.dirac ())) (Measure.dirac ()) :=
    ⟨measurable_const,by simp⟩
  exact result_changeSeed _ _ _ h _

def withCap (p : ℝ) : Learner n (0+(0+j)) :=
  combined (capLearner n) L Ranks.Sample.uniformClock (bonusCoin p)
    (measurableSet_Iic.preimage measurable_snd)

theorem withCap_result (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (i : Option (Fin n)) :
    achievement (withCap L p) P i =
      p * result (capOnly n) P (Measure.dirac ()) i + (1-p) * achievement L P i := by
  have he : ((P.reservoirLaw 0).prod Ranks.Sample.uniformClock).real (bonusCoin p) = p := by
    have h := map_measureReal_apply (μ:=(P.reservoirLaw 0).prod Ranks.Sample.uniformClock)
      measurable_snd (measurableSet_Iic (a:=p))
    rw [measurePreserving_snd.map_eq, Ranks.uniformClock_lowerCDF, min_eq_left hp.2,max_eq_left hp.1] at h
    exact h.symm
  have h := result_combined (capLearner n) L Ranks.Sample.uniformClock (bonusCoin p)
    (measurableSet_Iic.preimage measurable_snd) P hP i
  simpa only [he,capLearner_result,withCap] using h

end FreeOrder.Upper.Bottom
end
