import FreeOrder.Upper.BottomPacking

/-! The calibration multiplier and the deployment use disjoint
samples. Conditional on a pilot, the score sample has exactly the
tagged product law used in the calibration theorem. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Ranks
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small

variable {n m q : ℕ} {A : Type} [MeasurableSpace A]

abbrev Bundle (n m q : ℕ) (A : Type) :=
  Reservoir n m × (Trials n m q A × Batch n q A)

def cost (m q : ℕ) := m + (budget m (q+1) + q)

lemma cost_le (q m : ℕ) (hm : 1 ≤ m) : (cost m q:ℝ) ≤ (2+2*(q:ℝ))*m := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold cost
  rw [budget_eq]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α:=ℝ) q)]

abbrev Coins (n m : ℕ) (A : Type) := Noise n m A × (Fin n → A)
def coins (n m : ℕ) (ν : Measure A) := (noiseLaw n m ν).prod (batchSeed n ν)
instance coins_prob (n m : ℕ) (ν : Measure A) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (coins n m ν) := by unfold coins; infer_instance

def bundle (q : ℕ) (z : Reservoir n (cost m q) × Coins n m A) : Bundle n m q A :=
  let x := splitArray m (budget m (q+1)+q) z.1
  let d := splitData (budget m (q+1)) q (x.2,z.2)
  (x.1,trials q d.1,assemble d.2)

def law (P : Instance n) (m q : ℕ) (ν : Measure A) :=
  (P.reservoirLaw m).prod ((trialsLaw P m q ν).prod (batchLaw P q ν))

variable (ν : Measure A) [IsProbabilityMeasure ν]

lemma bundle_preserves (P : Instance n) (m q : ℕ) :
    MeasurePreserving (bundle (n:=n) (m:=m) q) ((P.reservoirLaw (cost m q)).prod (coins n m ν))
      (law P m q ν) := by
  let t := budget m (q+1)
  have h₁ := (splitArray_preserves P m (t+q)).prod (MeasurePreserving.id (coins n m ν))
  have h₂ := measurePreserving_prodAssoc (P.reservoirLaw m) (P.reservoirLaw (t+q)) (coins n m ν)
  have h₃ := splitData_preserves P t q (noiseLaw n m ν) (batchSeed n ν)
  haveI : SFinite ((P.reservoirLaw (budget m (q+1))).prod (noiseLaw n m ν)) := inferInstance
  haveI : SFinite ((P.reservoirLaw q).prod (batchSeed n ν)) := inferInstance
  have h₄ := ((trials_preserves P m q ν).prod (assemble_preserves P q ν)).comp h₃
  exact ((MeasurePreserving.id (P.reservoirLaw m)).prod h₄).comp (h₂.comp h₁)

abbrev Deployment (n q : ℕ) (A : Type) := Batch n q A × ℝ

def deployLaw (P : Instance n) (q : ℕ) (ν : Measure A) :=
  (batchLaw P q ν).prod Sample.uniformClock

instance deploy_prob (P : Instance n) (q : ℕ) : IsProbabilityMeasure (deployLaw P q ν) := by
  unfold deployLaw; infer_instance

abbrev Input (n m q : ℕ) (A : Type) :=
  Reservoir n m × (Trials n m q A × Deployment n q A)

def data (q : ℕ) (z : Reservoir n (cost m q) × (Coins n m A × ℝ)) : Input n m q A :=
  let u := bundle q (z.1,z.2.1)
  (u.1,u.2.1,u.2.2,z.2.2)

def inputLaw (P : Instance n) (m q : ℕ) (ν : Measure A) :=
  (P.reservoirLaw m).prod ((trialsLaw P m q ν).prod (deployLaw P q ν))

lemma data_preserves (P : Instance n) (m q : ℕ) :
    MeasurePreserving (data (n:=n) (m:=m) q)
      ((P.reservoirLaw (cost m q)).prod ((coins n m ν).prod Sample.uniformClock))
      (inputLaw P m q ν) := by
  let U := Sample.uniformClock
  let T := trialsLaw P m q ν
  let D := batchLaw P q ν
  have h₁ := (measurePreserving_prodAssoc (P.reservoirLaw (cost m q)) (coins n m ν) U).symm
    MeasurableEquiv.prodAssoc
  haveI : SFinite ((P.reservoirLaw (cost m q)).prod (coins n m ν)) := inferInstance
  have h₂ := (bundle_preserves ν P m q).prod (MeasurePreserving.id U)
  have h₃ := measurePreserving_prodAssoc (P.reservoirLaw m) (T.prod D) U
  have h₄ := (MeasurePreserving.id (P.reservoirLaw m)).prod (measurePreserving_prodAssoc T D U)
  exact h₄.comp (h₃.comp (h₂.comp h₁))

def emptyInstance (n : ℕ) : Instance n where
  law _ := Measure.dirac 0
  probability _ := inferInstance
  nonnegative _ := by simp

structure Experiment (n m q : ℕ) (A : Type) [MeasurableSpace A] where
  score : Reservoir n m × Trial n q A → ℝ
  meas : Measurable score
  policy : Plan n ((Reservoir n m × ℝ) × Deployment n q A)
  cap : policy.TakesCap 1

structure Index (m : ℕ) (C : ℝ) where
  j : ℕ
  hj : 0 < j
  hj1 : j+1 ≤ m
  p : ℝ
  hp : p ∈ Icc (0:ℝ) 1
  eq : (j:ℝ)+p = ((m:ℝ)+1)*C

variable {C : ℝ}

lemma index_exists (hm : 4 ≤ m) (hC : C ∈ Icc (1/2:ℝ) (3/4)) : Nonempty (Index m C) := by
  obtain ⟨j,hj,hj1,p,hp,he⟩ := adjacent_indices m hm hC.1 hC.2
  exact ⟨⟨j,hj,hj1,p,hp,he⟩⟩

def Index.scale (r : Index m C) : ScoreSample m → ℝ := multiplier m r.j r.hj r.hj1 r.p

theorem Index.meas (r : Index m C) : Measurable r.scale := measurable_multiplier _ _ _ _ _

namespace Experiment
variable (E : Experiment n m q A) (r : Index m C) (P : Instance n)

def scoreLaw (y : Reservoir n m) := (trialLaw P q ν).map (fun t => E.score (y,t))

instance score_prob (y : Reservoir n m) : IsProbabilityMeasure (E.scoreLaw ν P y) :=
  Measure.isProbabilityMeasure_map (E.meas.comp measurable_prodMk_left).aemeasurable

def samples (y : Reservoir n m) (s : Trials n m q A) : ScoreSample m :=
  (s.1,fun i => toLex (E.score (y,(s.2 i).1),(s.2 i).2))

lemma samples_meas : Measurable (Function.uncurry E.samples) := by
  apply Measurable.prodMk (measurable_fst.comp measurable_snd)
  apply measurable_pi_lambda
  intro i
  have ht : Measurable (fun z : Reservoir n m × Trials n m q A => z.2.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  exact measurable_toTaggedValue.comp ((E.meas.comp (measurable_fst.prodMk ht.fst)).prodMk ht.snd)

lemma samples_preserves (y : Reservoir n m) :
    MeasurePreserving (E.samples y) (trialsLaw P m q ν) (mixedLaw (E.scoreLaw ν P y) m) := by
  let μ := E.scoreLaw ν P y
  let U := Sample.uniformClock
  have hs : MeasurePreserving (fun t => E.score (y,t)) (trialLaw P q ν) μ :=
    ⟨E.meas.comp measurable_prodMk_left,rfl⟩
  have ht : MeasurePreserving toLex (μ.prod U) (independentTaggedLaw μ) :=
    ⟨measurable_toTaggedValue,rfl⟩
  have h := ht.comp (hs.prod (MeasurePreserving.id U))
  exact (MeasurePreserving.id U).prod
    (measurePreserving_pi (fun _ : Fin m => (trialLaw P q ν).prod U)
      (fun _ => independentTaggedLaw μ) (f:=fun _ x => toLex (E.score (y,x.1),x.2)) (fun _ => h))

def selected (z : Input n m q A) := ((z.1,r.scale (E.samples z.1 z.2.1)),z.2.2)

lemma selected_meas : Measurable (E.selected r) :=
  (measurable_fst.prodMk (r.meas.comp (E.samples_meas.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))).prodMk
      (measurable_snd.comp measurable_snd)

def run : Plan n (Input n m q A) := E.policy.changeSeed (E.selected r) (E.selected_meas r)

def learner : Learner n (cost m q) where
  Seed := Coins n m A × ℝ
  seedLaw := (coins n m ν).prod Sample.uniformClock
  policy := (E.run r).changeSeed (data q) (data_preserves ν (emptyInstance n) m q).measurable

lemma learner_cap : (E.learner ν r).policy.TakesCap 1 :=
  fun _ _ _ h => E.cap _ _ _ h

def conditional (y : Reservoir n m) : Plan n (ScoreSample m × Deployment n q A) :=
  E.policy.changeSeed (fun z => ((y,r.scale z.1),z.2))
    ((measurable_const.prodMk (r.meas.comp measurable_fst)).prodMk measurable_snd)

def conditionalValue (i : Option (Fin n)) (y : Reservoir n m) :=
  result (E.conditional r y) P ((mixedLaw (E.scoreLaw ν P y) m).prod (deployLaw P q ν)) i

def value (i : Option (Fin n)) (y : Reservoir n m) (s : ℝ) :=
  result (freezePilot E.policy (y,s)) P (deployLaw P q ν) i

lemma conditional_eq (hP : Integrable Instance.maximum P.valuesLaw)
    (i : Option (Fin n)) (y : Reservoir n m) :
    Integrable (fun z => E.value ν P i y (r.scale z)) (mixedLaw (E.scoreLaw ν P y) m) ∧
    E.conditionalValue ν r P i y =
      ∫ z, E.value ν P i y (r.scale z) ∂mixedLaw (E.scoreLaw ν P y) m :=
  result_freeze (E.conditional r y) P hP _ _ i

lemma learner_value (hP : Integrable Instance.maximum P.valuesLaw)
    (i : Option (Fin n)) :
    Integrable (E.conditionalValue ν r P i) (P.reservoirLaw m) ∧
    achievement (E.learner ν r) P i =
      ∫ y, E.conditionalValue ν r P i y ∂P.reservoirLaw m := by
  let μ := (trialsLaw P m q ν).prod (deployLaw P q ν)
  have h (y : Reservoir n m) : E.conditionalValue ν r P i y =
      result (freezePilot (E.run r) y) P μ i :=
    (result_changeSeed (E.conditional r y) P _
      ((E.samples_preserves ν P y).prod (MeasurePreserving.id (deployLaw P q ν))) i).symm
  haveI : IsProbabilityMeasure (inputLaw P m q ν) := by unfold inputLaw; infer_instance
  have h₀ : achievement (E.learner ν r) P i = result (E.run r) P (inputLaw P m q ν) i :=
    result_changeSeed (E.run r) P _ (data_preserves ν P m q) i
  obtain ⟨hi,he⟩ := result_freeze (E.run r) P hP (P.reservoirLaw m) μ i
  rw [h₀,funext h]
  exact ⟨hi,he⟩

end Experiment
end FreeOrder.Upper.Small
end
