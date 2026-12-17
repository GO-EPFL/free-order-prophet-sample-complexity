import FreeOrder.Upper.BottomNear

/-! The product law used to simulate a checkpoint and the rollout law
for the actual stopping plan follow from the same row map. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Near

variable {n m q : ℕ} {A S : Type} [MeasurableSpace A] [MeasurableSpace S]

def simLaw (P : Instance n) (ν : Fin n → Measure S) (i : Fin n) :=
  (TimeLaw.draw ν i).prod (P.law i)

instance sim_prob (P : Instance n) (ν : Fin n → Measure S) [∀ i, IsProbabilityMeasure (ν i)] (i : Fin n) :
    IsProbabilityMeasure (simLaw P ν i) := by unfold simLaw; infer_instance

namespace Sampler
variable (D : Sampler n m q A S) (y : Reservoir n m)

def actual (d : Deployment n q A) (i : Fin n) := D.row i (d.1 i)

lemma actual_meas : Measurable D.actual :=
  measurable_pi_lambda _ fun i => (D.row_meas i).comp ((measurable_pi_apply i).comp measurable_fst)

abbrev Input (n m q : ℕ) (A : Type) := (Reservoir n m × ℝ) × Deployment n q A

def arrival (z : Input n m q A) (i : Fin n) := D.time z.1.1 i (D.actual z.2 i).1

lemma arrival_meas (i : Fin n) : Measurable (fun z => D.arrival z i) := by
  have hm : Measurable (fun z : Input n m q A => (z.1.1, (D.actual z.2 i).1)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp ((measurable_pi_apply i).comp (D.actual_meas.comp measurable_snd)))
  exact (D.time_meas i).comp hm

def deploy : Schedule n (Input n m q A) where
  time := D.arrival
  measurable_time := D.arrival_meas
  take i := {z | live (D.cut z.1.1.1)
    (inspectionPath z.1.1.1 (D.cut z.1.1.1) (D.bonus z.1.1.1) z.1.1.2)
    (D.arrival z.1 i) (D.actual z.1.2 i).2 z.2}
  measurable_take i := by
    let Z := Input n m q A × ℝ
    have ht : Measurable (fun z : Z => D.arrival z.1 i) := (D.arrival_meas i).comp measurable_fst
    have hy : Measurable (fun z : Z => z.1.1.1) :=
      measurable_fst.comp (measurable_fst.comp measurable_fst)
    have hθ : Measurable (fun z : Z => z.1.1.2) :=
      measurable_snd.comp (measurable_fst.comp measurable_fst)
    have hu : Measurable (fun z : Z => (D.actual z.1.2 i).2) :=
      measurable_snd.comp ((measurable_pi_apply i).comp
        (D.actual_meas.comp (measurable_snd.comp measurable_fst)))
    have hr : Measurable (fun z : Z => retain (D.cut z.1.1.1) ((D.actual z.1.2 i).2,z.2)) :=
      Measurable.ite (measurableSet_lt (hu.mul (D.cut_meas.comp hy)) measurable_snd)
        measurable_snd measurable_const
    have hv := hθ.mul (D.joint_v.comp (hy.prodMk ht))
    exact (measurableSet_le measurable_const measurable_snd).union
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_const ht).union
          ((measurableSet_le measurable_const ht).inter (measurableSet_lt hv hr))))

def experiment : Experiment n m q A where
  score := D.score
  meas := D.measurable_score
  policy := D.deploy.plan
  cap := fun _ _ _ h => Or.inl h

variable (P : Instance n) (σ : Measure A) (ν : Fin n → Measure S)
def Access : Prop :=
  ∀ i, MeasurePreserving (D.row i) ((Measure.pi (fun _ : Fin q => P.law i)).prod σ) (TimeLaw.draw ν i)

variable [IsProbabilityMeasure σ] [∀ i, IsProbabilityMeasure (ν i)]
variable (h : D.Access P σ ν)
include h

lemma parse_law (i : Fin n) :
    MeasurePreserving (D.parse i) ((Measure.pi (fun _ : Fin (q+1) => P.law i)).prod σ)
      (simLaw P ν i) := by
  have hp := ((MeasurePreserving.id (P.law i)).prod (h i)).comp
    (split_preserves (q:=q) (P.law i) σ)
  exact Measure.measurePreserving_swap.comp hp

omit [IsProbabilityMeasure σ] in
lemma actual_law : MeasurePreserving D.actual (deployLaw P q σ) (Measure.pi (TimeLaw.draw ν)) :=
  (measurePreserving_pi (fun i => (Measure.pi (fun _ : Fin q => P.law i)).prod σ)
    (TimeLaw.draw ν) (f:=D.row) h).comp measurePreserving_fst

lemma value_eq (θ : ℝ) (i : Option (Fin n)) :
    D.experiment.value σ P i y θ =
      result (D.pure y θ).schedule.plan P (Measure.pi (TimeLaw.draw ν)) i :=
  result_changeSeed (D.pure y θ).schedule.plan P _ (D.actual_law P σ ν h) i

lemma sample_law : MeasurePreserving
    (fun z : Trial n q A => (z.1,fun i => D.parse i (z.2 i))) (trialLaw P q σ)
    (Checkpoint.law Sample.uniformClock (simLaw P ν)) :=
  (MeasurePreserving.id Sample.uniformClock).prod
    (measurePreserving_pi (fun i => (Measure.pi (fun _ : Fin (q+1) => P.law i)).prod σ)
      (simLaw P ν) (f:=D.parse) (D.parse_law P σ ν h))

lemma score_eq :
    D.experiment.scoreLaw σ P y =
      (Checkpoint.law Sample.uniformClock (simLaw P ν)).map (Checkpoint.maximum (D.eventScore y)) := by
  have ht := D.sample_law P σ ν h
  rw [← ht.map_eq,Measure.map_map (Checkpoint.measurable_maximum _ (D.score_meas y)) ht.measurable]
  rfl

end Sampler
end FreeOrder.Upper.Small.Near
end
