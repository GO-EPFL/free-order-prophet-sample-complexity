import FreeOrder.Upper.BottomFarJoin
import FreeOrder.Upper.InspectionPath
import FreeOrder.Upper.CheckpointCalibration

/-! An inspection rule specified by a pilot-dependent time function and
a fixed reindexing of samples and private coins. The first coordinate of
each validation row is reserved for the simulated online reward. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Near

variable {n m q : ℕ} {A S : Type} [MeasurableSpace A] [MeasurableSpace S]

structure Sampler (n m q : ℕ) (A S : Type) [MeasurableSpace A] [MeasurableSpace S] where
  row : Fin n → Row q A → S × ℝ
  row_meas : ∀ i, Measurable (row i)
  time : Reservoir n m → Fin n → S → ℝ
  time_meas : ∀ i, Measurable (fun z : Reservoir n m × S => time z.1 i z.2)
  cut : Reservoir n m → ℝ
  bonus : Reservoir n m → ℝ
  cut_meas : Measurable cut
  bonus_meas : Measurable bonus
  positive : ∀ y, 0 < bonus y

abbrev Sim (S : Type) := (S × ℝ) × ℝ

def split (r : Row (q+1) A) : ℝ × Row q A := (r.1 0,(fun i => r.1 i.succ),r.2)

lemma split_meas : Measurable (split (q:=q) (A:=A)) :=
  ((measurable_pi_apply 0).comp measurable_fst).prodMk
    ((measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_fst).prodMk measurable_snd)

lemma split_preserves (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : Measure A) [IsProbabilityMeasure σ] :
    MeasurePreserving (split (q:=q)) ((Measure.pi fun _ : Fin (q+1) => μ).prod σ)
      (μ.prod ((Measure.pi fun _ : Fin q => μ).prod σ)) := by
  have he : MeasurePreserving (fun z : Fin (q+1) → ℝ => (z 0,fun i : Fin q => z i.succ))
      (Measure.pi fun _ => μ) (μ.prod (Measure.pi fun _ => μ)) := by
    have h := measurePreserving_piFinSuccAbove (fun _ : Fin (q+1) => μ) 0
    convert h using 1
    funext z
    exact Prod.ext rfl (funext fun i => by simp [MeasurableEquiv.piFinSuccAbove,Fin.tail])
  exact (measurePreserving_prodAssoc μ _ σ).comp (he.prod (MeasurePreserving.id σ))

def tally (t w x r v : ℝ) := if t < w then
  if 1 ≤ x then (3:ℝ) else if 0 ≤ t then r/v else 0 else 0

lemma tally_meas {Z : Type} [MeasurableSpace Z] {t w x r v : Z → ℝ}
    (ht : Measurable t) (hw : Measurable w) (hx : Measurable x)
    (hr : Measurable r) (hv : Measurable v) :
    Measurable (fun z => tally (t z) (w z) (x z) (r z) (v z)) :=
  Measurable.ite (measurableSet_lt ht hw)
    (Measurable.ite (measurableSet_le measurable_const hx) measurable_const
      (Measurable.ite (measurableSet_le measurable_const ht) (hr.div hv) measurable_const))
    measurable_const

namespace Sampler
variable (D : Sampler n m q A S) (y : Reservoir n m)

lemma meas (i : Fin n) : Measurable (D.time y i) :=
  (D.time_meas i).comp measurable_prodMk_left

def v (t : ℝ) := threshold (empiricalTail y (D.cut y)) (D.bonus y) (1-t)

lemma meas_v : Measurable (D.v y) :=
  Far.curve_meas (empirical_integrable y _) (empirical_nonneg y _) (D.positive y)

lemma joint_v : Measurable (Function.uncurry D.v) := by
  let N := fun y : Reservoir n m => empiricalTail y (D.cut y)
  have hN : Measurable (fun z : Reservoir n m × ℝ => N z.1 z.2) :=
    censor_joint (P:=pilotTail) pilot_joint D.cut_meas
  have hp : Measurable (fun z : (Reservoir n m × ℝ) × ℝ => (z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hi := hN.comp hp
  simp only [Function.comp_def] at hi
  have h := threshold_measurable (P:=fun z : Reservoir n m × ℝ => N z.1)
    (B:=fun z => D.bonus z.1) (T:=fun z => 1-z.2) hi
    (fun z => empirical_integrable z.1 _) (fun z => empirical_nonneg z.1 _)
    (D.bonus_meas.comp measurable_fst) (fun z => D.positive z.1)
    (measurable_const.sub measurable_snd)
  exact h

def pure (θ : ℝ) := placement (D.time y) (D.meas y) (D.cut y)
  (inspectionPath y (D.cut y) (D.bonus y) θ) (inspection_measurable y _ _ (D.positive y))

def parse (i : Fin n) (z : Row (q+1) A) : Sim S := (D.row i (split z).2,(split z).1)

lemma parse_meas (i : Fin n) : Measurable (D.parse i) :=
  ((D.row_meas i).comp split_meas.snd).prodMk split_meas.fst

def eventScore (i : Fin n) (z : ℝ × Sim S) :=
  let t := D.time y i z.2.1.1
  tally t z.1 z.2.2 (retain (D.cut y) (z.2.1.2,z.2.2)) (D.v y t)

lemma joint_score (i : Fin n) : Measurable (fun z : Reservoir n m × (ℝ × Sim S) =>
    D.eventScore z.1 i z.2) := by
  let Z := Reservoir n m × (ℝ × Sim S)
  have ht : Measurable (fun z : Z => D.time z.1 i z.2.2.1.1) := (D.time_meas i).comp
    (measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  have hx : Measurable (fun z : Z => z.2.2.2) := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hu : Measurable (fun z : Z => z.2.2.1.2) := measurable_snd.comp
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hr : Measurable (fun z : Z => retain (D.cut z.1) (z.2.2.1.2,z.2.2.2)) :=
    Measurable.ite (measurableSet_lt (hu.mul (D.cut_meas.comp measurable_fst)) hx) hx measurable_const
  have hw : Measurable (fun z : Z => z.2.1) := measurable_fst.comp measurable_snd
  have hv := D.joint_v.comp (measurable_fst.prodMk ht)
  have hh := tally_meas ht hw hx hr hv
  unfold eventScore
  exact hh

lemma score_meas (i : Fin n) : Measurable (D.eventScore y i) :=
  (D.joint_score i).comp measurable_prodMk_left

def score (z : Reservoir n m × Trial n q A) :=
  Checkpoint.maximum (D.eventScore z.1) (z.2.1,fun i => D.parse i (z.2.2 i))

lemma measurable_score : Measurable D.score := by
  let Z := Reservoir n m × Trial n q A
  let F := fun j : Option (Fin n) => fun z : Z =>
    j.elim 0 (fun i => D.eventScore z.1 i (z.2.1,D.parse i (z.2.2 i)))
  have hi : Measurable (Finset.univ.sup' (show (Finset.univ : Finset (Option (Fin n))).Nonempty
      from ⟨none,Finset.mem_univ _⟩) F) := by
    apply Finset.measurable_sup'
    intro j _
    cases j with
    | none => exact measurable_const
    | some i =>
      have hp : Measurable (fun z : Z => D.parse i (z.2.2 i)) :=
        (D.parse_meas i).comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
      exact (D.joint_score i).comp (measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk hp))
  convert hi using 1
  funext z
  exact (Finset.sup'_apply (C:=fun _ : Z => ℝ) (s:=Finset.univ) ⟨none,Finset.mem_univ _⟩ F z).symm

end Sampler
end FreeOrder.Upper.Small.Near
end
