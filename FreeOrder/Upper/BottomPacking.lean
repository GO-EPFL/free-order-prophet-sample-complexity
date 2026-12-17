import FreeOrder.Upper.BottomCombine

/-! A pilot block, m independent simulations, and an independent
deployment draw obtained from one fixed reservoir per marginal. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Ranks
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small

variable {n m q : ℕ} {A : Type} [MeasurableSpace A]

abbrev Row (q : ℕ) (A : Type) := (Fin q → ℝ) × A
abbrev Batch (n q : ℕ) (A : Type) := Fin n → Row q A
abbrev Trial (n q : ℕ) (A : Type) := ℝ × Batch n (q+1) A

def batchLaw (P : Instance n) (q : ℕ) (ν : Measure A) : Measure (Batch n q A) :=
  Measure.pi (fun i => (Measure.pi (fun _ : Fin q => P.law i)).prod ν)

instance batch_prob (P : Instance n) (q : ℕ) (ν : Measure A) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (batchLaw P q ν) := by unfold batchLaw; infer_instance

def trialLaw (P : Instance n) (q : ℕ) (ν : Measure A) : Measure (Trial n q A) :=
  Sample.uniformClock.prod (batchLaw P (q+1) ν)

instance trial_prob (P : Instance n) (q : ℕ) (ν : Measure A) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (trialLaw P q ν) := by unfold trialLaw; infer_instance

def budget : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1,q => q + budget m q

lemma budget_eq (m q : ℕ) : budget m q = m*q := by
  induction m with
  | zero => simp [budget]
  | succ m ih => rw [budget,ih,Nat.succ_mul,Nat.add_comm]

def unpack (n q : ℕ) : (m : ℕ) → Reservoir n (budget m q) → Fin m → Reservoir n q
  | 0, _ => Fin.elim0
  | m+1,y => Fin.cons (splitArray q (budget m q) y).1
      (unpack n q m (splitArray q (budget m q) y).2)

lemma unpack_preserves (P : Instance n) (m q : ℕ) :
    MeasurePreserving (unpack n q m) (P.reservoirLaw (budget m q))
      (Measure.pi fun _ : Fin m => P.reservoirLaw q) := by
  induction m with
  | zero =>
    refine ⟨measurable_pi_lambda _ (fun i => Fin.elim0 i),?_⟩
    rw [Measure.pi_of_empty _ Fin.elim0]
    change (P.reservoirLaw (budget 0 q)).map (fun _ => (Fin.elim0 : Fin 0 → Reservoir n q)) = _
    rw [Measure.map_const,measure_univ,one_smul]
  | succ m ih =>
    have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => P.reservoirLaw q) 0).symm
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Reservoir n q) 0)
    have hh : MeasurePreserving (fun z : Reservoir n q × (Fin m → Reservoir n q) =>
        Fin.cons z.1 z.2) ((P.reservoirLaw q).prod (Measure.pi fun _ => P.reservoirLaw q))
          (Measure.pi fun _ : Fin (m+1) => P.reservoirLaw q) := by
      convert h using 1
      · funext z
        ext i
        cases i using Fin.cases <;> rfl
    exact hh.comp (((MeasurePreserving.id (P.reservoirLaw q)).prod ih).comp
      (splitArray_preserves P q (budget m q)))

def batchSeed (n : ℕ) (ν : Measure A) : Measure (Fin n → A) := Measure.pi fun _ => ν

instance batchSeed_prob (n : ℕ) (ν : Measure A) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (batchSeed n ν) := by unfold batchSeed; infer_instance

def assemble (x : Reservoir n q × (Fin n → A)) : Batch n q A := fun i => (x.1 i,x.2 i)

lemma assemble_preserves (P : Instance n) (q : ℕ) (ν : Measure A) [IsProbabilityMeasure ν] :
    MeasurePreserving assemble ((P.reservoirLaw q).prod (batchSeed n ν)) (batchLaw P q ν) :=
  (measurePreserving_arrowProdEquivProdArrow (Fin q → ℝ) A (Fin n)
    (fun i => Measure.pi (fun _ : Fin q => P.law i)) (fun _ => ν)).symm
    (MeasurableEquiv.arrowProdEquivProdArrow (Fin q → ℝ) A (Fin n))

abbrev TrialSeed (n : ℕ) (A : Type) := ((Fin n → A) × ℝ) × ℝ

def trialSeed (n : ℕ) (ν : Measure A) : Measure (TrialSeed n A) :=
  ((batchSeed n ν).prod Sample.uniformClock).prod Sample.uniformClock

instance trialSeed_prob (n : ℕ) (ν : Measure A) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (trialSeed n ν) := by unfold trialSeed; infer_instance

def simulate (x : Reservoir n (q+1) × TrialSeed n A) : Trial n q A × ℝ :=
  ((x.2.1.2,assemble (x.1,x.2.1.1)),x.2.2)

lemma simulate_preserves (P : Instance n) (q : ℕ) (ν : Measure A) [IsProbabilityMeasure ν] :
    MeasurePreserving simulate ((P.reservoirLaw (q+1)).prod (trialSeed n ν))
      ((trialLaw P q ν).prod Sample.uniformClock) := by
  let μ := P.reservoirLaw (q+1)
  let σ := batchSeed n ν
  let U := Sample.uniformClock
  have h₁ := (measurePreserving_prodAssoc μ (σ.prod U) U).symm MeasurableEquiv.prodAssoc
  have h₂ := (measurePreserving_prodAssoc μ σ U).symm MeasurableEquiv.prodAssoc
  haveI : SFinite ((P.reservoirLaw (q+1)).prod (batchSeed n ν)) := inferInstance
  haveI : SFinite (batchLaw P (q+1) ν) := inferInstance
  have h₃ := (assemble_preserves P (q+1) ν).prod (MeasurePreserving.id U)
  have h₄ := Measure.measurePreserving_swap (μ:=batchLaw P (q+1) ν) (ν:=U)
  exact (((h₄.comp (h₃.comp h₂))).prod (MeasurePreserving.id U)).comp h₁

abbrev Trials (n m q : ℕ) (A : Type) := ℝ × (Fin m → Trial n q A × ℝ)
abbrev Noise (n m : ℕ) (A : Type) := (Fin m → TrialSeed n A) × ℝ

def noiseLaw (n m : ℕ) (ν : Measure A) : Measure (Noise n m A) :=
  (Measure.pi (fun _ => trialSeed n ν)).prod Sample.uniformClock

def trialsLaw (P : Instance n) (m q : ℕ) (ν : Measure A) : Measure (Trials n m q A) :=
  Sample.uniformClock.prod (Measure.pi fun _ => (trialLaw P q ν).prod Sample.uniformClock)

instance noise_prob (n m : ℕ) (ν : Measure A) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (noiseLaw n m ν) := by unfold noiseLaw; infer_instance

instance trials_prob (P : Instance n) (m q : ℕ) (ν : Measure A) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (trialsLaw P m q ν) := by unfold trialsLaw; infer_instance

def trials (q : ℕ) (x : Reservoir n (budget m (q+1)) × Noise n m A) : Trials n m q A :=
  (x.2.2,fun i => simulate (unpack n (q+1) m x.1 i,x.2.1 i))

lemma trials_preserves (P : Instance n) (m q : ℕ) (ν : Measure A) [IsProbabilityMeasure ν] :
    MeasurePreserving (trials q) ((P.reservoirLaw (budget m (q+1))).prod (noiseLaw n m ν))
      (trialsLaw P m q ν) := by
  let μ := P.reservoirLaw (budget m (q+1))
  let σ := Measure.pi fun _ : Fin m => trialSeed n ν
  let U := Sample.uniformClock
  have h₁ := (measurePreserving_prodAssoc μ σ U).symm MeasurableEquiv.prodAssoc
  haveI : SFinite (P.reservoirLaw (budget m (q+1))) := inferInstance
  haveI : SFinite (Measure.pi fun _ : Fin m => P.reservoirLaw (q+1)) := inferInstance
  have h₂ := (unpack_preserves P m (q+1)).prod (MeasurePreserving.id σ)
  have h₃ := (measurePreserving_arrowProdEquivProdArrow (Reservoir n (q+1)) (TrialSeed n A) (Fin m)
    (fun _ => P.reservoirLaw (q+1)) (fun _ => trialSeed n ν)).symm
    (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
  have h₄ := measurePreserving_pi (fun _ : Fin m => (P.reservoirLaw (q+1)).prod (trialSeed n ν))
    (fun _ => (trialLaw P q ν).prod U) (f:=fun _ => simulate) (fun _ => simulate_preserves P q ν)
  exact Measure.measurePreserving_swap.comp
    (((h₄.comp (h₃.comp h₂)).prod (MeasurePreserving.id U)).comp h₁)

end FreeOrder.Upper.Small
end
