import FreeOrder.Upper.BottomNear
import FreeOrder.Upper.SplitClock
import FreeOrder.Upper.MeanDensity

/-! Fixed reindexings for fresh row samples. Each device uses exactly
its stated number of observations. Its private seed has a law independent
of all marginals. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Bottom FreeOrder.Upper.Ranks FreeOrder.Upper.Small
open scoped Classical
namespace FreeOrder.Upper.Clock

variable {n q k : ℕ} {S Y : Type} [MeasurableSpace S] [MeasurableSpace Y]
structure Device (q : ℕ) (S : Type) [MeasurableSpace S]
    (law : ∀ n : ℕ, Instance n → Fin n → Measure S) where
  A : Type
  space : MeasurableSpace A
  seed : Measure A
  prob : IsProbabilityMeasure seed
  read : Row q A → S
  meas : Measurable read
  mp : ∀ n (P : Instance n) (i : Fin n), MeasurePreserving read
    ((Measure.pi (fun _ : Fin q => P.law i)).prod seed) (law n P i)

attribute [instance] Device.space Device.prob

namespace Device
variable {L : ∀ n : ℕ, Instance n → Fin n → Measure S}
    {M : ∀ n : ℕ, Instance n → Fin n → Measure Y}

def pair (d : Device q S L) (e : Device k Y M) :
    Device (q+k) (S × Y) (fun n P i => (L n P i).prod (M n P i)) where
  A := d.A × e.A
  space := inferInstance
  seed := d.seed.prod e.seed
  prob := inferInstance
  read z := (d.read ((splitRow q k z.1).1,z.2.1),e.read ((splitRow q k z.1).2,z.2.2))
  meas := by
    have h := (splitRow q k).measurable.comp
      (measurable_fst : Measurable (Prod.fst : Row (q+k) (d.A × e.A) → _))
    exact (d.meas.comp (h.fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (e.meas.comp (h.snd.prodMk (measurable_snd.comp measurable_snd)))
  mp n P i := by
    have h := productPairShuffle_measurePreserving (Measure.pi (fun _ : Fin q => P.law i))
      (Measure.pi (fun _ : Fin k => P.law i)) d.seed e.seed
    haveI : IsProbabilityMeasure (L n P i) := by
      rw [← (d.mp n P i).map_eq]
      exact Measure.isProbabilityMeasure_map d.meas.aemeasurable
    haveI : IsProbabilityMeasure (M n P i) := by
      rw [← (e.mp n P i).map_eq]
      exact Measure.isProbabilityMeasure_map e.meas.aemeasurable
    exact ((d.mp n P i).prod (e.mp n P i)).comp
      (h.comp ((splitRow_preserves (P.law i) q k).prod (MeasurePreserving.id _)))

def fresh (d : Device q S L) (ν : Measure Y) [IsProbabilityMeasure ν] :
    Device q (S × Y) (fun n P i => (L n P i).prod ν) where
  A := d.A × Y
  space := inferInstance
  seed := d.seed.prod ν
  prob := inferInstance
  read z := (d.read (z.1,z.2.1),z.2.2)
  meas := (d.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd)
  mp n P i := by
    haveI : IsProbabilityMeasure (L n P i) := by
      rw [← (d.mp n P i).map_eq]
      exact Measure.isProbabilityMeasure_map d.meas.aemeasurable
    exact ((d.mp n P i).prod (MeasurePreserving.id ν)).comp
      ((measurePreserving_prodAssoc _ d.seed ν).symm MeasurableEquiv.prodAssoc)

def prepend (d : Device q S L) (ν : Measure Y) [IsProbabilityMeasure ν] :
    Device q (Y × S) (fun n P i => ν.prod (L n P i)) where
  A := d.A × Y
  space := inferInstance
  seed := d.seed.prod ν
  prob := inferInstance
  read z := ((d.fresh ν).read z).swap
  meas := measurable_swap.comp (d.fresh ν).meas
  mp n P i := by
    haveI : IsProbabilityMeasure (L n P i) := by
      rw [← (d.mp n P i).map_eq]
      exact Measure.isProbabilityMeasure_map d.meas.aemeasurable
    exact Measure.measurePreserving_swap.comp ((d.fresh ν).mp n P i)

def marked (q : ℕ) : Device q (Signals q)
    (fun _ P i => Measure.pi (fun _ : Fin q => marks P i)) where
  A := Fin q → ℝ
  space := inferInstance
  seed := Measure.pi fun _ => cutoffLaw
  prob := inferInstance
  read z j := (z.2 j,z.1 j)
  meas := measurable_pi_lambda _ fun j =>
    ((measurable_pi_apply j).comp measurable_snd).prodMk ((measurable_pi_apply j).comp measurable_fst)
  mp n P i := by
    have h := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin q) (fun _ => cutoffLaw)
      (fun _ => P.law i)).symm (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin q))
    exact h.comp Measure.measurePreserving_swap

def single : Device 1 (ℝ × ℝ) (fun _ P i => marks P i) where
  A := ℝ
  space := inferInstance
  seed := cutoffLaw
  prob := inferInstance
  read z := (z.2,z.1 0)
  meas := measurable_snd.prodMk ((measurable_pi_apply 0).comp measurable_fst)
  mp _ P i := Measure.measurePreserving_swap.comp
    ((measurePreserving_eval (fun _ : Fin 1 => P.law i) 0).prod (MeasurePreserving.id cutoffLaw))

abbrev MainSeed (q : ℕ) := Draws q × unitInterval
abbrev TimeSeed (q : ℕ) := ((ℝ × ℝ) × ℝ) × ℝ × MainSeed q

def mainLaw (q : ℕ) (P : Instance n) (i : Fin n) :=
  (drawLaw P i q).prod (volume : Measure unitInterval)
instance mainLaw_prob (q : ℕ) (P : Instance n) (i : Fin n) : IsProbabilityMeasure (mainLaw q P i) := by
  unfold mainLaw; infer_instance

def clocks (q : ℕ) : Device (1+(1+q)) (TimeSeed q)
    (fun _ P i => timeDraw P i (mainLaw q P i)) :=
  (single.fresh Sample.uniformClock).pair
    (((single.pair (marked q)).fresh (volume : Measure unitInterval)).prepend Sample.uniformClock)

def delivered (q : ℕ) : Device (1+(1+q)) (TimeSeed q × ℝ)
    (fun _ P i => TimeLaw.draw (fun j => timeDraw P j (mainLaw q P j)) i) :=
  (clocks q).fresh cutoffLaw
end Device
end FreeOrder.Upper.Clock
end
