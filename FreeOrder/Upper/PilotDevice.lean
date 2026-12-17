import FreeOrder.Upper.RowDevice
import FreeOrder.Upper.JointDensity
import FreeOrder.Upper.TrainedModel
import FreeOrder.Upper.BottomNearCDF

/-! The same measurable sampler works for every product law. A row
uses one reserve sample, one centered-hazard sample and m trigger
samples. Only the fresh uniform seeds are supplied by the learner. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Pooling FreeOrder.Upper.Ranks FreeOrder.Upper.Small
open scoped Classical
namespace FreeOrder.Upper.Clock.Device
variable {n k m : ℕ} {η ζ δ ξ x p q : ℝ}
abbrev Coins (m : ℕ) := (delivered m).A × ℝ
def coins (m : ℕ) : Measure (Coins m) := (delivered m).seed.prod Sample.uniformClock
instance coins_prob (m : ℕ) : IsProbabilityMeasure (coins m) := by unfold coins; infer_instance
def inspected (m : ℕ) (P : Instance n) (i : Fin n) := timeDraw P i (mainLaw m P i)
instance inspected_prob (m : ℕ) (P : Instance n) (i : Fin n) :
    IsProbabilityMeasure (inspected m P i) := by unfold inspected; infer_instance

theorem coin_projection (m : ℕ) :
    MeasurePreserving (fun z : Coins m => z.2) (coins m) Sample.uniformClock := measurePreserving_snd

def decode (m : ℕ) (z : Row (1+(1+m)) (Coins m)) := (delivered m).read (z.1,z.2.1)
lemma decode_meas (m : ℕ) : Measurable (decode m) :=
  (delivered m).meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

theorem decode_preserves (P : Instance n) (i : Fin n) (m : ℕ) :
    MeasurePreserving (decode m) ((Measure.pi (fun _ : Fin (1+(1+m)) => P.law i)).prod (coins m))
      (TimeLaw.draw (inspected m P) i) := by
  let μ := Measure.pi (fun _ : Fin (1+(1+m)) => P.law i)
  have h := (measurePreserving_prodAssoc μ (delivered m).seed Sample.uniformClock).symm
    MeasurableEquiv.prodAssoc
  exact ((delivered m).mp n P i).comp (measurePreserving_fst.comp h)

structure Pilot (n k m : ℕ) (η ζ δ : ℝ) where
  a : Reservoir n k → ℝ
  b : Reservoir n k → ℝ
  ma : Measurable a
  mb : Measurable b
  pos : ∀ y, 0 < b y
  F : Reservoir n k → MainSeed m → ℝ
  meas : Measurable (Function.uncurry F)
  law : ∀ y, ∀ P : Instance n, ∀ i, ∀ g : ℝ → ℝ, Measurable g →
    (∀ t, g t ∈ Icc (0:ℝ) 1) →
    (∫ z, g (F y z) ∂mainLaw m P i) =
      ∫ t in (0:ℝ)..1, g t * meanDensity P i m η (a y) ζ (empiricalPath y (a y) (b y) (1+δ)) t

theorem pilot_exists (m : ℕ) {a b : Reservoir n k → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hp : ∀ y, 0 < b y)
    (hv : Measurable (fun z : Reservoir n k × ℝ => threshold (empiricalTail z.1 (a z.1)) (b z.1) z.2))
    (hη : η ∈ Ico (0:ℝ) 1) (hζ : |ζ| * (projectionNorm η*2) ≤ 1/5) (δ : ℝ) :
    ∃ D : Pilot n k m η ζ δ, D.a = a ∧ D.b = b := by
  have hX : Measurable (Function.uncurry (fun y => empiricalPath y (a y) (b y) (1+δ))) :=
    hv.const_mul _
  obtain ⟨F,hF,havg⟩ := time_sampler m ha hX hη hζ
  exact ⟨⟨a,b,ha,hb,hp,F,hF,fun y => havg y n⟩,rfl,rfl⟩

namespace Pilot
variable (D : Pilot n k m η ζ δ)

lemma meas_F (y : Reservoir n k) : Measurable (D.F y) := D.meas.comp measurable_prodMk_left

def schedule (x p q ξ : ℝ) :
    Near.Sampler n k (1+(1+m)) (Coins m) (TimeSeed m) where
  row _ := decode m
  row_meas _ := decode_meas m
  time y _ := reservedTime (D.a y) x p q (TimeLaw.terminalSplit ξ) (D.F y)
  time_meas _ := by
    let Z := Reservoir n k × TimeSeed m
    have hs : Measurable (fun z : Z => z.2.1.1) := measurable_fst.comp (measurable_fst.comp measurable_snd)
    have h₀ := D.ma.comp (measurable_fst : Measurable (Prod.fst : Z → Reservoir n k))
    have hr : Measurable (fun z : Z => retain (D.a z.1) z.2.1.1) :=
      Measurable.ite (measurableSet_lt (hs.fst.mul h₀) hs.snd) hs.snd measurable_const
    have hb : Measurable (fun z : Z => bias (D.a z.1) x p q z.2.1.1) :=
      ((hs.snd.sub hr).const_mul _).add
        (((measurable_id.indicator measurableSet_Iic).comp hr).const_mul _)
    exact Measurable.ite (measurableSet_le (measurable_fst.comp (measurable_snd.comp measurable_snd)) hb)
      ((split_meas _).comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
      (D.meas.comp (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  cut := D.a
  bonus := D.b
  cut_meas := D.ma
  bonus_meas := D.mb
  positive := D.pos

def model (y : Reservoir n k) (P : Instance n) (hP : ∀ i, ∀ᵐ z ∂P.law i, z ≤ 1)
    (ha : 0 ≤ D.a y) (hax : 2*D.a y ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q*x ≤ 1)
    (hξ : 0 < ξ) (hη : η ∈ Ico (0:ℝ) 1) (hζ : |ζ| * (projectionNorm η*2) ≤ 1/5) :
    TimeLaw ((D.schedule x p q ξ).time y) (inspected m P) :=
  trainedModel P y hP ha hax hp hpq hq hξ (D.pos y) hη hζ δ (D.F y) (D.meas_F y) (D.law y P)
end Pilot
end FreeOrder.Upper.Clock.Device
end
