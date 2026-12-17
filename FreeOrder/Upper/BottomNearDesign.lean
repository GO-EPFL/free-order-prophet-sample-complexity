import FreeOrder.Upper.BottomNearInputs
import FreeOrder.Upper.InspectionFloor
import FreeOrder.Upper.EmpiricalInterior

/-! Verify the calibration conditions uniformly over all model parameters
from the fixed-cap empirical pilot and the chosen clock design. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main FreeOrder.Upper.Clock.TimeLaw
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Near
local notation "C₀" => Cert.IID.Scalar.fraction
variable {n m q : ℕ} {A S : Type} [MeasurableSpace A] [MeasurableSpace S]
variable {l K τ a b θ : ℝ} {G : Design l} {R : Scale G K τ}
    {P : Instance n} {y : Reservoir n m}

namespace Inputs
variable (I : Inputs G R P y a b)

include I in
lemma energy_bound : energy P ≤ (1/8000000:ℝ)^2 :=
  (energy_le P I.total R.he.le I.mean).trans R.mass

include I in
lemma poisson : poissonValue (pilotTail y) ≤ 1/100 :=
  (Far.pilot_regular P y I.model I.total I.support (I.pilot.trans R.pilot) I.energy_bound).2.2.1

include I in
lemma clock_duration (hl : Far.RateFloor l) :
    (∫ t in Icc (0:ℝ) 1, flowSurvival (empiricalTail y a) (threshold (empiricalTail y a) b) t) = C₀ := by
  have hcut : 2*a ≤ 1/4000000 := by
    linarith only [I.root,R.cut,mul_le_mul_of_nonneg_left I.small G.hA.le]
  exact empirical_duration_of_domain P y hl I.model I.total I.support (I.pilot.trans R.pilot)
    I.energy_bound I.positive.le hcut I.minimum (I.small.trans_lt R.interior)

include I in
lemma band : R.d ≤ ∑ i, ((censored P a).law i).real (Icc R.x R.u) := by
  have htotal : (censored P a).totalFirstMoment ≤ 6 :=
    (Finset.sum_le_sum fun i _ => moment_censored_le P a i I.model.1).trans I.total
  exact R.band _ (censored_bounded P a I.model.1) htotal b I.bound.1
    (objective_small P y I.model.1 (G.hl.trans_le I.bound.1) (I.distance a I.positive.le) I.pilot I.small)

include I in
lemma cut_size : 2*a ≤ G.x :=
  (G.cutoff_size (I.bound.1.trans (I.bound.2.trans (by norm_num))) I.root
    (I.small.trans (R.small.trans R.limits))).1

end Inputs

structure Fits (G : Design l) (P : Instance n) (y : Reservoir n m)
    (a b : ℝ) {T : Fin n → S → ℝ} {ν : Fin n → Measure S} (B : TimeLaw T ν) : Prop where
  split : B.τ = terminalSplit G.ξ
  reserve : ∀ i, B.r i = reserveChance P i a G.x G.p G.q
  density : ∀ i, B.ρ i = meanDensity P i G.m G.η a G.ζ (empiricalPath y a b (1+G.δ))

lemma window (R : Scale G K τ) (hθ : θ ∈ Icc (1-R.r) (1+R.r)) : |θ-1| ≤ R.r :=
  abs_le.mpr ⟨by linarith only [hθ.1],by linarith only [hθ.2]⟩

lemma window_unit (R : Scale G K τ) (hθ : θ ∈ Icc (1-R.r) (1+R.r)) : θ ∈ Ico (0:ℝ) 3 := by
  have h := R.limits.trans G.limits.small
  exact ⟨by linarith only [h,hθ.1],by linarith only [h,hθ.2]⟩

lemma inspection {T : Fin n → S → ℝ} {ν : Fin n → Measure S} {B : TimeLaw T ν}
    (I : Inputs G R P y a b) (F : Fits G P y a b B) (hθ : θ ∈ Icc (1-R.r) (1+R.r)) :
    InspectionBounds B P y a b l θ G.δ G.η G.K (G.amplitude P) :=
  G.model_bounds B P y I.model.1 I.positive.le I.bound I.root
    (I.small.trans (R.small.trans R.limits)) I.poisson (I.pilot.trans (R.small.trans R.limits))
    ((window R hθ).trans R.limits) (hθ.2.trans (add_le_add le_rfl R.window))
    (I.flow _ I.positive.le _ (G.hl.trans_le I.bound.1)) F.reserve F.density

namespace Sampler
variable (D : Sampler n m q A S) (ν : Fin n → Measure S) [∀ i, IsProbabilityMeasure (ν i)]
    (B : TimeLaw (D.time y) ν) (I : Inputs G R P y (D.cut y) (D.bonus y))
    (F : Fits G P y (D.cut y) (D.bonus y) B)
include F I in
theorem calibrates_of_design (hl : Far.RateFloor l) (σ : Measure A) [IsProbabilityMeasure σ]
    (h : D.Access P σ ν) :
    Calibrates (D.experiment.scoreLaw σ P y) C₀ R.r (slope R.x R.d) (Scale.radius (G:=G) P y) := by
  have h₁ : (1:ℝ) ∈ Icc (1-R.r) (1+R.r) :=
    ⟨sub_le_self _ R.hr.le,le_add_of_nonneg_right R.hr.le⟩
  have H := inspection I F h₁
  have hd := I.distance _ I.positive.le
  have hm := (empirical_mass_bound P y I.model.1 I.total I.bound.2 hd
    (I.pilot.trans (R.small.trans (R.limits.trans G.limits.small)))).1
  have hr (i : Fin n) : G.K*moment P i ≤ 1/1000 :=
    (mul_le_mul_of_nonneg_left ((I.mean i).trans (R.small.trans R.limits))
      G.positive_K.le).trans G.limits.means
  refine D.calibrated y P ν B I.model.1 σ h I.bound.2
    ((empirical_value_mono y _).trans I.poisson) hm
    (fun i => (H.reserve i).trans ((hr i).trans (by norm_num)))
    (fun i _ ht => (by norm_num : (2:ℝ)/5 ≤ 999/1000).trans (H.density_lower I.model.1 i (hr i) ht))
    R.hx R.hxu (R.hu.le.trans I.bound.1) I.band (R.limits.trans (G.limits.small.trans (by norm_num)))
    ?_ ?_ (R.radius_small P y I.total I.mean I.pilot)
  · intro θ hθ
    exact G.alive_lower B P y (inspection I F hθ) I.model.1 (D.meas y) I.total I.positive I.root
      hd (I.small.trans (R.small.trans R.limits)) (I.pilot.trans (R.small.trans R.limits))
      ((window R hθ).trans R.limits) (fun i => (I.mean i).trans (R.small.trans R.limits))
      (right_mem_Icc.mpr zero_le_one)
  exact (H.duration_error I.model.1 (D.meas y) G.positive_K.le hd (I.clock_duration hl)).trans
    (Scale.radius_le (G:=G) P y)

end Sampler
end FreeOrder.Upper.Small.Near
end
