import FreeOrder.Upper.BottomNearDesign

/-! Reduction of the entire learning problem to the pointwise reward
inequality, with all stochastic and measurability obligations discharged. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main FreeOrder.Upper.Clock.TimeLaw
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Near
local notation "C₀" => Cert.IID.Scalar.fraction
variable {n m q : ℕ} {A S : Type} [MeasurableSpace A] [MeasurableSpace S]
variable {l K τ : ℝ} {G : Design l} {R : Scale G K τ}
    {P : Instance n} {y : Reservoir n m}

def Pointwise (G : Design l) (K τ : ℝ) : Prop :=
    ∀ {n m : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ} {ν : Fin n → Measure S}
      [∀ i, IsProbabilityMeasure (ν i)] (B : TimeLaw T ν) (P : Instance n) (y : Reservoir n m)
      {a b θ : ℝ} (hP : domain P m) (hT : ∀ i, Measurable (T i))
      (H : InspectionBounds B P y a b l θ G.δ G.η G.K (G.amplitude P)),
      P.totalFirstMoment ≤ 6 → (∀ i, moment P i ≤ τ) →
      pilotError P y ≤ τ → |θ-1| ≤ τ →
      0 < a → a = G.A*objective (empiricalTail y a) b → objective (empiricalTail y a) b ≤ τ →
      tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y →
      deployedLoss P y a b θ ≤ (8/b)*(72*(pilotError P y)^2 / b^2 + 2*(θ-1)^2)*P.totalFirstMoment →
      B.τ = terminalSplit G.ξ →
      (∀ i, B.r i = reserveChance P i a G.x G.p G.q) →
      (∀ i, B.ρ i = meanDensity P i G.m G.η a G.ζ (empiricalPath y a b (1+G.δ))) →
      let L := B.run P hP.1 hT a H.meas
      (terminalCoefficient-G.e)*(∑ i, reserveChance P i a G.x G.p G.q * moment P i) ≤ L.terminal →
      C₀*P.expectedMaximum + G.κ/4*energy P - K*(pilotError P y)^2 - K*(θ-1)^2 +
          b*(C₀ - ∫ t in (0:ℝ)..1, alive L.c L.d t) ≤
        (placement T hT a (inspectionPath y a b θ) H.meas).schedule.plan.payoff P
          (Measure.pi (TimeLaw.draw ν))

namespace Sampler
variable (D : Sampler n m q A S) (ν : Fin n → Measure S) [∀ i, IsProbabilityMeasure (ν i)]
    (B : TimeLaw (D.time y) ν) (I : Inputs G R P y (D.cut y) (D.bonus y))
    (F : Fits G P y (D.cut y) (D.bonus y) B)

include F I in
theorem good_of_bounds (hl : Far.RateFloor l) (σ : Measure A) [IsProbabilityMeasure σ]
    (h : D.Access P σ ν) (pay : Pointwise G K τ) :
    D.experiment.GoodPilot σ P C₀ R.r (slope R.x R.d) R.J (G.κ/4) y := by
  refine Or.inr ⟨Scale.radius (G:=G) P y,R.radius_sq P y,
    D.calibrates_of_design ν B I F hl σ h,?_⟩
  have hd := I.distance _ I.positive.le
  have hlim := R.small.trans R.limits
  have hloc := R.small.trans R.local_bound
  have hpay (θ : ℝ) (hθ : θ ∈ Icc (1-R.r) (1+R.r)) :=
    G.guarantees B P y (inspection I F hθ) I.model.1 (D.meas y) I.total F.split F.reserve
      I.positive I.root hd (I.small.trans hlim) (I.pilot.trans hlim)
        ((window R hθ).trans R.limits) (fun i => (I.mean i).trans hlim)
  intro i
  cases i with
  | none =>
    refine ⟨-D.bonus y,?_,?_⟩
    · rw [abs_neg,abs_of_pos (D.positive y)]
      exact I.bound.2.trans ((by norm_num : (1:ℝ)/4 ≤ 1).trans R.hJ)
    intro θ hθ
    have H := inspection I F hθ
    have hθ' : |θ| ≤ 2 := abs_le.mpr ⟨by linarith only [H.mult.1],
      by linarith only [H.mult.2,H.elevation.2]⟩
    have hv := pay B P y I.model (D.meas y) H I.total (fun j => (I.mean j).trans hloc)
      (I.pilot.trans hloc) ((window R hθ).trans R.local_bound) I.positive I.root
      (I.small.trans hloc) hd (I.loss _ I.positive.le _ (D.positive y) _ hθ' H.deviation)
      F.split F.reserve F.density (hpay θ hθ).1
    rw [D.value_eq y P σ ν h,D.cdf_eq y P ν B I.model.1 σ h (window_unit R hθ)]
    change C₀*P.expectedMaximum + G.κ/4*energy P - R.J*(pilotError P y)^2 +
      -(D.bonus y)*(D.duration y P ν B I.model.1 θ-C₀) - R.J*(θ-1)^2 ≤
        (D.pure y θ).schedule.plan.payoff P (Measure.pi (TimeLaw.draw ν))
    refine le_trans ?_ hv
    change _ ≤ C₀*P.expectedMaximum + G.κ/4*energy P - K*(pilotError P y)^2 - K*(θ-1)^2 +
      D.bonus y*(C₀-D.duration y P ν B I.model.1 θ)
    linarith only [mul_le_mul_of_nonneg_right R.hK (sq_nonneg (pilotError P y)),
      mul_le_mul_of_nonneg_right R.hK (sq_nonneg (θ-1))]
  | some i =>
    refine ⟨1-B.r i,?_,?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (B.reserve i).2)]
      exact (sub_le_self _ (B.reserve i).1).trans R.hJ
    intro θ hθ
    rw [D.value_eq y P σ ν h,D.cdf_eq y P ν B I.model.1 σ h (window_unit R hθ)]
    refine le_trans ?_ ((hpay θ hθ).2 i)
    change C₀ + 0 - R.J*(pilotError P y)^2 + (1-B.r i)*(D.duration y P ν B I.model.1 θ-C₀) -
      0*(θ-1)^2 ≤ B.r i*C₀+(1-B.r i)*D.duration y P ν B I.model.1 θ
    linarith only [mul_nonneg (zero_le_one.trans R.hJ) (sq_nonneg (pilotError P y))]

end Sampler

theorem near_of_estimate (hl : Far.RateFloor l) (h : Estimate G) : NearEstimate l := by
  obtain ⟨K,τ,_,ht,hpay⟩ := h
  obtain ⟨R⟩ := scale_exists G K ht
  obtain ⟨t₀,ht₀,hchoose⟩ := choose hl G R
  refine ⟨t₀,ht₀,1+(1+G.m),R.e,G.κ/4,R.J,slope R.x R.d,R.r,R.e,R.he,
    div_pos G.hκ.1 (by norm_num),by linarith only [G.hκ.2],zero_lt_one.trans_le R.hJ,
    slope_pos R.hx R.hd,R.hr,R.he,?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with m hm
  haveI : NeZero m := ⟨hm.ne'⟩
  intro n _
  obtain ⟨V,hV⟩ := hchoose n m
  let D := V.schedule G.x G.p G.q G.ξ
  refine ⟨Device.Coins G.m,inferInstance,Device.coins G.m,inferInstance,
    ⟨_,Device.coin_projection G.m⟩,D.experiment,?_⟩
  intro P hP hM hs
  filter_upwards [regular_ae P hP] with y hy
  intro hD hnear
  have I : Inputs G R P y (D.cut y) (D.bonus y) := ⟨hV y hnear,hy,hP,hM,hs,hD⟩
  let B := V.model y P hP.1 I.positive.le I.cut_size G.hp.1.le G.hp.2 G.hqx G.hξ G.prefix_mem G.hζ
  have hfit : Fits G P y (D.cut y) (D.bonus y) B := ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  have hacc : D.Access P (Device.coins G.m) (Device.inspected G.m P) :=
    fun i => Device.decode_preserves P i G.m
  exact D.good_of_bounds (Device.inspected G.m P) B I hfit hl (Device.coins G.m) hacc hpay

theorem first_of_estimate (hl : Far.RateFloor l) (h : Estimate G) : FirstRate C₀ :=
  rate_of_near hl (near_of_estimate hl h)

end FreeOrder.Upper.Small.Near
end
