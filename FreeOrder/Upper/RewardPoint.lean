import FreeOrder.Upper.RewardPrefix

/-! A lower bound for the deployed row at each point on the prefix. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main FreeOrder.Upper.Small.Far
namespace FreeOrder.Upper.Clock.Design
open TimeLaw
variable {l a b θ ε t : ℝ} (D : Design l)
variable {n k : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ}
  {ν : Fin n → Measure S} [∀ j, IsProbabilityMeasure (ν j)]
  {B : TimeLaw T ν} {P : Instance n} {y : Reservoir n k}
  (H : InspectionBounds B P y a b l θ D.δ D.η D.K (D.amplitude P))
  (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hT : ∀ j, Measurable (T j))

def exactValue (P : Instance n) (a b : ℝ) := curve (censored P a).tailCount b
lemma value_at (P : Instance n) (a b t : ℝ) :
    exactValue P a b (1-t) = threshold (censored P a).tailCount b t := by
  rw [exactValue,curve,sub_sub_cancel]

include hP in
lemma exact_nonneg (hb : 0 < b) (a : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ exactValue P a b t := by
  let Y := censored P a
  have hi := tail_supported Y (censored_bounded P a hP)
  have hv := threshold_flow hi Y.tailCount_nonnegative hb
  exact hv.2.2.1.symm.trans_le (hv.2.1.monotone (sub_nonneg.mpr ht.2))

include H hP hT in
lemma benefit_close (i : Fin n) (hp : 0 < moment P i)
    (he : ε ∈ Icc 0 D.precision) (hm : moment P i ≤ ε) (ha : 2*a ≤ D.floor)
    (ht : t ∈ Icc D.η 1)
    (hv : |threshold (censored P a).tailCount b t - referencePath b t| ≤ ε)
    (hq : |alive (B.run P hP hT a H.meas).c (B.run P hP hT a H.meas).d (1-t) -
      referenceSurvival t| ≤ ε) :
    let Z := B.run P hP hT a H.meas
    let Y := censored P a
    |omitOne Z.c Z.d i (1-t) * benefit Y (exactValue P a b) i (1-t) -
        moment P i * observed (actualProfile P i hP hp,b) t| ≤ D.valueError*ε*moment P i := by
  intro Z Y
  let u := omitOne Z.c Z.d i (1-t)
  let h := benefit Y (exactValue P a b) i (1-t)
  have ht' := D.prefix_time ht
  have hu := omitted_error Z.c Z.d (1-t) (B.run_unit P hP hT H.meas a ht') i
  have h₁ : |u-referenceSurvival t| ≤ D.maxRate*ε+ε := by
    refine (abs_sub_le _ (alive Z.c Z.d (1-t)) _).trans (add_le_add ?_ hq)
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact hu.2.trans ((D.cumulative_bounds H hP hT i ht).2.trans
      (mul_le_mul_of_nonneg_left hm D.rate_pos.le))
  have hh : h ∈ Icc 0 (moment P i) := benefit_bounds P i hP (exact_nonneg hP H.positive a ht')
  have h₂ : |u*h-referenceSurvival t*h| ≤ (D.maxRate*ε+ε)*moment P i := by
    rw [← sub_mul,abs_mul,abs_of_nonneg hh.1]
    exact mul_le_mul h₁ hh.2 hh.1 ((abs_nonneg _).trans h₁)
  have hf := D.floor_le H.hb.1
  have he' := he.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ := (transfer_raisedExcess P i hP hp H.ha H.positive D.hη.1 ht.1
    (ha.trans hf) (he'.trans hf) (X:=threshold Y.tailCount b) hv).trans
      (D.scaled_excess H.hb.1 he.1 hp.le)
  have hr : referenceSurvival t*h = raisedExcess Y i (threshold Y.tailCount b) t := by
    unfold h benefit
    rw [value_at]
    rfl
  rw [← hr] at h₃
  exact ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃)).trans_eq (by unfold valueError; ring)

def idealPayment (m r A : ℝ) (z : ProfileScale) (t : ℝ) :=
  m*observed z t * (m*integratedTail z t + m*idealTilt (z.1,(1+D.δ)*z.2) D.η A t - r)

include H hP hT in
lemma prefix_income (i : Fin n) (hp : 0 < moment P i)
    (he : ε ∈ Icc 0 D.precision) (hm : moment P i ≤ ε) (hm' : moment P i ≤ D.τ)
    (ha : 2*a ≤ D.floor) (ht : t ∈ Icc D.η 1)
    (hv : |threshold (censored P a).tailCount b t - referencePath b t| ≤ ε)
    (hx : ∀ u ∈ Icc D.η 1, |empiricalPath y a b θ u - referencePath b u| ≤ ε)
    (hx' : ∀ u ∈ Icc D.η 1,
      |empiricalPath y a b (1+D.δ) u - referencePath ((1+D.δ)*b) u| ≤ ε)
    (hq : |alive (B.run P hP hT a H.meas).c (B.run P hP hT a H.meas).d (1-t) -
      referenceSurvival t| ≤ ε) :
    let Z := B.run P hP hT a H.meas
    let Y := censored P a
    let v := exactValue P a b
    D.idealPayment (moment P i) (B.r i) (D.amplitude P i) (actualProfile P i hP hp,b) t -
      D.κ/8*(moment P i)^2 - 2*costAt Y i (inspectionPath y a b θ) v (1-t) ≤
      rowIncome Z.c Z.d Z.pay (benefit Y v) v i (1-t) := by
  intro Z Y v
  have ht' := D.prefix_time ht
  have hs := B.run_unit P hP hT H.meas a ht'
  have hr := H.density_control hP i ht'
  have hk := (mul_le_mul_of_nonneg_left hm' D.positive_K.le).trans D.limits.means
  have hρ : B.ρ i (1-t) ∈ Icc (0:ℝ) 2 :=
    ⟨by linarith only [(abs_le.mp hr).1,hk],by linarith only [(abs_le.mp hr).2,hk]⟩
  have hA : |B.ρ i (1-t)-1+(Z.c i+cumulative Z.d i (1-t))-B.r i| ≤
      (2*D.K+D.maxRate)*moment P i := by
    rw [add_mul]
    have hh : Z.c i+cumulative Z.d i (1-t) ≤ D.maxRate * moment P i :=
      (D.cumulative_bounds H hP hT i ht).2
    have hn : 0 ≤ Z.c i+cumulative Z.d i (1-t) := (hs i).1
    apply abs_le.mpr
    constructor <;> linarith only [hh,hn,(B.reserve i).1,H.reserve i,
      (abs_le.mp hr).1,(abs_le.mp hr).2]
  exact D.point_bound he ⟨hp.le,hm⟩ (omit_unit i hs) (B.reserve i) (H.reserve i) hρ hr
    (survival_erase (Finset.mem_univ i) Z.c (cumulative Z.d) (1-t))
    (benefit_bounds P i hP (exact_nonneg hP H.positive a ht'))
    (costAt_nonneg Y i _ v (1-t)) (exact_step P i B hP hT H.meas H.ha H.cap ht' (H.relevant ht') v)
    hA (D.gain_close H hP hT i hp he hm ha ht hx hx')
    (D.benefit_close H hP hT i hp he hm ha ht hv hq)

end FreeOrder.Upper.Clock.Design
end
