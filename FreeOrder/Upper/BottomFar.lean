import FreeOrder.Upper.BottomFarPlan
import FreeOrder.Upper.BottomFarReward

/-! The fixed-gap branch, including optimization, deployment and the
two true-law guarantees. All numerical choices are uniform in n. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Far
variable {n m q : ℕ} {A : Type} [MeasurableSpace A] {l p t₀ : ℝ}
local notation "C" => Cert.IID.Scalar.fraction

lemma cap_lower (P : Instance n) (hP : domain P m) (i : Fin n) :
    C+1/5 ≤ (capOnly n).reachProbability P (Measure.dirac ()) i :=
  le_trans (by linarith only [hP.2.2.1,Cert.IID.Scalar.fractionBounds.2])
    (capOnly_reach P i (P.integrable_maximum_of_bounded hP.1))

lemma length_unit (P : Instance n) (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    {w : ℝ → ℝ} (hw : Measurable w) : length hw P ≤ 1 := by
  have hd := (blocks hw P hb).hd
  have hi : IntervalIntegrable (stay hw P) volume 0 1 :=
    (ac_survival (fun _ => 0) _ hd Finset.univ).continuousOn.intervalIntegrable
  have hh := intervalIntegral.integral_mono_on zero_le_one hi (intervalIntegrable_const (c:=(1:ℝ)))
    (fun _ ht => (stay_unit hw P hb ht).2)
  simpa only [length,intervalIntegral.integral_const,sub_zero,one_smul] using hh

lemma raw_guarantee (hl : RateFloor l)
    (P : Instance n) (hP : domain P m) (hS : P.totalFirstMoment ≤ 6)
    (y : Reservoir n m) (hy : ∀ i j, y i j ≤ 1)
    (hD : pilotError P y ≤ 1/4000000) (hQ : energy P ≤ (1/8000000:ℝ)^2)
    (hfar : t₀ ≤ distance l y) :
    let hl' : l ≤ 1/4 := by linarith only [hl.2.1]
    let hw := curve_meas (pilot_integrable y) (pilot_nonneg y) (rate_pos y hl.1 hl')
    let π := (uniform n hw).schedule.plan
    let err := (1/l)^2*energy P + pilotError P y/l
    C*P.expectedMaximum + min t₀ (3*l) - (2*Real.sqrt (energy P) + 2*pilotError P y + err) ≤
      π.payoff P (Sample.clocksLaw n) ∧
    ∀ i, C-err ≤ π.reachProbability P (Sample.clocksLaw n) i := by
  intro hl' hw π err
  let N := pilotTail y
  let b := rate l y
  have hN := pilot_integrable y
  have hn := pilot_nonneg y
  have hm := pilot_antitone y
  have hb : 0 < b := rate_pos y hl.1 hl'
  obtain ⟨hmass,hlo,hhi,hgap⟩ := pilot_regular P y hP hS hy hD hQ
  obtain ⟨hmem,hT,hsmall⟩ := hl.2.2 N hN hn hm (pilot_zero y hy) hmass hlo hhi
  have hbl : l ≤ b := hmem.1
  have hbu : b ≤ 1 := hmem.2.le.trans (by norm_num)
  have hsmallV : threshold N b 1 < 1 :=
    (threshold_small hN hn hm hhi hb).trans_lt (by linarith only [hmem.2,show b = optimalRate N l (1/4) from rfl])
  have hd := pilot_distance P y hP.1 hy
  have hloss : |length hw P-expectedLength N b| ≤ err := by
    have h₁ := length_error P hP.1 hN hn hm hl.1 hbl hsmallV
    change |length hw P - expectedLength N b| ≤ (1/l)^2*energy P + tailDistance (pilotTail y) P.tailCount/l at h₁
    rw [hd] at h₁
    exact h₁
  have hbase : C ≤ expectedLength N b := hT
  have herr : 0 ≤ err := (abs_nonneg _).trans hloss
  refine ⟨?_,fun i => le_trans (by linarith only [hbase,(abs_le.mp hloss).1])
    (reach_lower hw P hP.1 i)⟩
  have hpay : threshold N b 1 - pilotError P y ≤ π.payoff P (Sample.clocksLaw n) + b*length hw P := by
    have h := lower_bonus P hP.1 hN hn hb hsmallV
    change threshold N b 1 - tailDistance (pilotTail y) P.tailCount ≤ _ at h
    rw [hd] at h
    exact h
  have he : threshold N b 1 - C*(poissonValue N + b) = distance l y :=
    (minimizing_rate hN hn hl.1 hl').2.1
  have hD₀ : 0 ≤ pilotError P y := integral_nonneg fun _ => abs_nonneg _
  have hgap' : C * (P.expectedMaximum - poissonValue N) ≤ 2*Real.sqrt (energy P) + pilotError P y :=
    (mul_le_mul_of_nonneg_left hgap fraction_pos.le).trans
      (mul_le_of_le_one_left (by positivity) fraction_lt.le)
  rcases lt_or_ge (distance l y) (4*l) with hnear|hlarge
  · have hT' : expectedLength N b = C := (hsmall hnear).2
    have htime : b*(length hw P-C) ≤ err :=
      (mul_le_mul_of_nonneg_left (show length hw P-C ≤ err by rw [← hT'];exact (abs_le.mp hloss).2) hb.le).trans
      (mul_le_of_le_one_left herr hbu)
    linarith only [hgap',hfar,he,hpay,htime,min_le_left t₀ (3*l)]
  have htime : b*(length hw P-C) ≤ distance l y - min t₀ (3*l) + err := by
    rcases hbl.eq_or_lt with heq|hstrict
    · rw [← heq]
      have he' := mul_le_mul_of_nonneg_left (length_unit P hP.1 hw) hl.1.le
      linarith only [he',hlarge,herr,min_le_right t₀ (3*l),mul_nonneg hl.1.le fraction_pos.le]
    have hT' : expectedLength N b = C :=
      (minimum_duration hN hn hm hl.1 hl' hmem.2).2 hstrict
    have ht' := (mul_le_mul_of_nonneg_left
      (show length hw P-C ≤ err by rw [← hT'];exact (abs_le.mp hloss).2) hb.le).trans
        (mul_le_of_le_one_left herr hbu)
    linarith only [ht',hfar,min_le_left t₀ (3*l)]
  linarith only [hgap',he,hpay,htime]


lemma choose_scales (hl : 0 < l) (ht : 0 < t₀) :
    ∃ p δ a : ℝ, p ∈ Icc (0:ℝ) 1 ∧ 0 < δ ∧ 0 < a ∧ δ ≤ 1/4000000 ∧
      6*a ≤ (1/8000000:ℝ)^2 ∧ 6*a ≤ p ∧
      (1/l)^2*(6*a) + δ/l ≤ p/5 ∧
      2*Real.sqrt (6*a) + 2*δ + p/5 + 2*p ≤ min t₀ (3*l) := by
  let p := min 1 (min t₀ (3*l)/10)
  have hp : 0 < p := by unfold p; positivity
  have hp₁ : p ≤ 1 := min_le_left _ _
  have hp₂ : p ≤ min t₀ (3*l)/10 := min_le_right _ _
  let δ := min (1/4000000) (min (p/10) (p*l/10))
  let a := min (min ((1/8000000:ℝ)^2) p) (min ((p/2)^2) ((p/10)*l^2))/6
  have hδ : 0 < δ := by unfold δ; positivity
  have ha : 0 < a := by unfold a; positivity
  have hd : δ ≤ p/10 := (min_le_right _ _).trans (min_le_left _ _)
  have hdl : δ/l ≤ p/10 := (div_le_iff₀ hl).mpr
    (((min_le_right _ _).trans (min_le_right _ _)).trans_eq (by ring))
  have he : 6*a = min (min ((1/8000000:ℝ)^2) p) (min ((p/2)^2) ((p/10)*l^2)) := by
    unfold a; ring
  have he₁ : 6*a ≤ min ((1/8000000:ℝ)^2) p := he.trans_le (min_le_left _ _)
  have he₂ : 6*a ≤ min ((p/2)^2) ((p/10)*l^2) := he.trans_le (min_le_right _ _)
  have hs : Real.sqrt (6*a) ≤ p/2 := Real.sqrt_le_iff.mpr ⟨by positivity,he₂.trans (min_le_left _ _)⟩
  have hm : (1/l)^2*(6*a) ≤ p/10 := by
    rw [one_div,inv_pow,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    exact he₂.trans (min_le_right _ _)
  exact ⟨p,δ,a,⟨hp.le,hp₁⟩,hδ,ha,min_le_left _ _,he₁.trans (min_le_left _ _),
    he₁.trans (min_le_right _ _),by linarith only [hm,hdl],by linarith only [hs,hd,hp₂,hp]⟩

theorem far_estimate (hl : RateFloor l) (ht : 0 < t₀) :
    ∃ p δ a : ℝ, p ∈ Icc (0:ℝ) 1 ∧ 0 < δ ∧ 0 < a ∧
    ∀ {n m q : ℕ} {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
      {u : A → ℝ} (hν : MeasurePreserving u ν Sample.uniformClock) (η c K κ : ℝ),
      0 ≤ K → κ ≤ 1 → ∀ P : Instance n, domain P m → P.totalFirstMoment ≤ 6 →
      (∀ i, means P i ≤ a) → ∀ y : Reservoir n m, (∀ i j, y i j ≤ 1) →
      pilotError P y ≤ δ → t₀ ≤ distance l y →
      (experiment q hν.measurable hl.1 (by linarith only [hl.2.1]) p).GoodPilot ν P C η c K κ y := by
  obtain ⟨p,δ,a,hp,hδ,ha,hd,h₁,h₂,h₃,h₄⟩ := choose_scales hl.1 ht
  refine ⟨p,δ,a,hp,hδ,ha,?_⟩
  intro n m q A inst ν hprob u hν η c K κ hK hκ P hP hS hmeans y hy hD hfar
  have hl' : l ≤ 1/4 := by linarith only [hl.2.1]
  let hw := curve_meas (pilot_integrable y) (pilot_nonneg y) (rate_pos y hl.1 hl')
  let π := (uniform n hw).schedule.plan
  let E := experiment (n:=n) (m:=m) q hν.measurable hl.1 hl' p
  let err := (1/l)^2*energy P + pilotError P y/l
  have he := energy_le P hS ha.le hmeans
  have herr : err ≤ p/5 :=
    (add_le_add (mul_le_mul_of_nonneg_left he (sq_nonneg _))
      (div_le_div_of_nonneg_right hD hl.1.le)).trans h₃
  have hE : κ*energy P ≤ p := (mul_le_of_le_one_left (energy_nonneg P) hκ).trans (he.trans h₂)
  have hs := Real.sqrt_le_sqrt he
  have hb := P.integrable_maximum_of_bounded hP.1
  have hcost := mul_nonneg hK (sq_nonneg (pilotError P y))
  obtain ⟨hpay,hreach⟩ := raw_guarantee hl P hP hS y hy (hD.trans hd) (he.trans h₁) hfar
  refine Or.inl ?_
  intro i s
  have hrun : E.value ν P i y s = p*result (capOnly n) P (Measure.dirac ()) i +
      (1-p)*result π P (Sample.clocksLaw n) i := deployed ν hν hl.1 hl' hp P hb y s i
  change _ ≤ E.value ν P i y s
  rw [hrun]
  cases i with
  | none =>
    change C*P.expectedMaximum + κ*energy P - _ ≤ p*(capOnly n).payoff P (Measure.dirac ()) +
      (1-p)*π.payoff P (Sample.clocksLaw n)
    have hu : π.payoff P (Sample.clocksLaw n) ≤ 1 :=
      (π.payoff_le P _ hb).trans (hP.2.2.1.trans (by norm_num))
    change C*P.expectedMaximum + min t₀ (3*l) -
      (2*Real.sqrt (energy P) + 2*pilotError P y + err) ≤ π.payoff P (Sample.clocksLaw n) at hpay
    linarith only [hpay,hcost,hE,herr,hs,hD,h₄,mul_le_of_le_one_right hp.1 hu,
      mul_nonneg hp.1 (plan_nonneg P (capOnly n))]
  | some j =>
    change C + 0 - _ ≤ p*(capOnly n).reachProbability P (Measure.dirac ()) j +
      (1-p)*π.reachProbability P (Sample.clocksLaw n) j
    have hr : C-p/5 ≤ π.reachProbability P (Sample.clocksLaw n) j :=
      (sub_le_sub_left herr _).trans (hreach j)
    linarith only [mul_le_mul_of_nonneg_left (cap_lower P hP j) hp.1,
      mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hp.2),sq_nonneg p,hcost]

end FreeOrder.Upper.Small.Far
end
