import FreeOrder.Upper.RewardIntegral
import FreeOrder.Upper.RewardCost
import FreeOrder.Upper.BottomNearClosure

/-! The realized learner earns the uniform quadratic premium.
All branches in the small-mean case are now discharged. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main FreeOrder.Upper.Small.Far
namespace FreeOrder.Upper.Clock.Design
open TimeLaw
variable {l a b θ : ℝ} (D : Design l)
variable {n k : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ}
  {ν : Fin n → Measure S} [∀ j, IsProbabilityMeasure (ν j)]
  {B : TimeLaw T ν} {P : Instance n} {y : Reservoir n k}
  (H : InspectionBounds B P y a b l θ D.δ D.η D.K (D.amplitude P))
  (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hT : ∀ j, Measurable (T j))

include H hP hT in
lemma zero_income (i : Fin n) (hz : moment P i = 0)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, exactValue P a b t ∈ Ico (0:ℝ) 1) :
    let Z := B.run P hP hT a H.meas
    let Y := censored P a
    let v := exactValue P a b
    let w := inspectionPath y a b θ;
    -2*(∫ t in Icc (0:ℝ) 1, costAt Y i w v t) ≤
      ∫ t in (0:ℝ)..1, rowIncome Z.c Z.d Z.pay (benefit Y v) v i t := by
  intro Z Y v w
  have hY := censored_bounded P a hP
  have hi := tail_supported Y hY
  have hv' := curve_meas hi Y.tailCount_nonnegative H.positive
  have hR : IntegrableOn (rowIncome Z.c Z.d Z.pay (benefit Y v) v i) (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (row_integrable _ _ _ _ _ Z.hd Z.hp (benefit_int Y v hv' (fun _ ht => (hv _ ht).1))
        (curve_ac hi Y.tailCount_nonnegative H.positive).continuousOn i)
  have hL := costAt_int Y i hY H.meas hv' hv
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,← integral_const_mul]
  apply setIntegral_mono_on (hL.const_mul _) hR measurableSet_Icc
  intro t ht
  have hρ : B.ρ i t = 1 := by
    have hd := H.density_control hP i ht
    rw [hz,mul_zero] at hd
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hd)
  have hh := tail_income P i B hP hT H.meas H.ha H.cap ht (H.relevant ht) v (hv t ht).1 hρ
  dsimp only at hh
  rw [hz,mul_zero,neg_zero,zero_sub,← neg_mul] at hh
  exact hh

include D in
lemma exact_range (hP : Bottom.domain P k) (ha : 0 ≤ a) (hb : b ∈ Icc l (1/4)) :
    ∀ t ∈ Icc (0:ℝ) 1, exactValue P a b t ∈ Ico (0:ℝ) 1 := by
  let Y := censored P a
  have hY := censored_bounded P a hP.1
  have hM : poissonValue Y.tailCount ≤ 1/100 := by
    rw [poissonValue_eq Y hY]
    have h := sub_nonneg.mp (censor_maximum_difference P hP.1 ha).1
    exact (prophet_difference_nonneg Y hY).trans (h.trans (hP.2.2.1.trans (by norm_num)))
  have hi := tail_supported Y hY
  have hn := Y.tailCount_nonnegative
  have hb' := D.hl.trans_le hb.1
  have hm := threshold_small hi hn Y.tailCount_antitone hM hb'
  exact fun _ ht => curve_range hi hn hb' (by linarith only [hm,hb.2]) ht

theorem actual_rows : D.RewardTarget := by
  obtain ⟨τ,hτ,hτε,hw⟩ := D.reward_window D.precision_pos
  refine ⟨τ,hτ,?_⟩
  intro n m S inst T ν ip B P y a b θ hP hT H hM hμ hpilot hθ ha hroot hobj hd hr L Y ht
  obtain ⟨hcdf,hpaths⟩ := hw B P y hP hT H hM hμ hpilot hθ hobj hd
  have hμ' (i : Fin n) := (hμ i).trans hτ.2
  have hcut := D.cutoff_size (H.hb.1.trans (H.hb.2.trans (by norm_num))) hroot (hobj.trans hτ.2)
  have hv := D.exact_range hP ha.le H.hb
  let v := exactValue P a b
  let w := inspectionPath y a b θ
  let R := fun i => ∫ t in (0:ℝ)..1, rowIncome L.c L.d L.pay (benefit Y v) v i t
  let E := fun i => ∫ t in Icc (0:ℝ) 1, costAt Y i w v t
  have hc' := hcdf.trans (mul_le_mul_of_nonneg_right
    (show D.κ/8 ≤ D.κ/4 by linarith only [D.hκ.1]) (sq_nonneg D.x))
  have hsum := pay_rows P hP.1 ha.le hcut.1 D.x_pos H.hb hc' (D.amplitude P) R E 2
    (D.margin P hμ')
    (fun i hp => D.integrated_income H hP.1 hT i hp ⟨D.precision_pos.le,le_rfl⟩
      ((hμ i).trans hτε) (hμ' i) hcut.2.1 (hr i) hv hpaths)
    (fun i hz => D.zero_income H hP.1 hT i hz hv) ht
  have hbonus : 0 ≤ (1-v 0)*(1-∏ i, (1-L.c i)) := by
    have hc (i : Fin n) := (L.cap i).2.trans (L.reserve i).2
    exact mul_nonneg (sub_nonneg.mpr (hv 0 (left_mem_Icc.mpr zero_le_one)).2.le)
      (sub_nonneg.mpr (Finset.prod_le_one (fun i _ => sub_nonneg.mpr (hc i))
        (fun i _ => sub_le_self _ (L.cap i).1)))
  have he := B.deployed_rows P hP.1 hT H.meas ha.le H.cap (fun _ hu => H.relevant hu) H.positive
  have hstart : v 0 = threshold Y.tailCount b 1 := by unfold v exactValue curve; rw [sub_zero]
  rw [he,← hstart]
  rw [show D.κ-2*(D.κ/4) = D.κ/2 by ring] at hsum
  change v 0 + D.κ/2 * squareMass P + _ + _ - 2*(∑ i, E i) ≤
    v 0 + (1-v 0)*(1-∏ i, (1-L.c i)) + L.terminal + (∑ i, R i)
  linarith only [hsum,hbonus]

theorem small_learner (hl : Small.Far.RateFloor l) : Bottom.FirstRate Cert.IID.Scalar.fraction := by
  obtain ⟨G⟩ := exists_design hl.1
  exact Small.Near.first_of_estimate hl (G.estimate_of_target G.actual_rows)

theorem small_rate : Bottom.FirstRate Cert.IID.Scalar.fraction := by
  obtain ⟨l,hl⟩ := Small.Far.rate_exists
  exact small_learner hl

end FreeOrder.Upper.Clock.Design
end
