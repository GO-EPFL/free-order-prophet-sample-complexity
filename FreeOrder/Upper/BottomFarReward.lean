import FreeOrder.Upper.BottomFarTime

/-! Differentiate the empirical continuation value against the true
product survival. Each label's positive excess is multiplied by the
larger survival probability obtained on omitting the label. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Far
variable {n : ℕ} (P : Instance n) (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
variable {N : ℝ → ℝ} {b : ℝ} (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hb : 0 < b) (hu : threshold N b 1 < 1)

include hP in
lemma unit_excess (i : Fin n) (x : ℝ) :
    paid P i x - tail P x i * x = excess P i x := by
  rw [paid_identity P i (P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hP) i)]
  apply integral_congr_ae
  filter_upwards with y
  split
  · exact (max_eq_left (sub_nonneg.mpr (le_of_lt (by assumption)))).symm
  exact (max_eq_right (sub_nonpos.mpr (not_lt.mp (by assumption)))).symm

include hP hN hn hb hu in
lemma point_income {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let hw := curve_meas hN hn hb
    let v := curve N b
    let d := hazard hw P
    let pay := (uniform n hw).earn P;
    -(tailDistance N P.tailCount) ≤
      (income (fun _ => 0) d pay t + b*stay hw P t) +
      ((-(∑ i, omitOne (fun _ => 0) d i t*d i t))*v t +
        stay hw P t * (-comparisonRate N b (v t))) := by
  intro hw v d pay
  let x := v t
  let α := stay hw P t
  let O := fun i => omitOne (fun _ => 0) d i t
  have hα : α ∈ Icc (0:ℝ) 1 := stay_unit hw P hP ht
  have hx : x ∈ Ico (0:ℝ) 1 := curve_range hN hn hb hu ht
  have hrow (i : Fin n) : α * excess P i x ≤ O i * (pay i t - d i t * x) := by
    have hs : α ≤ O i := (omitted_error (fun _ => 0) d t
      (fun j => by rw [zero_add]; exact hazard_unit hw P hP ht j) i).1
    have hp : pay i t = paid P i x := pay_eq hw P i hx.2
    have hd : d i t = tail P x i := mass_eq hw P i hx.2
    rw [hp,hd,unit_excess P hP]
    exact mul_le_mul_of_nonneg_right hs (excess_nonneg P i x)
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hrow i
  simp only [mul_sub,← mul_assoc,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum] at hs
  rw [sum_excess P hP hx.1] at hs
  have hi := tail_supported P hP
  have hsub := Ioi_subset_Ioi hx.1
  have herr : (∫ u in Ioi x, N u) - (∫ u in Ioi x, P.tailCount u) ≤ tailDistance N P.tailCount := by
    rw [← integral_sub (hN.mono_set hsub) (hi.mono_set hsub)]
    exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans
      (setIntegral_mono_set (hN.sub hi).abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall fun _ h => hsub h)))
  have hd : 0 ≤ tailDistance N P.tailCount := integral_nonneg fun _ => abs_nonneg _
  have hlo := (mul_le_mul_of_nonneg_left herr hα.1).trans (mul_le_of_le_one_left hd hα.2)
  change _ ≤ ((∑ i, O i * pay i t) + b*α) + ((-(∑ i, O i*d i t))*x +
      α * (-comparisonRate N b x))
  rw [comparisonRate,max_eq_right hx.1]
  linarith only [hs,hlo]

include hP hN hn hb hu in
theorem lower_bonus :
    let hw := curve_meas hN hn hb
    threshold N b 1 - tailDistance N P.tailCount ≤
      (uniform n hw).schedule.plan.payoff P (Sample.clocksLaw n) + b*length hw P := by
  intro hw
  let d := hazard hw P
  let pay := (uniform n hw).earn P
  let c := fun _ : Fin n => (0:ℝ)
  let v := curve N b
  let q := stay hw P
  let B := blocks hw P hP
  have hq : AbsolutelyContinuousOnInterval q 0 1 := ac_survival c d B.hd Finset.univ
  have hv : AbsolutelyContinuousOnInterval v 0 1 := curve_ac hN hn hb
  have hq₀ : q 0 = 1 := by simp [q,stay,alive,survival,cumulative]
  have hv₁ : v 1 = 0 := by simpa only [v,curve,sub_self] using (threshold_flow hN hn hb).2.2.1
  have hv₀ : v 0 = threshold N b 1 := by simp [v,curve]
  have hI := income_integrable c d pay B.hd B.hp
  have hB := (hq.continuousOn.intervalIntegrable (μ:=volume)).const_mul b
  have hD := (hq.intervalIntegrable_deriv.mul_continuousOn hv.continuousOn).add
      (hv.intervalIntegrable_deriv.continuousOn_mul hq.continuousOn)
  let F := fun t => (income c d pay t + b*q t) + (deriv q t * v t + q t * deriv v t)
  have hF : IntervalIntegrable F volume 0 1 := (hI.add hB).add hD
  have hlow : -tailDistance N P.tailCount ≤ ∫ t in (0:ℝ)..1, F t := by
    have hl : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), -tailDistance N P.tailCount ≤ F t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (alive_derivative c d B.hd)]
        with t ht hd'
      have he : deriv q t = -(∑ i, omitOne c d i t*d i t) := hd' (by rwa [uIoc_of_le zero_le_one])
      have he' : deriv v t = -(comparisonRate N b (v t)) := (curve_deriv hN hn hb t).deriv
      unfold F
      rw [he,he']
      exact point_income P hP hN hn hb hu (Ioc_subset_Icc_self ht)
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hh := integral_mono_ae (integrable_const _) hF.1 hl
    simpa only [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,one_smul] using hh
  have hid : (∫ t in (0:ℝ)..1, F t) =
      (∫ t in (0:ℝ)..1, income c d pay t) + b*length hw P - threshold N b 1 := by
    unfold F
    rw [intervalIntegral.integral_add (hI.add hB) hD,intervalIntegral.integral_add hI hB,
      intervalIntegral.integral_const_mul,hq.integral_deriv_mul_eq_sub hv,hv₁,hq₀,hv₀]
    change _ = _ + b*(∫ t in (0:ℝ)..1, q t) - _
    ring
  have he : (uniform n hw).schedule.plan.payoff P (Sample.clocksLaw n) =
      ∫ t in (0:ℝ)..1, income c d pay t := by
    have hh := B.payoff (P.integrable_maximum_of_bounded hP)
    have he : B.terminal = 0 := by simp [Clock.Local.Blocks.terminal,B,blocks]
    have hc : B.c = c := rfl
    rw [he,hc] at hh
    simp only [c,sub_zero,Finset.prod_const_one,sub_self,zero_add] at hh
    exact hh
  rw [he]
  linarith only [hlow,hid]

end FreeOrder.Upper.Small.Far
end
