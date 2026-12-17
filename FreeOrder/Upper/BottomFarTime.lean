import FreeOrder.Upper.BottomFarTail

/-! Uniform approximation of the realized survival probability and
duration by the pilot's Poisson model, before the cap-only coin. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Far

variable {n : ℕ} (P : Instance n) (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
variable {N : ℝ → ℝ} {b l t : ℝ} (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (hl : 0 < l) (hb : l ≤ b) (hu : threshold N b 1 < 1)

lemma reversal (f : ℝ → ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ u in (0:ℝ)..t, f (1-u)) = ∫ u in Icc (1-t) 1, f u := by
  rw [intervalIntegral.integral_comp_sub_left,sub_zero,intervalIntegral.integral_of_le
    (sub_le_self _ ht.1),integral_Icc_eq_integral_Ioc]

include hN hn hl hb hu in
lemma mass_along (i : Fin n) (ht : t ∈ Icc (0:ℝ) 1) :
    cumulative (hazard (curve_meas hN hn (hl.trans_le hb)) P) i t =
      ∫ u in Icc (1-t) 1, tail P (threshold N b u) i := by
  rw [← reversal (fun u => tail P (threshold N b u) i) ht]
  apply intervalIntegral.integral_congr
  intro u hu'
  rw [uIcc_of_le ht.1] at hu'
  exact mass_eq _ P i (curve_range hN hn (hl.trans_le hb) hu ⟨hu'.1,hu'.2.trans ht.2⟩).2

include hP hN hn hl hb hu in
lemma mass_le (i : Fin n) (ht : t ∈ Icc (0:ℝ) 1) :
    cumulative (hazard (curve_meas hN hn (hl.trans_le hb)) P) i t ≤ (1/l)*means P i := by
  let hw := curve_meas hN hn (hl.trans_le hb)
  have hd := (blocks hw P hP).hd i
  have hle : cumulative (hazard hw P) i t ≤ cumulative (hazard hw P) i 1 :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall (fun _ => measureReal_nonneg)) hd
  refine hle.trans ?_
  rw [mass_along P hN hn hl hb hu i (right_mem_Icc.mpr zero_le_one),sub_self,one_div,inv_mul_eq_div]
  have hi : IntegrableOn (fun x => tail P x i) (Ioi 0) := by
    have hmi : Antitone (fun x => tail P x i) := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
    apply (tail_supported P hP).mono' hmi.measurable.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tail P x i from measureReal_nonneg)]
    exact Finset.single_le_sum (fun j _ => show 0 ≤ tail P x j from measureReal_nonneg) (Finset.mem_univ i)
  have he : (∫ t in Ioi 0, tail P t i) = means P i :=
    ((P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hP) i).integral_eq_integral_meas_lt
      (P.nonnegative i)).symm
  exact (along_bound hN hn hl hb hi (fun _ => measureReal_nonneg)).trans_eq (by rw [he])

lemma path_int {f v : ℝ → ℝ} (hf : Antitone f) (hv : StrictMono v) (x y : ℝ) :
    IntegrableOn (fun u => f (v u)) (Icc x y) :=
  ((hf.comp_monotone hv.monotone).antitoneOn _).integrableOn_isCompact isCompact_Icc

include hP hN hn hm hl hb hu in
lemma survival_close (ht : t ∈ Icc (0:ℝ) 1) :
    |stay (curve_meas hN hn (hl.trans_le hb)) P t - flowSurvival N (threshold N b) (1-t)| ≤
      (1/l)^2*energy P + tailDistance N P.tailCount/l := by
  let hw := curve_meas hN hn (hl.trans_le hb)
  let d := hazard hw P
  let v := threshold N b
  have hv : StrictMono v := (threshold_flow hN hn (hl.trans_le hb)).2.1
  have h₀ (i : Fin n) : 0 + cumulative d i t ∈ Icc (0:ℝ) 1 := by
    rw [zero_add]; exact hazard_unit hw P hP ht i
  have h₁ := survival_error (fun _ => 0) d d t (means P) (1/l) 0 h₀
    (fun i => (hazard_unit hw P hP ht i).1)
    (fun i => by rw [zero_add]; exact mass_le P hP hN hn hl hb hu i ht)
    (fun _ => by simp)
  rw [add_zero] at h₁
  have hsum : (∑ i, cumulative d i t) = ∫ u in Icc (1-t) 1, P.tailCount (v u) := by
    have hi (i : Fin n) (_ : i ∈ Finset.univ) :
        IntegrableOn (fun u => tail P (v u) i) (Icc (1-t) 1) :=
      path_int (f:=fun x => tail P x i) (fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)) hv _ _
    change _ = ∫ u in Icc (1-t) 1, ∑ i, tail P (v u) i
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun i _ => mass_along P hN hn hl hb hu i ht
  rw [hsum] at h₁
  have h₂ := along_bound hN hn hl hb (hN.sub (tail_supported P hP)).abs (fun _ => abs_nonneg _)
  have h₃ : |(∫ u in Icc (1-t) 1, P.tailCount (v u)) - ∫ u in Icc (1-t) 1, N (v u)| ≤
      tailDistance N P.tailCount / l := by
    rw [abs_sub_comm,← integral_sub (path_int hm hv _ _) (path_int P.tailCount_antitone hv _ _)]
    exact abs_integral_le_integral_abs.trans ((setIntegral_mono_set
      ((path_int hm hv 0 1).sub (path_int P.tailCount_antitone hv 0 1)).abs
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall fun _ h =>
        Icc_subset_Icc_left (sub_nonneg.mpr ht.2) h)).trans h₂)
  exact (abs_sub_le _ _ _).trans (add_le_add h₁
    ((FreeOrder.Lower.exp_neg_lipschitz (integral_nonneg fun _ => P.tailCount_nonnegative _)
      (integral_nonneg fun _ => hn _)).trans h₃))

def expectedLength (N : ℝ → ℝ) (b : ℝ) := ∫ u in Icc (0:ℝ) 1, flowSurvival N (threshold N b) u

include hP hN hn hm hl hb hu in
lemma length_error :
    |length (curve_meas hN hn (hl.trans_le hb)) P - expectedLength N b| ≤
      (1/l)^2*energy P + tailDistance N P.tailCount/l := by
  let hw := curve_meas hN hn (hl.trans_le hb)
  let v := threshold N b
  let G := comparisonRate N b
  let f := fun t => flowSurvival N v (1-t)
  obtain ⟨hc,_,hz,_,hd⟩ := threshold_flow hN hn (hl.trans_le hb)
  have hf : ContinuousOn f (Icc 0 1) := by
    have hh : Continuous (fun t => G (v 1) / G (v (1-t))) :=
      continuous_const.div ((rate_continuous hN b).comp (hc.comp (continuous_const.sub continuous_id)))
        (fun t => (lt_of_lt_of_le (hl.trans_le hb) (rate_lower hn _ _)).ne')
    exact hh.continuousOn.congr (fun t ht => survival_identity hN hn hm (hl.trans_le hb) hc hz hd
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
  have hi : IntegrableOn (stay hw P) (Ioc 0 1) := by
    have hstay : ContinuousOn (stay hw P) (Icc 0 1) := by
      have hc' := (ac_survival (fun _ => 0) _ (blocks hw P hP).hd Finset.univ).continuousOn
      rw [uIcc_of_le zero_le_one] at hc'
      exact hc'
    exact hstay.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : expectedLength N b = ∫ t in Ioc (0:ℝ) 1, f t := by
    have h := reversal (flowSurvival N v) (right_mem_Icc.mpr zero_le_one)
    rw [sub_self,intervalIntegral.integral_of_le zero_le_one] at h
    exact h.symm
  rw [he,length,intervalIntegral.integral_of_le zero_le_one,
    ← integral_sub hi ((hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self)]
  refine abs_integral_le_integral_abs.trans ?_
  have hj := (hi.sub (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).abs
  have hm' := setIntegral_mono_on hj (integrable_const ((1/l)^2*energy P + tailDistance N P.tailCount/l))
    measurableSet_Ioc (fun _ ht => survival_close P hP hN hn hm hl hb hu (Ioc_subset_Icc_self ht))
  simpa only [Pi.sub_apply,setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,one_smul] using hm'

end FreeOrder.Upper.Small.Far
end
