import FreeOrder.Upper.BottomFarClock
import FreeOrder.Upper.RealRow
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Error and income bounds along the empirical optimal trajectory. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Far

variable {n m : ℕ} (P : Instance n) (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)

lemma layer (i : Fin n) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Ioc 0 x, tail P t i) = cappedMoment P x i := by
  have hi := capped_integrable P x hx i
  have he := hi.integral_eq_integral_meas_lt ((P.nonnegative i).mono fun _ hy => le_min hy hx)
  let f := fun t => (P.law i).real {z | t < min z x}
  have hf : IntegrableOn f (Ioi 0) := by
    have hf' : IntegrableOn f (Ioc 0 x) := by
      have hm : Antitone f := fun _ _ h => measureReal_mono (fun _ hz => h.trans_lt hz)
      apply Integrable.of_bound hm.measurable.aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f t from measureReal_nonneg)]
        exact measureReal_le_one
    have hi' : IntegrableOn ((Iic x).indicator f) (Ioi 0) := by
      rw [integrableOn_indicator_iff measurableSet_Iic,inter_comm]
      exact hf'
    apply hi'.congr
    filter_upwards with t
    by_cases ht : t ≤ x
    · exact indicator_of_mem (show t ∈ Iic x from ht) _
    rw [indicator_of_notMem (show t ∉ Iic x from ht)]
    simp [f,show ¬ t < x by linarith]
  change cappedMoment P x i = ∫ t in Ioi 0, f t at he
  have h0 : (∫ t in Ioi x, f t) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp [f,not_lt.mpr (mem_Ioi.mp ht).le]
  rw [split_tail f hf le_rfl hx,h0,zero_add] at he
  rw [he,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp [f,ht.2,tail,Ioi]

include hP in
lemma mass_identity : (∫ t in Ioi 0, P.tailCount t) = P.totalFirstMoment := by
  have he : (∫ t in Ioi 1, P.tailCount t) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun _ ht => tail_vanishes P hP (mem_Ioi.mp ht).le
  rw [split_tail _ (tail_supported P hP) le_rfl zero_le_one,he,zero_add]
  change (∫ t in Ioc 0 1, ∑ i, tail P t i) = ∑ i, moment P i
  rw [integral_finsetSum _ (fun i _ => tail_integrable P i 1)]
  exact Finset.sum_congr rfl fun i _ => (layer P i zero_le_one).trans (cappedMoment_one P hP i)

include hP in
lemma sum_excess {x : ℝ} (hx : 0 ≤ x) :
    (∑ i, excess P i x) = ∫ t in Ioi x, P.tailCount t := by
  have h := mass_identity P hP
  rw [split_tail _ (tail_supported P hP) le_rfl hx] at h
  change (∫ t in Ioi x, P.tailCount t) + (∫ t in Ioc 0 x, ∑ i, tail P t i) =
    ∑ i, moment P i at h
  rw [integral_finsetSum _ (fun i _ => tail_integrable P i x)] at h
  rw [eq_sub_iff_add_eq.mpr h,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [layer P i hx,← mean_cap_add P i hP hx]; ring

variable {N : ℝ → ℝ} {b l : ℝ}

def curve (N : ℝ → ℝ) (b t : ℝ) := threshold N b (1-t)

lemma curve_deriv (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t) (hb : 0 < b) (t : ℝ) :
    HasDerivAt (curve N b) (-(comparisonRate N b (curve N b t))) t := by
  have h := ((threshold_flow hN hn hb).2.2.2.2 (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)
  simp only [mul_neg,mul_one,Function.comp_def] at h
  exact h

lemma curve_ac (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t) (hb : 0 < b) :
    AbsolutelyContinuousOnInterval (curve N b) 0 1 := by
  have hd := curve_deriv hN hn hb
  have he : deriv (curve N b) = fun t => -(comparisonRate N b (curve N b t)) :=
    funext fun t => (hd t).deriv
  have hc : Continuous (curve N b) := (threshold_flow hN hn hb).1.comp (continuous_const.sub continuous_id)
  have hh : ContDiff ℝ 1 (curve N b) := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt,by rw [he]; exact ((rate_continuous hN b).comp hc).neg⟩
  exact hh.contDiffOn.absolutelyContinuousOnInterval

lemma curve_meas (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t) (hb : 0 < b) :
    Measurable (curve N b) :=
  ((threshold_flow hN hn hb).1.comp (continuous_const.sub continuous_id)).measurable

lemma curve_range (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t) (hb : 0 < b)
    (hu : threshold N b 1 < 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    curve N b t ∈ Ico (0:ℝ) 1 := by
  obtain ⟨_,hs,h0,_⟩ := threshold_flow hN hn hb
  exact ⟨h0.symm.trans_le (hs.monotone (sub_nonneg.mpr ht.2)),
    (hs.monotone (sub_le_self _ ht.1)).trans_lt hu⟩

lemma along_bound (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t) (hl : 0 < l)
    (hb : l ≤ b) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hf0 : ∀ t, 0 ≤ f t) :
    (∫ u in Icc (0:ℝ) 1, f (threshold N b u)) ≤ (∫ t in Ioi 0, f t)/l := by
  obtain ⟨hc,hs,h0,_,hd⟩ := threshold_flow hN hn (hl.trans_le hb)
  have hint := hf.integrable_indicator measurableSet_Ioi
  have hh := along_path hl hc.continuousOn h0 (fun u _ => hd u)
    (fun u _ => hb.trans (rate_lower hn b _)) hint (fun t => indicator_nonneg (fun _ _ => hf0 _) t)
  rw [integral_indicator measurableSet_Ioi,integral_Icc_eq_integral_Ioc] at hh
  rw [integral_Icc_eq_integral_Ioc]
  exact le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun u hu =>
    (indicator_of_mem (show threshold N b u ∈ Ioi (0:ℝ) from h0.symm.trans_lt (hs hu.1)) f).symm)) hh

end FreeOrder.Upper.Small.Far
end
