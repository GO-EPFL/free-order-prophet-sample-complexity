import FreeOrder.Upper.RelativeSurvival

/-! A simultaneous perturbation bound, including the last inspection.
No assumption on the threshold at a discontinuity of a marginal is needed. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Pooling
variable {n k : ℕ} {a b t θ : ℝ} (P : Instance n) (y : Reservoir n k)

def empiricalPath (a b θ t : ℝ) := θ * threshold (empiricalTail y a) b t

lemma empiricalPath_measurable (a θ : ℝ) (hb : 0 < b) : Measurable (empiricalPath y a b θ) :=
  measurable_const.mul ((threshold_flow (empirical_integrable y a)
    (empirical_nonneg y a) hb).1.measurable)

lemma empiricalPath_lower (a : ℝ) (hb : 0 < b) (hθ : 0 ≤ θ) (ht : 0 ≤ t) :
    θ*b*t ≤ empiricalPath y a b θ t := by
  have hv := threshold_flow (empirical_integrable y a) (empirical_nonneg y a) hb
  have hl := flow_speed (empirical_integrable y a) (empirical_nonneg y a) hb ht
  rw [hv.2.2.1,sub_zero,sub_zero] at hl
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl hθ

lemma empiricalPath_relative (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (hb : 0 < b)
    (hpilot : ∀ u ∈ Icc (0:ℝ) 1, |threshold (empiricalTail y a) b u -
      threshold (censored P a).tailCount b u| ≤ 3*pilotError P y*u)
    (θ : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |empiricalPath y a b θ t - threshold (censored P a).tailCount b t| ≤
      relativeDeviation P y b θ * threshold (censored P a).tailCount b t := by
  let Y := censored P a
  have hi := tail_supported Y (censored_bounded P a hP)
  have hv := threshold_flow hi Y.tailCount_nonnegative hb
  have hl := flow_speed hi Y.tailCount_nonnegative hb ht.1
  rw [hv.2.2.1,sub_zero,sub_zero] at hl
  have hd : 0 ≤ 3*pilotError P y := mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)
  apply multiplier_relative_error (sub_le_self _ ht.1) hb hd
  · rw [sub_sub_cancel]
    exact hl
  rw [sub_sub_cancel,mul_comm t]
  exact hpilot t ht

lemma intensity_bound (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    (∫ x in Ioi 0, P.tailCount x) ≤ P.totalFirstMoment := by
  have he : (∫ t in Ioi 1, P.tailCount t) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun _ ht => tail_vanishes P hP (mem_Ioi.mp ht).le
  rw [split_tail _ (tail_supported P hP) le_rfl zero_le_one,he,zero_add]
  change (∫ t in Ioc 0 1, ∑ i, tail P t i) ≤ ∑ i, moment P i
  rw [integral_finsetSum _ (fun i _ => tail_integrable P i 1)]
  exact Finset.sum_le_sum fun i _ =>
    (cappedMoment_layer P zero_le_one i).trans_eq (cappedMoment_one P hP i)

theorem empirical_survival (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (hb : 0 < b)
    (hpilot : ∀ u ∈ Icc (0:ℝ) 1, |threshold (empiricalTail y a) b u -
      threshold (censored P a).tailCount b u| ≤ 3*pilotError P y*u)
    (hdev : relativeDeviation P y b θ ≤ 1/2) (ht : 0 ≤ t) :
    let N := (censored P a).tailCount
    |flowSurvival N (empiricalPath y a b θ) t - flowSurvival N (threshold N b) t| ≤
      4*relativeDeviation P y b θ*P.totalFirstMoment/b := by
  intro N
  let Y := censored P a
  have hY := censored_bounded P a hP
  have hd : 0 ≤ relativeDeviation P y b θ := by
    have he : 0 ≤ pilotError P y := integral_nonneg fun _ => abs_nonneg _
    unfold relativeDeviation
    positivity
  have hh := relative_hazard (tail_supported Y hY) Y.tailCount_nonnegative
    Y.tailCount_antitone hb ⟨hd,hdev⟩ (empiricalPath_measurable y a θ hb)
    (fun _ hu => empiricalPath_relative P y hP hb hpilot θ hu) ht
  have hM : Y.totalFirstMoment ≤ P.totalFirstMoment :=
    Finset.sum_le_sum (fun i _ => moment_censored_le P a i hP)
  exact (FreeOrder.Lower.exp_neg_lipschitz (integral_nonneg fun _ => Y.tailCount_nonnegative _)
    (integral_nonneg fun _ => Y.tailCount_nonnegative _)).trans
      (hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((intensity_bound Y hY).trans hM) (by positivity)) hb.le))

end FreeOrder.Upper.Pooling
end
