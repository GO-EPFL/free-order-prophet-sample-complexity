import FreeOrder.Upper.RaisedTilt
import FreeOrder.Upper.ProjectionTransfer

/-! Uniform control of both terms of the change of density. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Pooling
variable {η t M c a b ε D : ℝ} {f g X : ℝ → ℝ}

lemma mean_transfer (hη : η < 1) (hf : IntegrableOn f (Icc η 1)) (hg : IntegrableOn g (Icc η 1))
    (h : ∀ u ∈ Icc η 1, |f u-c*g u| ≤ M) :
    |(∫ u in Icc η 1, f u)/(1-η) - c*((∫ u in Icc η 1, g u)/(1-η))| ≤ M := by
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos (sub_pos.mpr hη),div_le_iff₀ (sub_pos.mpr hη),
    ← integral_const_mul,← integral_sub hf (hg.const_mul _),← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C:=M)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_).trans_eq ?_
  · simpa only [Real.norm_eq_abs] using h
  rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hη.le)]

variable {n : ℕ} (P : Instance n) (i : Fin n)

lemma raisedHazard_continuous (hX : Measurable X) (hη : η ≤ 1) :
    ContinuousOn (raisedHazard P i X) (Icc η 1) := by
  have hm : Antitone (fun t => tail P t i) := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  have hi : IntegrableOn (fun u => tail P (X u) i) (uIcc η 1) := by
    rw [uIcc_of_le hη]
    apply Integrable.of_bound (hm.measurable.comp hX).aestronglyMeasurable 1
    filter_upwards with u
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ tail P (X u) i from measureReal_nonneg)]
    exact measureReal_le_one
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le hη] at hc
  apply hc.congr
  intro t ht
  dsimp only [raisedHazard]
  rw [intervalIntegral.integral_of_le ht.2,integral_Icc_eq_integral_Ioc]

lemma raisedExcess_integrable (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hX : Measurable X)
    (hx : ∀ u ∈ Icc η 1, 0 ≤ X u) :
    IntegrableOn (raisedExcess P i X) (Icc η 1) := by
  have hm : Antitone (excess P i) := by
    intro x y h
    exact integral_mono (excess_int P i hP y) (excess_int P i hP x)
      fun z => max_le_max (sub_le_sub_left h z) le_rfl
  apply survival_integrable
  unfold prefixLaw
  apply Integrable.of_bound (hm.measurable.comp hX).aestronglyMeasurable (excess P i 0)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (excess_nonneg P i _)]
  exact hm (hx u hu)

lemma transfer_raisedExcess (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hp : 0 < moment P i)
    (ha : 0 ≤ a) (hb : 0 < b) (hη : 0 < η) (ht : η ≤ t)
    (hsmall : 2*a ≤ b*η/4) (he : ε ≤ b*η/4) (hx : |X t-referencePath b t| ≤ ε) :
    |raisedExcess (censored P a) i X t - moment P i * observed (actualProfile P i hP hp,b) t| ≤
        2*(moment P i * (ε/(b*η/4))) := by
  dsimp only [raisedExcess,observed,weightedProfile,actualProfile]
  rw [mul_left_comm (moment P i),← mul_sub,abs_mul]
  exact mul_le_mul (survival_abs t) (transfer_excess P i hP hp ha hb hη ht hsmall he hx)
    (abs_nonneg _) (by norm_num)

theorem transfer_tilt (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hp : 0 < moment P i)
    (ha : 0 ≤ a) (hb : 0 < b) (hη : η ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc η 1)
    (hsmall : 2*a ≤ b*η/4) (he : ε ≤ b*η/4)
    (hX : Measurable X) (hx : ∀ u ∈ Icc η 1, |X u-referencePath b u| ≤ ε) (D : ℝ) :
    |raisedTilt (censored P a) i X η D t -
      moment P i * idealTilt (actualProfile P i hP hp,b) η D t| ≤
      4/5*((2*ε/b)*(moment P i/(b*η/4))) +
      |D| *(projectionNorm η * (2*(moment P i*(ε/(b*η/4))))) := by
  let z : ProfileScale := (actualProfile P i hP hp,b)
  let Y := censored P a
  let M := (2*ε/b)*(moment P i/(b*η/4))
  have hA (u : ℝ) (hu : u ∈ Icc η 1) :
      |raisedHazard Y i X u - moment P i*integratedTail z u| ≤ M :=
    transfer_hazard P i hP hp ha hb hη.1 hu hsmall he hX hx
  have hμ : |raisedMean Y i X η - moment P i*meanHazard z.1.val z.2 η| ≤ M :=
    mean_transfer hη.2 (raisedHazard_continuous Y i hX hη.2.le).integrableOn_Icc
      (integrated_time z hb (Ioo_subset_Ioc_self hη)).integrableOn_Icc hA
  have hI := raisedExcess_integrable Y i (censored_bounded P a hP) hX
    (fun u hu => (mul_nonneg (by norm_num) ha).trans
      (hsmall.trans (reference_floor hb hη.1 hu.1 he (hx u hu))))
  have hJ : IntegrableOn (observed z) (Icc η 1) := (observed_time z hb hη.1).integrableOn_Icc
  have he₀ := (abs_nonneg _).trans (hx t ht)
  have hh := adjustment_transfer (Ioo_subset_Ico_self hη) hI hJ
    (c:=moment P i) (M:=2*(moment P i * (ε/(b*η/4)))) (by have := hη.1; positivity)
    (fun u hu => transfer_raisedExcess P i hP hp ha hb hη.1 hu.1 hsmall he (hx u hu)) ht
  dsimp only [raisedTilt,idealTilt]
  rw [mul_add,mul_left_comm (moment P i) (2/5),mul_left_comm (moment P i) D,
    add_sub_add_comm,← mul_sub,← mul_sub, mul_sub (moment P i),sub_sub_sub_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2/5)]
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (hA t ht) hμ)) (by norm_num : (0:ℝ) ≤ 2/5)).trans_eq (by unfold M; ring)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

end FreeOrder.Upper.Pooling
end
