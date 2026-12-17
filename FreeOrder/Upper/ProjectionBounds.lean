import FreeOrder.Upper.ReferenceGram

/-! The norm estimates for the prefix projection use the same constant
in the uniform norm and the weighted integral norm. -/
noncomputable section
open Set MeasureTheory
namespace FreeOrder.Upper.Pooling
variable {η t M : ℝ} {f g : ℝ → ℝ}

def projectionNorm (η : ℝ) :=
  1 + 16 / gramDet (prefixLaw η) (prefixWeight η) referenceSurvival

lemma weight_unit (hη : 0 ≤ η) (ht : t ∈ Icc η 1) : |prefixWeight η t| ≤ 1 := by
  rw [prefixWeight,abs_of_nonneg (sub_nonneg.mpr ht.1)]
  exact (sub_le_self _ hη).trans ht.2

lemma survival_abs (t : ℝ) : |referenceSurvival t| ≤ 2 := by
  rw [abs_of_pos (reference_survival_positive t)]
  exact (reference_range t).2

lemma prefix_abs_bound (hη : 0 ≤ η) (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc η 1, |f t| ≤ M) : |∫ t, f t ∂prefixLaw η| ≤ M := by
  rw [← Real.norm_eq_abs,prefixLaw]
  refine (norm_setIntegral_le_of_norm_le_const (C:=M)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_).trans ?_
  · simpa only [Real.norm_eq_abs] using h
  rw [Real.volume_real_Icc]
  exact mul_le_of_le_one_right hM (max_le (sub_le_self _ hη) zero_le_one)

lemma weight_integrable (hf : IntegrableOn f (Icc η 1)) :
    Integrable (fun t => f t*prefixWeight η t) (prefixLaw η) :=
  hf.mul_continuousOn (continuous_id.sub continuous_const).continuousOn isCompact_Icc

lemma survival_integrable (hf : Integrable f (prefixLaw η)) :
    Integrable (fun t => referenceSurvival t*f t) (prefixLaw η) :=
  IntegrableOn.continuousOn_mul reference_survival_continuous.continuousOn hf isCompact_Icc

lemma survival_moment_bound (hf : Integrable f (prefixLaw η)) :
    |∫ t, referenceSurvival t*f t ∂prefixLaw η| ≤ 2*(∫ t, |f t| ∂prefixLaw η) := by
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (survival_integrable hf).abs (hf.abs.const_mul _) ?_)
  intro t
  change |referenceSurvival t*f t| ≤ 2*|f t|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (survival_abs t) (abs_nonneg _)

lemma projection_coefficients (hη : η ∈ Ico (0:ℝ) 1) (hf : IntegrableOn f (Icc η 1)) :
    let μ := prefixLaw η
    let w := prefixWeight η
    let q := referenceSurvival
    let m := ∫ t, |f t*w t| ∂μ
    |intercept μ w q f| + 2*|FreeOrder.Upper.slope μ w q f| ≤ (projectionNorm η - 1)*m := by
  intro μ w q m
  have hw : |∫ t, w t ∂μ| ≤ 1 := prefix_abs_bound hη.1 zero_le_one (fun _ ht => weight_unit hη.1 ht)
  have hw₁ (t : ℝ) (ht : t ∈ Icc η 1) : |q t*w t| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (weight_unit hη.1 ht)).trans (survival_abs t)
  have hqw : |∫ t, q t*w t ∂μ| ≤ 2 := prefix_abs_bound hη.1 (by norm_num) hw₁
  have hqq : |∫ t, q t*(q t*w t) ∂μ| ≤ 4 := by
    apply prefix_abs_bound hη.1 (by norm_num)
    intro t ht
    rw [abs_mul]
    exact (mul_le_mul (survival_abs t) (hw₁ t ht) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hf₁ : |∫ t, f t*w t ∂μ| ≤ m := abs_integral_le_integral_abs
  have hf₂ : |∫ t, q t*(f t*w t) ∂μ| ≤ 2*m := survival_moment_bound (weight_integrable hf)
  have h₁ := mul_le_mul hf₁ hqq (abs_nonneg _) ((abs_nonneg _).trans hf₁)
  have h₂ := mul_le_mul hf₂ hqw (abs_nonneg _) ((abs_nonneg _).trans hf₂)
  have h₃ := mul_le_mul hw hf₂ (abs_nonneg _) zero_le_one
  have h₄ := mul_le_mul hqw hf₁ (abs_nonneg _) (by norm_num)
  have hd : 0 < gramDet μ w q := prefix_gram hη
  change _ ≤ (1+16/gramDet μ w q-1)*m
  rw [intercept,FreeOrder.Upper.slope,abs_div,abs_div,abs_of_pos hd,
    ← mul_div_assoc,← add_div,add_sub_cancel_left,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hd]
  simp only [← abs_mul] at h₁ h₂ h₃ h₄
  refine (add_le_add (abs_sub _ _) (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  linarith only [h₁,h₂,h₃,h₄]

lemma projection_point (hη : η ∈ Ico (0:ℝ) 1) (hf : IntegrableOn f (Icc η 1)) (t : ℝ) :
    let μ := prefixLaw η
    let w := prefixWeight η
    let q := referenceSurvival
    |residual μ w q f t| ≤ |f t| + (projectionNorm η - 1)*(∫ u, |f u*w u| ∂μ) := by
  intro μ w q
  have hh := projection_coefficients hη hf
  unfold residual
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul,add_assoc]
  apply add_le_add_right
  refine (add_le_add_right ?_ _).trans hh
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (survival_abs t) (abs_nonneg _)


lemma projectionNorm_one (hη : η ∈ Ico (0:ℝ) 1) : 1 ≤ projectionNorm η :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) (prefix_gram hη).le)

theorem adjustment_sup (hη : η ∈ Ico (0:ℝ) 1) (hf : IntegrableOn f (Icc η 1)) (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc η 1, |f t| ≤ M) (ht : t ∈ Icc η 1) :
    |adjustment (prefixLaw η) (prefixWeight η) referenceSurvival f t| ≤ projectionNorm η * M := by
  have hh : (∫ u, |f u*prefixWeight η u| ∂prefixLaw η) ≤ M := by
    refine (le_abs_self _).trans (prefix_abs_bound hη.1 hM ?_)
    intro u hu
    rw [abs_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (weight_unit hη.1 hu)).trans (h u hu)
  rw [adjustment,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (weight_unit hη.1 ht)).trans
    ((projection_point hη hf t).trans ?_)
  exact (add_le_add (h t ht) (mul_le_mul_of_nonneg_left hh
    (sub_nonneg.mpr (projectionNorm_one hη)))).trans_eq (by ring)

lemma prefix_adjustment_integrable (hf : IntegrableOn f (Icc η 1)) :
    Integrable (adjustment (prefixLaw η) (prefixWeight η) referenceSurvival f) (prefixLaw η) := by
  have hw : Integrable (prefixWeight η) (prefixLaw η) :=
    (show Continuous (prefixWeight η) from continuous_id.sub continuous_const).integrableOn_Icc
  exact adjustment_integrable _ _ _ _ hw (survival_integrable hw) (weight_integrable hf)

theorem adjustment_L1 (hη : η ∈ Ico (0:ℝ) 1) (hf : IntegrableOn f (Icc η 1)) :
    (∫ t, |adjustment (prefixLaw η) (prefixWeight η) referenceSurvival f t| ∂prefixLaw η) ≤
      projectionNorm η * (∫ t, |f t*prefixWeight η t| ∂prefixLaw η) := by
  let w := prefixWeight η
  let μ := prefixLaw η
  let m := ∫ t, |f t*w t| ∂μ
  let B := (projectionNorm η-1)*m
  have hm : 0 ≤ m := integral_nonneg (fun _ => abs_nonneg _)
  have hB : 0 ≤ B := mul_nonneg (sub_nonneg.mpr (projectionNorm_one hη)) hm
  have hi := (weight_integrable hf).abs
  have hj : Integrable (fun _ => B) μ := by unfold μ prefixLaw; exact integrable_const _
  refine (integral_mono_ae (prefix_adjustment_integrable hf).abs (hi.add hj) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change |w t * residual μ w referenceSurvival f t| ≤ |f t*w t|+B
    rw [abs_mul,abs_mul,mul_comm |f t|]
    refine (mul_le_mul_of_nonneg_left (projection_point hη hf t) (abs_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left hB (weight_unit hη.1 ht))
  simp only [Pi.add_apply,integral_add hi hj]
  have hb : (∫ _t, B ∂μ) ≤ B := by
    refine (le_abs_self _).trans (prefix_abs_bound hη.1 hB ?_)
    intro t _
    exact (abs_of_nonneg hB).le
  change m + _ ≤ projectionNorm η*m
  exact (add_le_add le_rfl hb).trans_eq (by unfold B; ring)

end FreeOrder.Upper.Pooling
end
