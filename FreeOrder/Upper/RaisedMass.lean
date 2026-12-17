import FreeOrder.Upper.RaisedTransfer

/-! Mass charged to the first adjustment pays for the second.
All estimates here apply directly to strict qualification. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Pooling
variable {η t x D b : ℝ} {X : ℝ → ℝ}
variable {n : ℕ} (P : Instance n) (i : Fin n)

lemma raised_tail_integrable (hX : Measurable X) (t : ℝ) :
    IntegrableOn (fun u => tail P (X u) i) (Icc t 1) := by
  have hm : Antitone (fun t => tail P t i) := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  apply Integrable.of_bound (hm.measurable.comp hX).aestronglyMeasurable 1
  filter_upwards with u
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ tail P (X u) i from measureReal_nonneg)]
  exact measureReal_le_one

lemma raisedMean_eq (hη : η < 1) (hX : Measurable X) :
    (1-η)*raisedMean P i X η =
      ∫ t in Icc η 1, tail P (X t) i*prefixWeight η t := by
  let μ := volume.restrict (Icc η 1)
  let F := fun s t => if s ≤ t then tail P (X t) i else 0
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hp : Integrable (fun p : ℝ × ℝ => tail P (X p.2) i) (μ.prod μ) :=
      (raised_tail_integrable P i hX η).comp_snd μ
    have he : Function.uncurry F = {p : ℝ × ℝ | p.1 ≤ p.2}.indicator
        (fun p => tail P (X p.2) i) := by
      ext p
      simp [Function.uncurry,F,Set.indicator]
    rw [he]
    exact hp.indicator (measurableSet_le measurable_fst measurable_snd)
  rw [raisedMean,mul_div_cancel₀ _ (sub_pos.mpr hη).ne']
  calc
    _ = ∫ s, ∫ t, F s t ∂μ ∂μ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      have he : F s = (Ici s).indicator (fun t => tail P (X t) i) := by
        ext t
        simp [F,Set.indicator]
      have hs' : Ici s ∩ Icc η 1 = Icc s 1 := by
        ext t
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans h.1,h.2⟩⟩
      dsimp only
      rw [he,integral_indicator measurableSet_Ici]
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Ici,hs']
      rfl
    _ = ∫ t, ∫ s, F s t ∂μ ∂μ := integral_integral_swap hi
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      have he : (fun s => F s t) = (Iic t).indicator (fun _ => tail P (X t) i) := by
        ext s
        simp [F,Set.indicator]
      have hs : Iic t ∩ Icc η 1 = Icc η t := by
        ext s
        exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
      dsimp only
      rw [he,integral_indicator measurableSet_Iic]
      unfold μ
      rw [Measure.restrict_restrict measurableSet_Iic,hs,setIntegral_const,Real.volume_real_Icc,
        max_eq_left (sub_nonneg.mpr ht.1),smul_eq_mul,mul_comm,prefixWeight]

lemma excess_tail (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hx : 0 ≤ x) : excess P i x ≤ tail P x i := by
  have h := integral_mono_ae (excess_int P i hP x)
    ((integrable_const (1:ℝ)).indicator measurableSet_Ioi) (by
      filter_upwards [hP i] with y hy
      by_cases h : y ∈ Ioi x
      · rw [indicator_of_mem h]
        exact max_le ((sub_le_self _ hx).trans hy) zero_le_one
      rw [indicator_of_notMem h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))])
  rwa [integral_indicator_const _ measurableSet_Ioi,smul_eq_mul,mul_one] at h

lemma raisedProjection_mass (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hη : η ∈ Ico (0:ℝ) 1)
    (hX : Measurable X) (hx : ∀ u ∈ Icc η 1, 0 ≤ X u) :
    (∫ t in Icc η 1, |adjustment (prefixLaw η) (prefixWeight η) referenceSurvival
      (raisedExcess P i X) t|) ≤ 2*projectionNorm η*((1-η)*raisedMean P i X η) := by
  have hi := raisedExcess_integrable P i hP hX hx
  have hj := weight_integrable (raised_tail_integrable P i hX η)
  rw [raisedMean_eq P i hη.2 hX,mul_comm 2,mul_assoc,← integral_const_mul]
  refine (adjustment_L1 hη hi).trans (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans (projectionNorm_one hη)))
  apply setIntegral_mono_on (weight_integrable hi).abs (hj.const_mul _) measurableSet_Icc
  intro t ht
  change |referenceSurvival t*excess P i (X t)*prefixWeight η t| ≤ 2*(tail P (X t) i*prefixWeight η t)
  rw [abs_mul,abs_mul,abs_of_nonneg (excess_nonneg P i _),abs_of_nonneg
    (show 0 ≤ prefixWeight η t from sub_nonneg.mpr ht.1),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (survival_abs t) (excess_tail P i hP (hx t ht))
    (excess_nonneg P i _) (by norm_num)) (sub_nonneg.mpr ht.1)

end FreeOrder.Upper.Pooling
end
