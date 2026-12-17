import FreeOrder.Upper.RaisedMass

/-! Bounds for the density and normalization of the inspection clock. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Pooling
variable {η t x D b : ℝ} {X : ℝ → ℝ}
variable {n : ℕ} (P : Instance n) (i : Fin n)

lemma raisedHazard_bound (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1)
    (hb : 0 < b) (hX : Measurable X) (hx : ∀ u ∈ Icc η 1, b*u ≤ X u)
    (hη : 0 ≤ η) (ht : t ∈ Icc η 1) :
    raisedHazard P i X t ∈ Icc 0 (moment P i/b) := by
  have hn : ∀ u, 0 ≤ tail P u i := fun _ => measureReal_nonneg
  refine ⟨integral_nonneg (fun u => hn _),?_⟩
  have hm : Antitone (fun t => tail P t i) := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  have hm' : Antitone (fun t => tail P (b*t) i) :=
    fun _ _ h => hm (mul_le_mul_of_nonneg_left h hb.le)
  have hi : IntegrableOn (fun t => tail P (b*t) i) (Icc 0 1) :=
    (hm'.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have hs : Icc t 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (hη.trans ht.1) le_rfl
  have hh : raisedHazard P i X t ≤ ∫ u in Icc (0:ℝ) 1, tail P (b*u) i := by
    refine (setIntegral_mono_on (raised_tail_integrable P i hX t)
      (hi.mono_set hs) measurableSet_Icc ?_).trans
        (setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => hn _) hs.eventuallyLE)
    intro u hu
    exact hm (hx u ⟨ht.1.trans hu.1,hu.2⟩)
  refine hh.trans ?_
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun x => tail P x i) hb.ne',
    mul_zero,mul_one,intervalIntegral.integral_of_le hb.le,smul_eq_mul,← div_eq_inv_mul]
  have hi' := (P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hP)) i
  exact div_le_div_of_nonneg_right ((cappedMoment_layer P hb.le i).trans
    (integral_mono (capped_integrable P _ hb.le i) hi' (fun _ => min_le_left _ _))) hb.le

lemma raisedMean_bound (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1)
    (hb : 0 < b) (hX : Measurable X) (hx : ∀ u ∈ Icc η 1, b*u ≤ X u)
    (hη : η ∈ Ico (0:ℝ) 1) :
    raisedMean P i X η ∈ Icc 0 (moment P i/b) := by
  refine ⟨div_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => measureReal_nonneg)
    (sub_nonneg.mpr hη.2.le),?_⟩
  have h := setIntegral_mono_on (raisedHazard_continuous P i hX hη.2.le).integrableOn_Icc
    (integrable_const (moment P i/b) (μ:=volume.restrict (Icc η 1))) measurableSet_Icc
    (fun _ hu => (raisedHazard_bound P i hP hb hX hx hη.1 hu).2)
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hη.2.le),smul_eq_mul,mul_comm] at h
  exact (div_le_iff₀ (sub_pos.mpr hη.2)).mpr h

lemma raisedExcess_bound (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1)
    (hx : 0 ≤ X t) : |raisedExcess P i X t| ≤ 2 * moment P i := by
  have hi := (P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hP)) i
  have he : excess P i (X t) ≤ moment P i := by
    apply integral_mono_ae (excess_int P i hP _) hi
    filter_upwards [P.nonnegative i] with y hy
    exact max_le (sub_le_self _ hx) hy
  rw [raisedExcess,abs_mul,abs_of_nonneg (excess_nonneg P i _)]
  exact mul_le_mul (survival_abs t) he (excess_nonneg P i _) (by norm_num)

theorem raisedTilt_bound (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1)
    (hb : 0 < b) (hX : Measurable X) (hx : ∀ u ∈ Icc η 1, b*u ≤ X u)
    (hη : η ∈ Ico (0:ℝ) 1) (ht : t ∈ Icc η 1) (D : ℝ) :
    |raisedTilt P i X η D t| ≤ (2/5/b + 2*|D| *projectionNorm η)*moment P i := by
  have h₁ := raisedHazard_bound P i hP hb hX hx hη.1 ht
  have h₂ := raisedMean_bound P i hP hb hX hx hη
  have hr : |raisedHazard P i X t - raisedMean P i X η| ≤ moment P i/b :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ h₂.1).trans h₁.2,(sub_le_self _ h₁.1).trans h₂.2⟩
  have h₀ (u : ℝ) (hu : u ∈ Icc η 1) : 0 ≤ X u :=
    (mul_nonneg hb.le (hη.1.trans hu.1)).trans (hx u hu)
  have hm : 0 ≤ moment P i := integral_nonneg_of_ae (P.nonnegative i)
  have hh := adjustment_sup hη (raisedExcess_integrable P i hP hX h₀)
    (M:=2*moment P i) (by positivity) (fun u hu => raisedExcess_bound P i hP (h₀ u hu)) ht
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2/5)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2/5))
    (mul_le_mul_of_nonneg_left hh (abs_nonneg D))).trans_eq (by ring)

end FreeOrder.Upper.Pooling
end
