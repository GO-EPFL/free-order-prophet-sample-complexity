import FreeOrder.Upper.RateFloor
import FreeOrder.Lower.TailShift

/-! Relative entropy controls the cumulative log tail along any part
of the path bounded away from zero. The estimate is uniform even if the
observed CDF is arbitrarily small. -/
noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock
variable {N v : ℝ → ℝ} {V b δ r x η t : ℝ}

lemma entropy_absolute (x : ℝ) (hδ : 0 ≤ δ) :
    (1-Real.exp (-δ)) * (|x|-δ) ≤ x - (1 - Real.exp (-x)) := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact entropy_tangent _ _
  rw [abs_of_nonpos h]
  rcases le_total (-x) δ with hs|hs
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr hδ))) (sub_nonpos.mpr hs)).trans
      (by linarith only [Real.add_one_le_exp (-x)])
  have ht : 1 - Real.exp (-δ) ≤ Real.exp δ - 1 := by
    linarith only [Real.add_one_le_exp (-δ),Real.add_one_le_exp δ]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x-δ)) (Real.exp_pos δ).le
  rw [← Real.exp_add,show δ+(-x-δ) = -x by ring] at he
  linarith only [he,Real.add_one_le_exp δ,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hs)]

theorem entropy_log_error (hr : 0 < r) (x : ℝ) (hδ : 0 ≤ δ) :
    r * (1-Real.exp (-δ)) * (|x + Real.log r| - δ) ≤ divergence r (Real.exp (-x)) := by
  have he : r * Real.exp (-(x+Real.log r)) = Real.exp (-x) := by
    rw [neg_add,Real.exp_add,Real.exp_neg (Real.log r),Real.exp_log hr]
    field_simp
  have h := mul_le_mul_of_nonneg_left (entropy_absolute (x+Real.log r) hδ) hr.le
  unfold divergence
  rw [Real.log_div hr.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith only [h,he]

def pathEntropy (N v : ℝ → ℝ) (u : ℝ) := divergence (Z u) (Real.exp (-N (v u)))

theorem entropy_along_flow (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Measurable N) (hb : 0 < b) (hv : Continuous v) (hz : v 0 = 0)
    (hd : ∀ u, HasDerivAt v (comparisonRate N b (v u)) u)
    (he : ∀ u, elapsedTime (comparisonRate N b) (v u) = u) :
    IntegrableOn (pathEntropy N v) (Icc 0 1) ∧
      (∫ u in Icc (0:ℝ) 1, pathEntropy N v u) ≤ 2 * surplus N b (v 1) / b := by
  let g := comparisonRate N b
  let f := fun x => divergence (path g x) (Real.exp (-N x))
  have hpos (x : ℝ) : 0 < g x := hb.trans_le (rate_lower hn b x)
  have hnn (u : ℝ) : 0 ≤ pathEntropy N v u :=
    divergence_nonneg (Z_range u).1 (Real.exp_pos _)
  have hcont := path_continuous (rate_continuous hN b) hpos
  have hi : IntegrableOn f (Icc (v 0) (v 1)) := by
    rw [hz]
    exact divergence_integrable hN hn hm hcont (v 1)
  have hp (u : ℝ) (_ : u ∈ Ioo (0:ℝ) 1) : 0 ≤ g (v u) := (hpos _).le
  have hd' (u : ℝ) (_ : u ∈ Ioo (0:ℝ) 1) : HasDerivAt v (g (v u)) u := hd u
  have heq : (fun u => g (v u) • f (v u)) = fun u => g (v u) * pathEntropy N v u := by
    funext u
    simp only [smul_eq_mul,f,path,pathEntropy,show elapsedTime g (v u) = u from he u]
  have hweight := (integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg (g:=f)
    hv.continuousOn hd' hp zero_le_one).mpr hi
  rw [heq] at hweight
  have hinv : Continuous (fun u => (g (v u))⁻¹) :=
    ((rate_continuous hN b).comp hv).inv₀ (fun _ => (hpos _).ne')
  have hint : IntegrableOn (pathEntropy N v) (Icc 0 1) := by
    have hmul := hweight.mul_continuousOn hinv.continuousOn isCompact_Icc
    have hf : (fun u => g (v u) * pathEntropy N v u * (g (v u))⁻¹) = pathEntropy N v := by
      funext u
      have hnz := (hpos (v u)).ne'
      field_simp
    rwa [hf] at hmul
  refine ⟨hint,?_⟩
  have hsub := integral_Icc_deriv_smul_of_deriv_nonneg (g:=f) hv.continuousOn hd' hp zero_le_one
  rw [heq,hz] at hsub
  rw [le_div_iff₀ hb,mul_comm,← integral_const_mul]
  refine le_trans ?_ (hsub.trans_le (entropy_comparison hN hn hm hb (he 1)).2)
  exact integral_mono (hint.const_mul _) hweight
    (fun u => mul_le_mul_of_nonneg_right (rate_lower hn b _) (hnn u))


def logError (N v : ℝ → ℝ) (u : ℝ) := |N (v u) + Real.log (Z u)|

theorem pointwise_log_error (hη : η ∈ Ioc (0:ℝ) 1) (hδ : 0 < δ)
    {u : ℝ} (hu : u ∈ Icc η 1) :
    logError N v u ≤ δ + pathEntropy N v u / (Z η * (1-Real.exp (-δ))) := by
  have hp := Z_positive hη
  have hq := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  have hZ : Z η ≤ Z u := Z_strict.monotoneOn (Ioc_subset_Icc_self hη)
      ⟨hη.1.le.trans hu.1,hu.2⟩ hu.1
  by_cases hl : logError N v u ≤ δ
  · exact hl.trans (le_add_of_nonneg_right (div_nonneg
      (divergence_nonneg (Z_range u).1 (Real.exp_pos _)) (mul_pos hp hq).le))
  rw [← sub_le_iff_le_add',le_div_iff₀ (mul_pos hp hq),mul_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ hq.le)
    (sub_nonneg.mpr (not_le.mp hl).le)).trans
    (entropy_log_error (hp.trans_le hZ) (N (v u)) hδ.le)

/-- A uniform cumulative log-intensity error. The margin δ is free,
and may be sent to zero after the surplus. -/
theorem log_error_integral (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Measurable N) (hb : 0 < b) (hv : Continuous v) (hz : v 0 = 0)
    (hd : ∀ u, HasDerivAt v (comparisonRate N b (v u)) u)
    (he : ∀ u, elapsedTime (comparisonRate N b) (v u) = u)
    (hη : η ∈ Ioc (0:ℝ) 1) (hδ : 0 < δ) (ht : t ∈ Icc η 1) :
    IntegrableOn (logError N v) (Icc t 1) ∧
    (∫ u in Icc t 1, logError N v u) ≤
      δ + (2 * surplus N b (v 1) / b) / (Z η * (1-Real.exp (-δ))) := by
  obtain ⟨hi,hu⟩ := entropy_along_flow hN hn hm hb hv hz hd he
  have ht0 := hη.1.le.trans ht.1
  have hsub : Icc t 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left ht0
  have hp := mul_pos (Z_positive hη) (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ)))
  have hii := hi.mono_set hsub
  have hc := (integrable_const (μ:=volume.restrict (Icc t 1)) δ).add
    (hii.div_const (Z η * (1-Real.exp (-δ))))
  have he' : ∀ u ∈ Icc t 1, logError N v u ≤
      δ + pathEntropy N v u / (Z η * (1-Real.exp (-δ))) :=
    fun _ hu => pointwise_log_error hη hδ ⟨ht.1.trans hu.1,hu.2⟩
  have hm' : Measurable (logError N v) :=
    continuous_abs.measurable.comp ((hm.comp hv.measurable).add Z_continuous.measurable.log)
  have hint : IntegrableOn (logError N v) (Icc t 1) := by
    apply hc.mono' hm'.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ logError N v u from abs_nonneg _)]
    exact he' u hu
  refine ⟨hint,?_⟩
  have hn' : ∀ u, 0 ≤ pathEntropy N v u := fun u =>
    divergence_nonneg (Z_range u).1 (Real.exp_pos _)
  have hl := setIntegral_mono_set hi (Filter.Eventually.of_forall hn')
    (Filter.Eventually.of_forall fun _ h => hsub h)
  calc
    _ ≤ ∫ u in Icc t 1, δ + pathEntropy N v u / (Z η * (1-Real.exp (-δ))) :=
      setIntegral_mono_on hint hc measurableSet_Icc he'
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (hii.div_const _),integral_div,
        setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
      exact add_le_add (mul_le_of_le_one_left hδ.le (max_le (sub_le_self _ ht0) zero_le_one))
        (div_le_div_of_nonneg_right (hl.trans hu) hp.le)

end FreeOrder.Upper.Pooling
end
