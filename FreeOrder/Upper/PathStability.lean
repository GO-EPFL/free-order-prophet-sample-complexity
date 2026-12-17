import FreeOrder.Upper.WeightedClock

/-! Quantitative approach to the equality-case generator and continuation
curve. The bounds involve two freely chosen positive parameters and no
subsequence selection. -/
noncomputable section
open Set MeasureTheory
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock

variable {N v : ℝ → ℝ} {t η b δ B : ℝ}

def stabilityError (N : ℝ → ℝ) (b V η δ : ℝ) :=
  δ + (2 * surplus N b V / b) / (Z η * (1-Real.exp (-δ)))

lemma reference_range (t : ℝ) : referenceSurvival t ∈ Icc (1/4:ℝ) 2 := by
  have h := Cert.IID.Scalar.fractionBounds.2
  have hC : Cert.IID.Scalar.fraction ≤ 3/4 := by linarith
  have hp := fraction_pos
  have hb : 0 ≤ Z t * (1-Real.log (Z t)) :=
    mul_nonneg (Z_range _).1 (sub_nonneg.mpr
      ((Real.log_nonpos (Z_range t).1 (Z_range t).2).trans zero_le_one))
  refine ⟨?_,(mul_le_mul_of_nonneg_left (velocity_bounds (Z_range t)).2 hp.le).trans
    (by linarith)⟩
  unfold referenceSurvival velocity
  rw [mul_add,mul_sub,mul_inv_cancel₀ hp.ne']
  linarith only [hC,mul_nonneg hp.le hb]

lemma stability_nonneg (hη : η ∈ Ioc (0:ℝ) 1) (hδ : 0 < δ) (hb : 0 < b)
    {V : ℝ} (hF : 0 ≤ surplus N b V) : 0 ≤ stabilityError N b V η δ := by
  have hp := Z_positive hη
  have hq := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  unfold stabilityError
  positivity

theorem path_rate_stability (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Measurable N) (hs : ∀ u > 1, N u = 0)
    (hb : 0 < b) (hv : Continuous v) (h0 : v 0 = 0)
    (hd : ∀ u, HasDerivAt v (comparisonRate N b (v u)) u)
    (he : ∀ u, elapsedTime (comparisonRate N b) (v u) = u)
    (hB : b + (∫ u in Ioi 0, N u) ≤ B) (hη : η ∈ Ioc (0:ℝ) 1)
    (hδ : 0 < δ) (ht : t ∈ Icc η 1) :
    |pathRate N b v t - b/referenceSurvival t| ≤
      4 * ((2*B) * stabilityError N b (v 1) η δ +
        (δ + 2 * surplus N b (v 1) / (1-Real.exp (-δ)))) := by
  have hp := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  have hlo (x : ℝ) : b ≤ pathRate N b v x := rate_lower hn _ _
  have hhi (x : ℝ) : pathRate N b v x ≤ B := (rate_upper hN hn _ _).trans hB
  have hB' := hb.trans_le ((hlo t).trans (hhi t))
  have hterm : |pathRate N b v 1 - b| ≤ δ + 2 * surplus N b (v 1) / (1-Real.exp (-δ)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hlo _)),← sub_le_iff_le_add',le_div_iff₀ hp,mul_comm]
    exact surplus_from_escape hN hn hm hs hb (he 1) hδ.le
  have hmain : |referenceSurvival t * pathRate N b v t - pathRate N b v 1| ≤
      (2*B)*stabilityError N b (v 1) η δ := by
    have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨hη.1.trans_le ht.1,ht.2⟩
    obtain ⟨hint,hu⟩ := log_error_integral hN hn hm hb hv h0 hd he hη hδ ht
    rw [weighted_clock_identity hN hn hb hv h0 hd ht',← Real.norm_eq_abs]
    rw [integral_Icc_eq_integral_Ioc] at hu
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*B))
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le ((hint.mono_set Ioc_subset_Icc_self).const_mul _)
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg
      (mul_nonneg (reference_survival_positive u).le (hb.le.trans (hlo u)))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (reference_range u).2 (hhi u) (hb.le.trans (hlo u)) (by norm_num))
      (abs_nonneg _)
  have hsum := (abs_sub_le (referenceSurvival t * pathRate N b v t)
    (pathRate N b v 1) b).trans (add_le_add hmain hterm)
  have hprod : referenceSurvival t * |pathRate N b v t - b/referenceSurvival t| =
      |referenceSurvival t * pathRate N b v t - b| := by
    conv_lhs => lhs; rw [← abs_of_pos (reference_survival_positive t)]
    rw [← abs_mul,mul_sub,mul_div_cancel₀ _ (reference_survival_positive t).ne']
  rw [← hprod] at hsum
  linarith only [hsum,mul_le_mul_of_nonneg_right (reference_range t).1
    (abs_nonneg (pathRate N b v t - b/referenceSurvival t))]

def rateError (N : ℝ → ℝ) (b V B η δ : ℝ) :=
  4 * ((2*B) * stabilityError N b V η δ + (δ + 2 * surplus N b V / (1-Real.exp (-δ))))

def referencePath (b t : ℝ) := ∫ u in (0:ℝ)..t, b/referenceSurvival u

lemma reference_path_derivative (b t : ℝ) :
    HasDerivAt (referencePath b) (b/referenceSurvival t) t := by
  have hc : Continuous (fun u => b/referenceSurvival u) :=
    continuous_const.div reference_survival_continuous (fun u => (reference_survival_positive u).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma reference_path_continuous (b : ℝ) : Continuous (referencePath b) :=
  continuous_iff_continuousAt.mpr fun t => (reference_path_derivative b t).continuousAt

lemma step_abs {f d : ℝ → ℝ} {s t K : ℝ} (hst : s ≤ t) (hc : Continuous f)
    (hd : ∀ u, HasDerivAt f (d u) u) (hk : ∀ u ∈ Icc s t, |d u| ≤ K) :
    |f t - f s| ≤ K*(t-s) := by
  rcases hst.eq_or_lt with he|he
  · simp [he]
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope f d he hc.continuousOn (fun u _ => hd u)
  have h' := hk u (Ioo_subset_Icc_self hu)
  rwa [h,abs_div,abs_of_pos (sub_pos.mpr he),div_le_iff₀ (sub_pos.mpr he)] at h'

theorem path_uniform (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Measurable N) (hs : ∀ u > 1, N u = 0)
    (hb : 0 < b) (hv : Continuous v) (h0 : v 0 = 0)
    (hd : ∀ u, HasDerivAt v (comparisonRate N b (v u)) u)
    (he : ∀ u, elapsedTime (comparisonRate N b) (v u) = u)
    (hB : b + (∫ u in Ioi 0, N u) ≤ B) (hη : η ∈ Ioc (0:ℝ) 1)
    (hδ : 0 < δ) (ht : t ∈ Icc (0:ℝ) 1) :
    |v t - referencePath b t| ≤ 4*B*η + rateError N b (v 1) B η δ := by
  have hB₀ : b ≤ B := (le_add_of_nonneg_right (integral_nonneg hn)).trans hB
  have hB' := hb.trans_le hB₀
  let f := fun u => v u - referencePath b u
  let d := fun u => pathRate N b v u - b/referenceSurvival u
  have hc : Continuous f := hv.sub (reference_path_continuous b)
  have hd' (u : ℝ) : HasDerivAt f (d u) u := (hd u).sub (reference_path_derivative b u)
  have hzero : f 0 = 0 := by simp [f,h0,referencePath]
  have hcoarse (u : ℝ) (_ : u ∈ Icc 0 (min t η)) : |d u| ≤ 4*B := by
    have hpos : 0 < pathRate N b v u := hb.trans_le (rate_lower hn _ _)
    have hupper : pathRate N b v u ≤ B := (rate_upper hN hn _ _).trans hB
    have hq : b/referenceSurvival u ≤ 4*B := by
      rw [div_le_iff₀ (reference_survival_positive u)]
      linarith only [hB₀,mul_le_mul_of_nonneg_left (reference_range u).1 hB'.le]
    unfold d
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (div_pos hb (reference_survival_positive u)).le).trans
      (by linarith only [hB',hupper]), (sub_le_self _ hpos.le).trans hq⟩
  have hf := step_abs (le_min ht.1 hη.1.le) hc hd' hcoarse
  rw [hzero,sub_zero,sub_zero] at hf
  have hf' := hf.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  let R := rateError N b (v 1) B η δ
  have hrate (u : ℝ) (hu : u ∈ Icc η 1) : |d u| ≤ R :=
    path_rate_stability hN hn hm hs hb hv h0 hd he hB hη hδ hu
  have hR : 0 ≤ R := (abs_nonneg _).trans (hrate η (left_mem_Icc.mpr hη.2))
  change |f t| ≤ 4*B*η + R
  rcases le_total t η with h|h
  · rw [min_eq_left h] at hf'
    exact hf'.trans (le_add_of_nonneg_right hR)
  rw [min_eq_right h] at hf'
  have hh := step_abs h hc hd' (fun u hu => hrate u ⟨hu.1,hu.2.trans ht.2⟩)
  have ht' : R * (t-η) ≤ R := mul_le_of_le_one_right hR ((sub_le_self _ hη.1.le).trans ht.2)
  exact (abs_le.mpr (by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hf'
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hh.trans ht')
    constructor <;> linarith))

end FreeOrder.Upper.Pooling
end
