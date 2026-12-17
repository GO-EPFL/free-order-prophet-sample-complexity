import FreeOrder.Upper.CalibrationGuarantee

/-! Rank calibration with atoms on the multiplier grid. On the working
interval the population score CDF brackets the true duration to within
the motion over one grid cell, even at a score tie. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Ranks
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : Set Ω} {Z T : Ω → ℝ} {C e : ℝ}

lemma bounded_rank_bias (hA : MeasurableSet A) (hi : Integrable Z P) (hZmeas : Measurable Z)
    (hm : (∫ x, Z x ∂P) = C) (hbound : ∀ x, |Z x - C| ≤ 1)
    (he : 0 ≤ e) (hT : Measurable T) (heq : ∀ x ∈ A, |T x - Z x| ≤ e) :
    |∫ x in A, T x - C ∂P| ≤ P.real Aᶜ + e := by
  have hz := truncated_rank_bias (T:=Z) hA hi hm hbound (fun _ _ => rfl)
  have he' : IntegrableOn (fun x => T x - Z x) A P := by
    apply Integrable.of_bound (hT.sub hZmeas).aestronglyMeasurable e
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [Real.norm_eq_abs]
    exact heq x hx
  have hh : |∫ x in A, T x - Z x ∂P| ≤ e := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C:=e) (measure_lt_top P A) ?_).trans
      (mul_le_of_le_one_right he measureReal_le_one)
    intro x hx
    rw [Real.norm_eq_abs]
    exact heq x hx
  have heq' : (fun x => T x - C) = fun x => Z x - C + (T x - Z x) := by
    funext x
    ring
  rw [heq',integral_add (hi.sub' (integrable_const _)).integrableOn he']
  exact (abs_add_le _ _).trans (add_le_add hz hh)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
  (k j : ℕ) (hj : 0 < j) (hj1 : j+1 ≤ k) (p : ℝ)

/-- The hypotheses permit both sentinels, arbitrary ties and an arbitrary
score law away from the working interval. -/
theorem grid_calibration {C η c d e : ℝ} {T : ℝ → ℝ}
    (hp : p ∈ Icc (0:ℝ) 1) (hindex : (j:ℝ)+p = ((k:ℝ)+1)*C)
    (hC : C ∈ Icc (0:ℝ) 1) (hη : 0 < η) (hc : 0 < c) (he : 0 ≤ e)
    (hpilot : |T 1 - C| ≤ d) (hd : d+e ≤ c*η/2) (hT : Measurable T)
    (hbracket : ∀ x ∈ Icc (1-η) (1+η),
      T x-e ≤ μ.real (Iio x) ∧ orderCDF μ x ≤ T x+e)
    (hslope : ∀ x ∈ Icc (1-η) (1+η), ∀ y ∈ Icc (1-η) (1+η), x ≤ y →
      c*(y-x) ≤ T y - T x) :
    let L := multiplier k j hj hj1 p
    let A := L ⁻¹' Icc (1-η) (1+η)
    let P := mixedLaw μ k
    P.real Aᶜ * (c*η/2)^2 ≤ 1 / (4*((k:ℝ)+1)) ∧
    c^2 * (∫ z in A, (L z - 1)^2 ∂P) ≤ 2 / (4*((k:ℝ)+1)) + 2*(d+e)^2 ∧
    |∫ z in A, T (L z) - C ∂P| ≤ P.real Aᶜ + e := by
  let L := multiplier k j hj hj1 p
  let A := L ⁻¹' Icc (1-η) (1+η)
  let P := mixedLaw μ k
  let Z := mixedRank μ k j hj hj1 p
  have hA : MeasurableSet A := measurableSet_Icc.preimage (measurable_multiplier k j hj hj1 p)
  have hZ : Integrable Z P := by
    simpa only [pow_one] using integrable_mixedRank_pow μ k j hj hj1 p 1
  have hZb (x : ScoreSample k) : |Z x-C| ≤ 1 := by
    have ht : Z x ∈ Icc (0:ℝ) 1 := mixedRank_unit μ k j hj hj1 p x
    exact abs_le.mpr ⟨by linarith [ht.1,hC.2],by linarith [ht.2,hC.1]⟩
  have h2 : Integrable (fun x ↦ (Z x - C)^2) P := by
    apply Integrable.of_bound (((measurable_mixedRank μ k j hj hj1 p).sub
      measurable_const).pow_const 2).aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hZb x)
  have hL : IntegrableOn (fun x ↦ (L x - 1)^2) A P := by
    apply Integrable.of_bound (((measurable_multiplier k j hj hj1 p).sub
      measurable_const).pow_const 2).aestronglyMeasurable (η^2)
    filter_upwards [ae_restrict_mem hA] with x hx
    change L x ∈ Icc (1-η) (1+η) at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    change |L x - 1| ^ 2 ≤ η^2
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨by linarith only [hx.1], by linarith only [hx.2]⟩) 2
  obtain ⟨hm,hv⟩ := centering_moments μ k j hj hj1 p hp hindex
  have heq (x : ScoreSample k) (hx : x ∈ A) : |T (L x)-Z x| ≤ e := by
    obtain ⟨hlo,hhi⟩ := mixed_sandwich μ k j hj hj1 p x
    obtain ⟨h₁,h₂⟩ := hbracket (L x) hx
    exact abs_le.mpr ⟨by linarith only [hhi,h₂],by linarith only [hlo,h₁]⟩
  have hone : (1:ℝ) ∈ Icc (1-η) (1+η) := ⟨by linarith, by linarith⟩
  have hleft : 1-η ∈ Icc (1-η) (1+η) := ⟨le_rfl, by linarith⟩
  have hright : 1+η ∈ Icc (1-η) (1+η) := ⟨by linarith, le_rfl⟩
  have hbad (x : ScoreSample k) (hx : x ∉ A) : c*η/2 ≤ |Z x-C| := by
    have hxl : μ.real (Iio (L x)) ≤ Z x := (mixed_sandwich μ k j hj hj1 p x).1
    have hxu : Z x ≤ orderCDF μ (L x) := (mixed_sandwich μ k j hj hj1 p x).2
    by_cases hx0 : L x < 1-η
    · have H := hslope (1-η) hleft 1 hone hone.1
      have H' := orderCDF_monotone μ hx0.le
      linarith only [H,H',hxu,hd,(abs_le.mp hpilot).2,neg_le_abs (Z x-C),(hbracket _ hleft).2]
    · have hx1 : 1+η < L x := lt_of_not_ge (fun h ↦ hx ⟨le_of_not_gt hx0,h⟩)
      have H := hslope 1 hone (1+η) hright hone.2
      have H' : μ.real (Iio (1+η)) ≤ μ.real (Iio (L x)) :=
        measureReal_mono (Iio_subset_Iio hx1.le)
      linarith only [H,H',hxl,hd,(abs_le.mp hpilot).1,le_abs_self (Z x-C),(hbracket _ hright).1]
  have hi (x : ScoreSample k) (hx : x ∈ A) : c * |L x-1| ≤ |Z x-C| + (d+e) := by
    rcases le_total (L x) 1 with ha|ha
    · rw [abs_of_nonpos (sub_nonpos.mpr ha)]
      linarith only [hslope _ hx _ hone ha,(abs_le.mp hpilot).2,
        (abs_le.mp (heq x hx)).1,neg_le_abs (Z x-C)]
    · rw [abs_of_nonneg (sub_nonneg.mpr ha)]
      linarith only [hslope _ hone _ hx ha,(abs_le.mp hpilot).1,
        (abs_le.mp (heq x hx)).2,le_abs_self (Z x-C)]
  refine ⟨(bad_rank_mass hA h2 (by positivity) hbad).trans hv, ?_,
    bounded_rank_bias hA hZ (measurable_mixedRank μ k j hj hj1 p) hm hZb he
      (hT.comp (measurable_multiplier k j hj hj1 p)) heq⟩
  refine (truncated_rank_mse hA h2 hL hc.le hi).trans ?_
  have hh := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 2 by norm_num)
  rw [← mul_div_assoc, mul_one] at hh
  exact add_le_add_left hh _

end FreeOrder.Upper.Ranks
end
