import FreeOrder.Upper.Calibration
import FreeOrder.Upper.Truncation

/-!
# Calibration on an interval of multipliers

Sort independent tagged observations from an arbitrary score law. Atoms outside
the working interval, including sentinel values for an empty score or an initial
cap, are allowed. The hypotheses concern the population CDF near one.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Ranks

theorem adjacent_indices (k : ℕ) (hk : 4 ≤ k) {C : ℝ} (hl : 1/2 ≤ C) (hu : C ≤ 3/4) :
    ∃ j : ℕ, 0 < j ∧ j+1 ≤ k ∧ ∃ p ∈ Icc (0:ℝ) 1, (j:ℝ)+p = ((k:ℝ)+1)*C := by
  let x := ((k:ℝ)+1)*C
  have hk' : (4:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hx : 1 ≤ x := by
    unfold x
    nlinarith only [hl,hk']
  have hxk : x < (k:ℝ) := by
    unfold x
    nlinarith only [hu,hk']
  have h0 : 0 ≤ x := by linarith
  refine ⟨⌊x⌋₊, (Nat.one_le_floor_iff x).mpr hx,
    (Nat.floor_lt h0).mpr hxk, x - ⌊x⌋₊, ?_, ?_⟩
  · exact ⟨sub_nonneg.mpr (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one x]⟩
  · unfold x
    ring

abbrev ScoreSample (k : ℕ) := ℝ × (Fin k → TaggedValue)

/-- Select a numerical score after sorting the tagged observations. -/
def multiplier (k j : ℕ) (hj : 0 < j) (hj1 : j+1 ≤ k)
    (p : ℝ) (z : ScoreSample k) : ℝ :=
  (ofLex (if z.1 ≤ p then selectedPair k (j+1) (by omega) hj1 z.2
    else selectedPair k j hj (by omega) z.2)).1

theorem measurable_multiplier (k j : ℕ) (hj : 0 < j) (hj1 : j+1 ≤ k) (p : ℝ) :
    Measurable (multiplier k j hj hj1 p) := by
  have hm (l : ℕ) (hl : 0 < l) (hlk : l ≤ k) : Measurable (selectedPair k l hl hlk) :=
    measurable_sampleOrderStatistic (ι := Fin k) (k+1-l) (by omega) (by simp; omega)
  exact measurable_taggedNumeric.comp (Measurable.ite (measurableSet_le measurable_fst
    measurable_const) ((hm (j+1) (by omega) hj1).comp measurable_snd)
      ((hm j hj (by omega)).comp measurable_snd))

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Every tag gives a population rank between the two numerical CDFs. -/
theorem tagged_sandwich (y : TaggedValue) :
    μ.real (Iio (ofLex y).1) ≤ orderCDF (independentTaggedLaw μ) y ∧
      orderCDF (independentTaggedLaw μ) y ≤ μ.real (Iic (ofLex y).1) := by
  have hm : MeasurableSet (Iic y) :=
    measurableSet_taggedValue_le.preimage (measurable_id.prodMk measurable_const)
  rw [orderCDF, independentTaggedLaw, map_measureReal_apply measurable_toTaggedValue hm]
  have hv (s : Set ℝ) :
      (μ.prod Sample.uniformClock).real (s ×ˢ (Set.univ : Set ℝ)) = μ.real s := by
    simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one]
  constructor
  · rw [← hv (Iio (ofLex y).1)]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change toLex z ≤ y
    rw [Prod.Lex.le_iff]
    exact Or.inl hz.1
  · rw [← hv (Iic (ofLex y).1)]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change toLex z ≤ y at hz
    rw [Prod.Lex.le_iff] at hz
    exact ⟨hz.elim (fun h ↦ h.le) (fun h ↦ h.1.le), mem_univ _⟩

variable (k j : ℕ) (hj : 0 < j) (hj1 : j+1 ≤ k) (p : ℝ)

theorem mixed_sandwich (z : ScoreSample k) :
    μ.real (Iio (multiplier k j hj hj1 p z)) ≤ mixedRank μ k j hj hj1 p z ∧
    mixedRank μ k j hj hj1 p z ≤ orderCDF μ (multiplier k j hj hj1 p z) := by
  unfold multiplier mixedRank rank
  split <;> exact tagged_sandwich μ _

/-- All three estimates of Section 6 with explicit constants. -/
theorem calibration_guarantee {C η c d : ℝ}
    (hp : p ∈ Icc (0:ℝ) 1) (hindex : (j:ℝ)+p = ((k:ℝ)+1)*C)
    (hC : C ∈ Icc (0:ℝ) 1) (hη : 0 < η) (hc : 0 < c)
    (hpilot : |orderCDF μ 1 - C| ≤ d) (hd : d ≤ c*η/2)
    (hatom : ∀ x ∈ Icc (1-η) (1+η), μ.real {x}=0)
    (hslope : ∀ x ∈ Icc (1-η) (1+η), ∀ y ∈ Icc (1-η) (1+η), x ≤ y →
      c*(y-x) ≤ orderCDF μ y - orderCDF μ x) :
    let L := multiplier k j hj hj1 p
    let A := L ⁻¹' Icc (1-η) (1+η)
    let P := mixedLaw μ k
    P.real Aᶜ * (c*η/2)^2 ≤ 1 / (4*((k:ℝ)+1)) ∧
    c^2 * (∫ z in A, (L z - 1)^2 ∂P) ≤ 2 / (4*((k:ℝ)+1)) + 2*d^2 ∧
    |∫ z in A, orderCDF μ (L z) - C ∂P| ≤ P.real Aᶜ := by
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
  have heq (x : ScoreSample k) (hx : x ∈ A) : orderCDF μ (L x) = Z x := by
    obtain ⟨hlo,hhi⟩ := mixed_sandwich μ k j hj hj1 p x
    refine le_antisymm ?_ hhi
    unfold orderCDF
    rw [real_closedCDF_eq_strict_add_atom,hatom (L x) hx,add_zero]
    exact hlo
  have hone : (1:ℝ) ∈ Icc (1-η) (1+η) := ⟨by linarith, by linarith⟩
  have hleft : 1-η ∈ Icc (1-η) (1+η) := ⟨le_rfl, by linarith⟩
  have hright : 1+η ∈ Icc (1-η) (1+η) := ⟨by linarith, le_rfl⟩
  have hbad (x : ScoreSample k) (hx : x ∉ A) : c*η/2 ≤ |Z x-C| := by
    have hxl : μ.real (Iio (L x)) ≤ Z x := (mixed_sandwich μ k j hj hj1 p x).1
    have hxu : Z x ≤ orderCDF μ (L x) := (mixed_sandwich μ k j hj hj1 p x).2
    by_cases hx0 : L x < 1-η
    · have H := hslope (1-η) hleft 1 hone hone.1
      have H' := orderCDF_monotone μ hx0.le
      linarith only [H,H',hxu,hd,(abs_le.mp hpilot).2,neg_le_abs (Z x-C)]
    · have hx1 : 1+η < L x := lt_of_not_ge (fun h ↦ hx ⟨le_of_not_gt hx0,h⟩)
      have H := hslope 1 hone (1+η) hright hone.2
      have H' : orderCDF μ (1+η) ≤ μ.real (Iio (L x)) :=
        measureReal_mono (fun _ h ↦ lt_of_le_of_lt h hx1)
      linarith only [H,H',hxl,hd,(abs_le.mp hpilot).1,le_abs_self (Z x-C)]
  have hi (x : ScoreSample k) (hx : x ∈ A) : c * |L x-1| ≤ |Z x-C| + d := by
    rw [← heq x hx]
    rcases le_total (L x) 1 with ha|ha
    · rw [abs_of_nonpos (sub_nonpos.mpr ha)]
      linarith only [hslope _ hx _ hone ha, (abs_le.mp hpilot).2,
        neg_le_abs (orderCDF μ (L x)-C)]
    · rw [abs_of_nonneg (sub_nonneg.mpr ha)]
      linarith only [hslope _ hone _ hx ha, (abs_le.mp hpilot).1,
        le_abs_self (orderCDF μ (L x)-C)]
  refine ⟨(bad_rank_mass hA h2 (by positivity) hbad).trans hv, ?_,
    truncated_rank_bias hA hZ hm hZb heq⟩
  refine (truncated_rank_mse hA h2 hL hc.le hi).trans ?_
  have hh := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 2 by norm_num)
  rw [← mul_div_assoc, mul_one] at hh
  exact add_le_add_left hh _

end FreeOrder.Upper.Ranks
