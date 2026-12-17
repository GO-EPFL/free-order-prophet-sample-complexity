import FreeOrder.Upper.PoissonBounds
import FreeOrder.Statistics.Censor

/-!
# The actual product after randomized deletion

The cutoff multipliers have the uniform law on (1,2]. We realize a new
marginal as a pushforward and take the product of these marginals. The
integrated tail formula then agrees with the pilot transformation in
Section 4. The bound on the lost maximum holds with arbitrary atoms.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Pooling
open FreeOrder.Model FreeOrder.Statistics
variable {n : ℕ} (P : Instance n)

def retain (a : ℝ) (z : ℝ × ℝ) := if z.1 * a < z.2 then z.2 else 0

theorem measurable_retain (a : ℝ) : Measurable (retain a) :=
  Measurable.ite (measurableSet_lt (measurable_fst.mul_const a) measurable_snd)
    measurable_snd measurable_const

def censored (a : ℝ) : Instance n where
  law i := (cutoffLaw.prod (P.law i)).map (retain a)
  probability i := Measure.isProbabilityMeasure_map (measurable_retain a).aemeasurable
  nonnegative i := by
    apply (ae_map_iff (measurable_retain a).aemeasurable measurableSet_Ici).2
    have h : ∀ᵐ z ∂cutoffLaw.prod (P.law i), 0 ≤ z.2 :=
      measurePreserving_snd.quasiMeasurePreserving.ae (P.nonnegative i)
    filter_upwards [h] with z hz
    change 0 ≤ retain a z
    unfold retain
    split <;> simp [hz]

theorem censored_bounded (a : ℝ) (hB : ∀ i, ∀ᵐ y ∂P.law i, y ≤ 1) :
    ∀ i, ∀ᵐ y ∂(censored P a).law i, y ≤ 1 := by
  intro i
  apply (ae_map_iff (measurable_retain a).aemeasurable measurableSet_Iic).2
  have h : ∀ᵐ z ∂cutoffLaw.prod (P.law i), z.2 ≤ 1 :=
    measurePreserving_snd.quasiMeasurePreserving.ae (hB i)
  filter_upwards [h] with z hz
  change retain a z ≤ 1
  unfold retain
  split <;> simp [hz]

theorem censored_tail (a : ℝ) {x : ℝ} (hx : 0 ≤ x) (i : Fin n) :
    tail (censored P a) x i = censor (fun t ↦ tail P t i) a x := by
  let E := (retain a) ⁻¹' Ioi x
  have hE : MeasurableSet E := (measurable_retain a) measurableSet_Ioi
  have hi : Integrable (E.indicator (1 : ℝ × ℝ → ℝ)) (cutoffLaw.prod (P.law i)) :=
    (integrable_const (1:ℝ)).indicator hE
  change ((cutoffLaw.prod (P.law i)).map (retain a)).real (Ioi x) = _
  rw [map_measureReal_apply (measurable_retain a) measurableSet_Ioi,
    ← integral_indicator_one hE, integral_prod _ hi]
  unfold censor
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  have he : (fun y ↦ E.indicator (1 : ℝ × ℝ → ℝ) (t,y)) =
      (Ioi (max x (t*a))).indicator 1 := by
    funext y
    have hm : (t,y) ∈ E ↔ y ∈ Ioi (max x (t*a)) := by
      change x < retain a (t,y) ↔ max x (t*a) < y
      by_cases h : t*a < y
      · simp [retain,h]
      · simp [retain,h,not_lt.mpr hx]
    simp only [Set.indicator_apply,hm,Pi.one_apply]
  change (∫ y, E.indicator 1 (t,y) ∂P.law i) = _
  rw [he,integral_indicator_one measurableSet_Ioi]
  rfl

theorem censored_tailCount (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (censored P a).tailCount x = censor P.tailCount a x := by
  change (∑ i, tail (censored P a) x i) =
    ∫ t, ∑ i, tail P (max x (t*a)) i ∂cutoffLaw
  have hi (i : Fin n) : Integrable (fun t ↦ tail P (max x (t*a)) i) cutoffLaw := by
    have hm : Antitone (fun t ↦ tail P t i) :=
      fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
    apply Integrable.of_bound (hm.measurable.comp
      (measurable_const.max (measurable_id.mul_const a))).aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro t
    change ‖(P.law i).real (Ioi (max x (t*a)))‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  exact Finset.sum_congr rfl (fun i _ ↦ censored_tail P a hx i)

theorem censored_tail_above {a x : ℝ} (ha : 0 ≤ a) (hx : 2*a ≤ x) (i : Fin n) :
    tail (censored P a) x i = tail P x i := by
  rw [censored_tail P a (show 0 ≤ x by linarith)]
  unfold censor
  calc
    _ = ∫ _ : ℝ, tail P x i ∂cutoffLaw := by
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ t ∂cutoffLaw, t ∈ Ioc (1:ℝ) 2 from
        ae_restrict_mem measurableSet_Ioc] with t ht
      rw [max_eq_left ((mul_le_mul_of_nonneg_right ht.2 ha).trans hx)]
    _ = _ := by simp

theorem censored_tail_le (a : ℝ) {x : ℝ} (hx : 0 ≤ x) (i : Fin n) :
    tail (censored P a) x i ≤ tail P x i := by
  rw [censored_tail P a hx]
  unfold censor
  calc
    _ ≤ ∫ _ : ℝ, tail P x i ∂cutoffLaw := by
      refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
      · exact Filter.Eventually.of_forall (fun _ ↦ measureReal_nonneg)
      · exact Filter.Eventually.of_forall (fun t ↦
          measureReal_mono (Ioi_subset_Ioi (le_max_left x (t*a))))
    _ = _ := by simp

theorem moment_censored_le (a : ℝ) (i : Fin n)
    (hB : ∀ i, ∀ᵐ y ∂P.law i, y ≤ 1) :
    moment (censored P a) i ≤ moment P i := by
  have hi : Integrable id ((censored P a).law i) :=
    ((censored P a).integrable_maximum_iff.mp
      ((censored P a).integrable_maximum_of_bounded (censored_bounded P a hB))) i
  have hj : Integrable id (P.law i) := (P.integrable_maximum_iff.mp
    (P.integrable_maximum_of_bounded hB)) i
  have hmp : MeasurePreserving (retain a) (cutoffLaw.prod (P.law i)) ((censored P a).law i) :=
    ⟨measurable_retain a,rfl⟩
  have hi' := hmp.integrable_comp_of_integrable hi
  have hj' := (measurePreserving_snd (μ := cutoffLaw)).integrable_comp_of_integrable hj
  unfold moment
  change (∫ y, id y ∂(cutoffLaw.prod (P.law i)).map (retain a)) ≤ _
  rw [integral_map (measurable_retain a).aemeasurable aestronglyMeasurable_id]
  calc
    _ ≤ ∫ z : ℝ × ℝ, z.2 ∂cutoffLaw.prod (P.law i) := by
      apply integral_mono_ae hi' hj'
      have h : ∀ᵐ z ∂cutoffLaw.prod (P.law i), 0 ≤ z.2 :=
        measurePreserving_snd.quasiMeasurePreserving.ae (P.nonnegative i)
      filter_upwards [h] with z hz
      change retain a z ≤ z.2
      unfold retain
      split <;> simp [hz]
    _ = _ := by simpa only [probReal_univ,one_smul,id_eq] using
      integral_fun_snd (μ := cutoffLaw) (ν := P.law i) id



/-- The only sacrifice from the cutoff is on paths where all real offers
are at most twice the cutoff. The proof compares the distribution functions
and does not need an explicit finite-product coupling. -/
theorem censor_maximum_difference (hB : ∀ i, ∀ᵐ y ∂P.law i, y ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ P.expectedMaximum - (censored P a).expectedMaximum ∧
    P.expectedMaximum - (censored P a).expectedMaximum ≤
      2*a*poissonCDF (censored P a) (2*a) := by
  let Y := censored P a
  let G := poissonCDF Y (2*a)
  have hG : 0 ≤ G := (poissonCDF_unit Y _).1
  have he (Z : Instance n) (hb : ∀ i, ∀ᵐ y ∂Z.law i, y ≤ 1) :
      Z.expectedMaximum = ∫ t in Ioc (0:ℝ) 1, 1-∏ i,(1-tail Z t i) := by
    rw [FreeOrder.Lower.maximum_integral_on_bounded Z zero_le_one hb,
      integral_Ioc_eq_integral_Ioo]
    simp_rw [maximum_cdf_product]
  rw [he P hB,he Y (censored_bounded P a hB),
    ← integral_sub (actual_integrable P) (actual_integrable Y)]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change 0 ≤ (1-∏ i,(1-tail P t i)) - (1-∏ i,(1-tail Y t i))
    apply sub_nonneg.mpr
    apply sub_le_sub_left
    exact Finset.prod_le_prod (fun i _ ↦ sub_nonneg.mpr measureReal_le_one)
      (fun i _ ↦ sub_le_sub_left (censored_tail_le P a ht.1.le i) _)
  · let g := (Ioc (0:ℝ) (2*a)).indicator (fun _ ↦ G)
    have hgi : IntegrableOn g (Ioc (0:ℝ) 1) := (integrable_const G).indicator measurableSet_Ioc
    refine le_trans (b := ∫ t in Ioc (0:ℝ) 1, g t) ?_ ?_
    · apply setIntegral_mono_on ((actual_integrable P).sub (actual_integrable Y)) hgi measurableSet_Ioc
      intro t ht
      change (1-∏ i,(1-tail P t i)) - (1-∏ i,(1-tail Y t i)) ≤ g t
      by_cases hl : t ≤ 2*a
      · have hmono : (∏ i, (1-tail Y t i)) ≤ ∏ i, (1-tail Y (2*a) i) :=
          Finset.prod_le_prod (fun _ _ ↦ sub_nonneg.mpr measureReal_le_one)
            (fun i _ ↦ sub_le_sub_left
              (measureReal_mono (μ := Y.law i) (Ioi_subset_Ioi hl)) _)
        have hb : (∏ i, (1-tail Y (2*a) i)) ≤ G :=
          sub_nonneg.mp (poisson_product Finset.univ (tail Y (2*a))
            (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)).1
        have hprod : 0 ≤ ∏ i, (1-tail P t i) :=
          Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr measureReal_le_one
        have hg : g t = G := indicator_of_mem
          (show t ∈ Ioc (0:ℝ) (2*a) from ⟨ht.1,hl⟩) _
        rw [hg]
        linarith only [hmono,hb,hprod]
      · have hg : g t = 0 := indicator_of_notMem
          (show t ∉ Ioc (0:ℝ) (2*a) from fun hh ↦ hl hh.2) _
        have htail : tail Y t = tail P t := funext
          (fun i ↦ censored_tail_above P ha (le_of_not_ge hl) i)
        rw [htail,hg,sub_self]
    · unfold g
      rw [integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
        smul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hG
      refine le_trans (measureReal_mono inter_subset_left (by rw [Real.volume_Ioc]; finiteness)) ?_
      rw [Real.volume_real_Ioc_of_le (by positivity : (0:ℝ) ≤ 2*a),sub_zero]

/-- Combining the true deletion loss with the high and low Poisson
comparisons. The near-zero estimate is isolated as a hypothesis on G. -/
theorem censor_and_pool (hB : ∀ i, ∀ᵐ y ∂P.law i, y ≤ 1)
    {a a₀ d K F : ℝ} (ha : 0 ≤ a) (ha₀ : 0 < a₀) (haa : 2*a ≤ a₀) (ha₁ : a₀ ≤ 1)
    (hd : 0 ≤ d) (hdm : ∀ i, moment P i ≤ d) (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hG : ∀ x ∈ Icc 0 a₀, poissonCDF (censored P a) x ≤ K*(x+Real.sqrt F)) :
    let Y := censored P a
    P.expectedMaximum - poissonMaximum Y ≤
      2*a*(K*(2*a+Real.sqrt F)) + F/4 + (K+4*K^2)*cappedMass Y a₀ +
      ((∫ x in Icc a₀ 1, poissonCDF Y x * (∑ i, (tail Y x i)^2)/2) +
      d/(2*a₀^3) * squareMass P) := by
  let Y := censored P a
  have hY := censored_bounded P a hB
  have hdom (i : Fin n) := moment_censored_le P a i hB
  have hmax := (censor_maximum_difference P hB ha).2.trans
    (mul_le_mul_of_nonneg_left (hG _ ⟨by positivity,haa⟩) (by positivity))
  have hpool := prophet_difference_split Y hY ha₀ ha₁ hd
    (fun i ↦ (hdom i).trans (hdm i)) hK hF (fun x hx ↦ hG x ⟨hx.1.le,hx.2⟩)
  have hQ : squareMass Y ≤ squareMass P := by
    apply Finset.sum_le_sum
    intro i _
    have hn : 0 ≤ moment Y i :=
      (cappedMoment_nonneg Y zero_le_one i).trans_eq (cappedMoment_one Y hY i)
    exact pow_le_pow_left₀ hn (hdom i) 2
  have hR := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ d/(2*a₀^3))
  change P.expectedMaximum - Y.expectedMaximum ≤ _ at hmax
  dsimp only
  change P.expectedMaximum - poissonMaximum Y ≤
    2*a*(K*(2*a+Real.sqrt F)) + F/4 + (K+4*K^2)*cappedMass Y a₀ +
    ((∫ x in Icc a₀ 1, poissonCDF Y x * (∑ i, (tail Y x i)^2)/2) +
      d/(2*a₀^3) * squareMass P)
  linarith only [hmax,hpool,hR]

end FreeOrder.Upper.Pooling
