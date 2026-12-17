import FreeOrder.Upper.ProfileHazard

/-! Continuity of all integrals in the unelevated one-row comparison.
The common positive prefix permits a single dominating function for
all nearby normalized profiles and scales. -/
noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology
namespace FreeOrder.Upper.Pooling
variable {η b t : ℝ} {p : ProfileSpace}

abbrev ProfileScale := ProfileSpace × ℝ

def observed (z : ProfileScale) := weightedProfile z.1.val z.2
def integratedTail (z : ProfileScale) := profileHazard z.1.val z.2

lemma observed_time (z : ProfileScale) (hz : 0 < z.2) (hη : 0 < η) :
    ContinuousOn (observed z) (Icc η 1) :=
  reference_survival_continuous.continuousOn.mul
    (z.1.continuous.comp (reference_path_continuous _).continuousOn
      (fun _ h => reference_value_pos hz (hη.trans_le h.1)))

lemma observed_level (z : ProfileScale) (hz : 0 < z.2) (ht : t ∈ Ioc (0:ℝ) 1) :
    ContinuousAt (fun w => observed w t) z := by
  let x := fun w : ProfileScale => referencePath w.2 t
  have hx : Continuous x := by
    have h : x = fun w : ProfileScale =>
        w.2 * FreeOrder.Lower.HillKertz.coordinate Cert.IID.Scalar.fraction (DualClock.Z t) :=
      funext fun _ => reference_coordinate _ (Ioc_subset_Icc_self ht)
    rw [h]
    exact continuous_snd.mul continuous_const
  have he := z.1.eval_continuous (reference_value_pos hz ht.1)
  have ht' : ContinuousAt (fun w : ProfileScale => w.1.val (x w)) z :=
    he.tendsto.comp ((continuousAt_fst (p:=z)).tendsto.prodMk_nhds hx.continuousAt)
  exact continuousAt_const.mul ht'

lemma observed_bound (z : ProfileScale) (t : ℝ) : |observed z t| ≤ 2 := by
  unfold observed weightedProfile
  rw [abs_of_nonneg (mul_nonneg (reference_survival_positive t).le (z.1.range _).1)]
  exact (mul_le_of_le_one_right (reference_survival_positive _).le (z.1.range _).2).trans
    (reference_range _).2

lemma tail_on_interval (z : ProfileScale) (hz : b ≤ z.2) (hb : 0 < b)
    (hη : 0 < η) (ht : t ∈ Icc η 1) :
    |profileTail z.1.val (referencePath z.2 t)| ≤ 2/(b/2*η) := by
  have hu := reference_value_pos (hb.trans_le hz) (hη.trans_le ht.1)
  have hl := (mul_le_mul (div_le_div_of_nonneg_right hz (by norm_num : (0:ℝ) ≤ 2))
    ht.1 hη.le (half_pos (hb.trans_le hz)).le).trans
      (scaled_reference_lower (hb.trans_le hz) (hη.le.trans ht.1))
  obtain ⟨h₁,h₂⟩ := z.1.tail_bounds hu
  rw [abs_of_nonneg h₁]
  exact h₂.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hl)

lemma integrated_time (z : ProfileScale) (hz : 0 < z.2) (hη : η ∈ Ioc (0:ℝ) 1) :
    ContinuousOn (integratedTail z) (Icc η 1) := by
  let f := fun t => profileTail z.1.val (referencePath z.2 t)
  have hi : IntegrableOn f (uIcc η 1) := by
    rw [uIcc_of_le hη.2]
    apply Integrable.of_bound (((measurable_deriv z.1.val).neg).comp
      (reference_path_continuous _).measurable).aestronglyMeasurable (2/(z.2/2*η))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    exact tail_on_interval z le_rfl hz hη.1 ht
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le hη.2] at hc
  apply hc.congr
  intro t ht
  dsimp only [integratedTail,profileHazard]
  rw [intervalIntegral.integral_of_le ht.2,integral_Icc_eq_integral_Ioc]

lemma integrated_bound (z : ProfileScale) (hz : b ≤ z.2) (hb : 0 < b)
    (hη : 0 < η) (ht : t ∈ Icc η 1) : |integratedTail z t| ≤ 2/(b/2*η) := by
  rw [integratedTail,profileHazard,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C:=2/(b/2*η)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_).trans ?_
  · intro u hu
    rw [Real.norm_eq_abs]
    exact tail_on_interval z hz hb hη ⟨ht.1.trans hu.1,hu.2⟩
  rw [Real.volume_real_Icc]
  exact mul_le_of_le_one_right (by positivity)
    (max_le (sub_le_self _ (hη.le.trans ht.1)) zero_le_one)

structure RegularPrefix (η : ℝ) (F : ProfileScale → ℝ → ℝ) : Prop where
  time : ∀ z, 0 < z.2 → ContinuousOn (F z) (Icc η 1)
  level : ∀ z, 0 < z.2 → ∀ t ∈ Icc η 1, ContinuousAt (fun w => F w t) z
  bounded : ∀ b > 0, ∃ K ≥ (0:ℝ), ∀ z, b ≤ z.2 → ∀ t ∈ Icc η 1, |F z t| ≤ K

namespace RegularPrefix
variable {F G : ProfileScale → ℝ → ℝ}

theorem const {f : ℝ → ℝ} (hf : Continuous f) : RegularPrefix η (fun _ => f) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc η (1:ℝ)) hf.continuousOn
  exact ⟨fun _ _ => hf.continuousOn,fun _ _ _ _ => continuousAt_const,
    fun _ _ => ⟨max K 0, le_max_right _ _,fun _ _ t ht =>
      (Real.norm_eq_abs _).symm.trans_le ((hK t ht).trans (le_max_left _ _))⟩⟩

theorem prod (hF : RegularPrefix η F) (hG : RegularPrefix η G) :
    RegularPrefix η (fun z t => F z t * G z t) := by
  refine ⟨fun z hz => (hF.time z hz).mul (hG.time z hz),
    fun z hz t ht => (hF.level z hz t ht).mul (hG.level z hz t ht),?_⟩
  intro b hb
  obtain ⟨K,hK,h₁⟩ := hF.bounded b hb
  obtain ⟨L,hL,h₂⟩ := hG.bounded b hb
  refine ⟨K*L,mul_nonneg hK hL,?_⟩
  intro z hz t ht
  rw [abs_mul]
  exact mul_le_mul (h₁ z hz t ht) (h₂ z hz t ht) (abs_nonneg _) hK

theorem integral (hF : RegularPrefix η F) {z : ProfileScale} (hz : 0 < z.2) :
    ContinuousAt (fun w => ∫ t in Icc η 1, F w t) z := by
  obtain ⟨K,_,hK⟩ := hF.bounded (z.2/2) (half_pos hz)
  apply continuousAt_of_dominated (bound:=fun _ => K)
  · filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hz)] with w hw
    exact (hF.time w hw).aestronglyMeasurable measurableSet_Icc
  · filter_upwards [continuousAt_snd.eventually (lt_mem_nhds (half_lt_self hz))] with w hw
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    exact hK w hw.le t ht
  · exact integrable_const _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hF.level z hz t ht

theorem observe (hη : 0 < η) : RegularPrefix η observed :=
  ⟨fun z hz => observed_time z hz hη,
    fun z hz _ ht => observed_level z hz ⟨hη.trans_le ht.1,ht.2⟩,
    fun _ _ => ⟨2,by norm_num,fun z _ t _ => observed_bound z t⟩⟩

theorem hazard (hη : η ∈ Ioc (0:ℝ) 1) : RegularPrefix η integratedTail :=
  ⟨fun z hz => integrated_time z hz hη,
    fun z hz _ ht => hazard_continuous_at z.1 hz ⟨hη.1.trans_le ht.1,ht.2⟩,
    fun b hb => ⟨2/(b/2*η),by have := hη.1; positivity,fun z hz _ ht =>
      integrated_bound z hz hb hη.1 ht⟩⟩

end RegularPrefix
end FreeOrder.Upper.Pooling
end
