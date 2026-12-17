import FreeOrder.Upper.NullTail

/-! The gain from moving an inspection time pays for the high-valued
part of the pooling loss whenever the projection vanishes. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock FreeOrder.FullInfo FreeOrder.Lower.HillKertz
local notation "C₀" => Cert.IID.Scalar.fraction
variable {η b s a : ℝ} {f : ℝ → ℝ}

def meanHazard (f : ℝ → ℝ) (b η : ℝ) :=
  (∫ u in Icc η 1, profileHazard f b u)/(1-η)
def profileGain (f : ℝ → ℝ) (b η : ℝ) :=
  ∫ u in Icc η 1, weightedProfile f b u *
    (profileHazard f b u + 2/5*(profileHazard f b u-meanHazard f b η))
def profileLoss (f : ℝ → ℝ) (b a : ℝ) :=
  C₀/2 * ∫ x in Ioo a 1, refCDF b x * (profileTail f x)^2

theorem gain_proportional (hb : 0 < b) (hη : η ∈ Ioo (0:ℝ) 1)
    (hshape : ∀ u ∈ Icc η 1, f (referencePath b u) = s*(b/referenceSurvival u-b)) :
    profileGain f b η = (s^2*b) * baseGain η := by
  have hmean : meanHazard f b η = s * refMean η := by
    unfold meanHazard refMean
    rw [setIntegral_congr_fun measurableSet_Icc
      (show EqOn (profileHazard f b) (fun u => s * refHazard u) (Icc η 1)
        from fun _ hu => hazard_proportional hb hη hshape hu),integral_const_mul,mul_div_assoc]
  rw [profileGain,baseGain,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only [weightedProfile]
  rw [hshape t ht,hazard_proportional hb hη hshape ht,hmean]
  have hq := (reference_survival_positive t).ne'
  field_simp

def scaledLoss (b s x : ℝ) := refCDF b x * (s * refIntensity b x)^2

theorem full_proportional_loss (hb : 0 < b) (s : ℝ) :
    C₀/2 * (∫ x in Ioo 0 (referencePath b 1), scaledLoss b s x) =
      (s^2*b) * proportionalLoss := by
  have hv := reference_value_pos hb zero_lt_one
  have he := intervalIntegral.smul_integral_comp_mul_left
    (a:=0) (b:=coordinate C₀ 1) (scaledLoss b s) b
  rw [smul_eq_mul,mul_zero] at he
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hv.le,
    reference_coordinate b (right_mem_Icc.mpr zero_le_one),Z_one,← he,
    change_coordinate fraction_pos fraction_lt,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,proportionalLoss,← mul_assoc,← integral_const_mul,
    ← mul_assoc,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have hp := (denom_pos fraction_pos fraction_lt (Ioo_subset_Icc_self hy)).ne'
  dsimp only [scaledLoss,refCDF,refIntensity,intensity,speed,lossIntegrand]
  rw [mul_div_cancel_left₀ _ hb.ne',inverse_coordinate fraction_pos fraction_lt
    (Ioo_subset_Icc_self hy)]
  field_simp

theorem scaledLoss_integrable (hb : 0 < b) (s : ℝ) :
    IntegrableOn (scaledLoss b s) (Ioo 0 (referencePath b 1)) := by
  have hi : IntegrableOn (fun t => (curve fraction_pos fraction_lt).G t *
      (s * intensity fraction_pos fraction_lt t)^2) (Icc 0 (coordinate C₀ 1)) := by
    have hN : IntegrableOn (fun t => intensity fraction_pos fraction_lt t ^ 2)
        (Icc 0 (coordinate C₀ 1)) := by
      rw [integrableOn_congr_set_ae Ioc_ae_eq_Icc.symm]
      exact (log_moment fraction_pos fraction_lt 2 (by norm_num)).mono_set Ioc_subset_Ioi_self
    simp only [mul_pow]
    exact IntegrableOn.continuousOn_mul
      (curve fraction_pos fraction_lt).continuous.continuousOn (hN.const_mul (s^2)) isCompact_Icc
  have hχ : Continuous (fun y : ℝ => b*y) := continuous_const.mul continuous_id
  have hd (y : ℝ) (_ : y ∈ Ioo (0:ℝ) (coordinate C₀ 1)) :
      HasDerivAt (fun y => b*y) b y := by simpa using (hasDerivAt_id' y).const_mul b
  have ht := integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg (g:=scaledLoss b s)
    hχ.continuousOn hd (fun _ _ => hb.le) (endpoint_pos fraction_pos fraction_lt).le
  rw [reference_coordinate b (right_mem_Icc.mpr zero_le_one),Z_one]
  apply IntegrableOn.mono_set _ Ioo_subset_Icc_self
  rw [mul_zero] at ht
  apply ht.mp
  simp only [smul_eq_mul,scaledLoss,refCDF,refIntensity,mul_div_cancel_left₀ _ hb.ne']
  exact hi.const_mul b

theorem loss_proportional (hb : 0 < b) (hη : η ∈ Ioo (0:ℝ) 1)
    (hshape : ∀ u ∈ Icc η 1, f (referencePath b u) = s*(b/referenceSurvival u-b))
    (hm : AntitoneOn f (Ioi 0)) (hs : ∀ y ≥ 1, f y = 0)
    (ha : referencePath b η ≤ a) :
    profileLoss f b a ≤ (s^2*b)*proportionalLoss := by
  let V := referencePath b 1
  have hpos := (reference_value_pos hb hη.1).trans_le ha
  have heq : (∫ x in Ioo a 1, refCDF b x * (profileTail f x)^2) =
      ∫ x in Ioo a 1 ∩ Ioo 0 V, scaledLoss b s x := by
    rw [inter_comm,← Measure.restrict_restrict measurableSet_Ioo,← integral_indicator
      (measurableSet_Ioo (a:=(0:ℝ)) (b:=V))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (Measure.ae_ne (volume.restrict (Ioo a 1)) V)] with x hx hne
    rcases lt_or_gt_of_ne hne with h|h
    · rw [indicator_of_mem (show x ∈ Ioo 0 V from ⟨hpos.trans hx.1,h⟩),
        shape_tail hb hη hshape ⟨ha.trans_lt hx.1,h⟩]
      rfl
    · rw [indicator_of_notMem (show x ∉ Ioo 0 V from fun hy => not_lt.mpr h.le hy.2),
        shape_zero_tail hb hshape hη.2.le hm hs h]
      ring
  rw [profileLoss,heq,← full_proportional_loss hb s]
  apply mul_le_mul_of_nonneg_left _ (half_pos fraction_pos).le
  apply setIntegral_mono_set (scaledLoss_integrable hb s)
  · exact Filter.Eventually.of_forall fun x => mul_nonneg
      ((curve fraction_pos fraction_lt).range _).1 (sq_nonneg _)
  · exact Filter.Eventually.of_forall fun _ h => h.2

/-- The profile comparison is uniform over all scales b ≤ 1/4, and
includes the degenerate coefficient s=0. -/
theorem null_margin :
    ∃ η₀ > 0, ∀ η ∈ Ioo (0:ℝ) 1, η ≤ η₀ →
    ∀ b ∈ Ioc (0:ℝ) (1/4), ∀ a ≥ referencePath b η,
    ∀ f : ℝ → ℝ, ConvexOn ℝ (Ioi 0) f → ContinuousOn f (Ioi 0) →
      AntitoneOn f (Ioi 0) → (∀ x ≥ 1, f x = 0) →
      prefixGain η (weightedProfile f b) = 0 →
    ∃ s : ℝ, 0 ≤ s ∧ (∀ u ∈ Icc η 1, f (referencePath b u) = s*(b/referenceSurvival u-b)) ∧
      (1/10000:ℝ) * (s*b*C₀/(1-C₀))^2 ≤ profileGain f b η - profileLoss f b a := by
  obtain ⟨η₀,h0,hmargin⟩ := prefix_margin
  refine ⟨η₀,h0,?_⟩
  intro η hη hη₀ b hb a ha f hf hc hm hs hnull
  obtain ⟨s,hn,hshape⟩ := null_shape hb.1 hη hf hc hm hs hnull
  refine ⟨s,hn,hshape,?_⟩
  have hgain := gain_proportional hb.1 hη hshape
  have hloss := loss_proportional hb.1 hη hshape hm hs ha
  have hgap := mul_le_mul_of_nonneg_left (hmargin η ⟨hη.1.le,hη₀⟩).le
    (mul_nonneg (sq_nonneg s) hb.1.le)
  have hc₀ : C₀ ≤ 3/4 := by linarith only [Cert.IID.Scalar.fractionBounds.2]
  have hu : C₀ / (1-C₀) ≤ 3 :=
    (div_le_iff₀ (sub_pos.mpr fraction_lt)).mpr (by linarith only [hc₀])
  have hθ : s*b*C₀/(1-C₀) ≤ s*b*3 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hu (mul_nonneg hn hb.1.le)
  have hh := pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg hn hb.1.le)
    fraction_pos.le) (sub_nonneg.mpr fraction_lt.le)) hθ 2
  have hb' := mul_le_mul_of_nonneg_left hb.2 (mul_nonneg (sq_nonneg s) hb.1.le)
  linarith only [hgain,hloss,hgap,hh,hb',mul_nonneg (sq_nonneg s) hb.1.le]

end FreeOrder.Upper.Pooling
end
