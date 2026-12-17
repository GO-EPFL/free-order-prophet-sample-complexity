import FreeOrder.Upper.EntropyCDF

/-! A deterministic transfer of the high pooling cost to the reference
curve. The estimate is in integral distance and therefore uniform in
the location of atoms of the individual laws. -/
noncomputable section
open Set Filter MeasureTheory
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock FreeOrder.Lower.HillKertz
local notation "C₀" => Cert.IID.Scalar.fraction
variable {N v : ℝ → ℝ} {b b₀ B δ x y ε : ℝ}

lemma scale_cdf_lipschitz (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |refCDF b x - refCDF b y| ≤ 2/b * |x-y| := by
  have hm : Monotone (refCDF b) := fun _ _ h =>
    (curve fraction_pos fraction_lt).mono (div_le_div_of_nonneg_right h hb.le)
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hm h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact scale_cdf_step hb hy h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hm h)),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  exact scale_cdf_step hb hx h

lemma path_cdf_close (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hb : 0 < b) (hv : Continuous v) (h0 : v 0 = 0)
    (he : ∀ u, elapsedTime (comparisonRate N b) (v u) = u)
    (hclose : ∀ t ∈ Icc (0:ℝ) 1, |v t - referencePath b t| ≤ ε)
    (hx : 0 ≤ x) :
    |path (comparisonRate N b) x - refCDF b x| ≤ 2/b * ε := by
  have hg := rate_continuous hN b
  have hp := fun t => hb.trans_le (rate_lower hn b t)
  rcases le_total x (v 1) with h|h
  · obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc zero_le_one hv.continuousOn
      (show x ∈ Icc (v 0) (v 1) from ⟨h0.trans_le hx,h⟩)
    have ht' : 0 ≤ referencePath b t :=
      (show referencePath b 0 = 0 by simp [referencePath]).symm.trans_le
        ((reference_path_strict hb).monotone ht.1)
    rw [path,he,← refCDF_path hb ht,abs_sub_comm]
    exact (scale_cdf_lipschitz hb hx ht').trans
      (mul_le_mul_of_nonneg_left (hclose t ht) (by positivity))
  rw [path_top hg hp (he 1) h]
  have hr : refCDF b (referencePath b 1) = 1 :=
    (refCDF_path hb (right_mem_Icc.mpr zero_le_one)).trans Z_one
  have hv₀ : 0 ≤ v 1 := by
    have hmono := clock_strict hg hp
    exact hmono.le_iff_le.mp (by rw [clock_zero,he]; exact zero_le_one)
  have hq : refCDF b (v 1) ≤ refCDF b x :=
    (curve fraction_pos fraction_lt).mono (div_le_div_of_nonneg_right h hb.le)
  have hx' : refCDF b x ≤ 1 := ((curve fraction_pos fraction_lt).range _).2
  rw [abs_of_nonneg (sub_nonneg.mpr hx')]
  refine (sub_le_sub_left hq _).trans ?_
  nth_rw 1 [← hr]
  refine (le_abs_self _).trans ?_
  rw [abs_sub_comm]
  exact (scale_cdf_lipschitz hb hv₀ (reference_value_pos hb zero_lt_one).le).trans
    (mul_le_mul_of_nonneg_left (hclose 1 (right_mem_Icc.mpr zero_le_one)) (by positivity))

theorem localized_cdf_error (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Measurable N) (hb : 0 < b) (hv : Continuous v) (h0 : v 0 = 0)
    (he : ∀ u, elapsedTime (comparisonRate N b) (v u) = u)
    (hclose : ∀ t ∈ Icc (0:ℝ) 1, |v t - referencePath b t| ≤ ε)
    (hδ : 0 < δ) :
    (∫ x in Ioc (0:ℝ) 1, |Real.exp (-N x) - refCDF b x|) ≤
      δ + 2/b * ε + surplus N b (v 1)/C₀/δ := by
  let g := comparisonRate N b
  let d := fun x => divergence (path g x) (Real.exp (-N x))
  obtain ⟨hi,hgap⟩ := extended_gap hN hn hm hb (he 1)
  have hn' : ∀ x, 0 ≤ d x := fun x =>
    divergence_nonneg (Z_range _).1 (Real.exp_pos _)
  have hu := setIntegral_mono_set (s:=Ioc 0 1) hi (Filter.Eventually.of_forall hn')
    (Filter.Eventually.of_forall fun _ hx => hx.1)
  have htr : IntegrableOn d (Ioc 0 1) := hi.mono_set Ioc_subset_Ioi_self
  have hconst := integrable_const (μ:=volume.restrict (Ioc (0:ℝ) 1)) (δ + 2/b * ε)
  calc
    _ ≤ ∫ x in Ioc (0:ℝ) 1, δ + 2/b*ε + d x/δ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hconst.add (htr.div_const _))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have h₁ := path_cdf_close hN hn hb hv h0 he hclose hx.1.le
      have h₂ := cdf_scalar (Z_range (elapsedTime g x))
        (show Real.exp (-N x) ∈ Ioc (0:ℝ) 1 from ⟨Real.exp_pos _,
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hn x))⟩) hδ
      change |path g x - Real.exp (-N x)| ≤ δ+d x/δ at h₂
      rw [abs_sub_comm] at h₂
      change |Real.exp (-N x) - refCDF b x| ≤ δ + 2/b*ε + d x/δ
      exact (abs_sub_le _ (path g x) _).trans ((add_le_add h₂ h₁).trans_eq (by ring))
    _ ≤ _ := by
      rw [integral_add hconst (htr.div_const _),integral_div,setIntegral_const,
        Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,one_smul]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (hu.trans_eq hgap) hδ.le)

theorem cdf_near_equality (hb₀ : 0 < b₀) (hB : 0 < B) (hε : 0 < ε) :
    ∃ τ > 0, ∀ (N v : ℝ → ℝ) (b : ℝ), IntegrableOn N (Ioi 0) → (∀ u, 0 ≤ N u) →
      Measurable N → (∀ u > 1, N u = 0) → b₀ ≤ b → Continuous v → v 0 = 0 →
      (∀ u, HasDerivAt v (comparisonRate N b (v u)) u) →
      (∀ u, elapsedTime (comparisonRate N b) (v u) = u) →
      b + (∫ u in Ioi 0, N u) ≤ B → surplus N b (v 1) ≤ τ →
      (∫ x in Ioc (0:ℝ) 1, |Real.exp (-N x) - refCDF b x|) ≤ ε := by
  obtain ⟨τ,hτ,h⟩ := near_equality hb₀ hB (show 0 < ε*b₀/8 by positivity)
    (right_mem_Ioc.mpr zero_lt_one)
  have hp := fraction_pos
  refine ⟨min τ (ε/4*(ε/4)*C₀),by positivity,?_⟩
  intro N v b hN hn hm hs hb hv h0 hd he hmass hF
  have hc := (h N v b hN hn hm hs hb hv h0 hd he hmass (hF.trans (min_le_left _ _))).1
  have ht (t : ℝ) (h' : t ∈ Icc (0:ℝ) 1) : |v t - referencePath b t| ≤ ε*b₀/8 := by
    rw [reference_coordinate b h']
    exact hc _ h'
  have hb' := hb₀.trans_le hb
  have hu : 2/b * (ε*b₀/8) ≤ ε/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hb']
    linarith only [mul_le_mul_of_nonneg_left hb hε.le]
  have hg : surplus N b (v 1)/C₀/(ε/4) ≤ ε/4 := by
    rw [div_le_iff₀ (by positivity : 0 < ε/4),div_le_iff₀ hp]
    exact hF.trans (min_le_right _ _)
  refine (localized_cdf_error hN hn hm hb' hv h0 he ht
    (by positivity : 0 < ε/4)).trans ?_
  linarith only [hu,hg,hε]

end FreeOrder.Upper.Pooling
end
