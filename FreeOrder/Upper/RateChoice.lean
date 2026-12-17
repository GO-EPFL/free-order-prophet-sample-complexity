import FreeOrder.Upper.DurationValue

/-! For a small Poisson maximum the upper endpoint cannot minimize
the empirical objective. A fixed trial threshold suffices to prove this. -/
noncomputable section
open Set MeasureTheory
namespace FreeOrder.Upper.Pooling
variable {N : ℝ → ℝ} {b l x : ℝ}

theorem trial_bound (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hb : 0 < b) (hx : 0 ≤ x) :
    threshold N b 1 ≤ x + comparisonRate N b x := by
  let v := threshold N b
  let g := comparisonRate N b
  obtain ⟨hv,_,h0,he,hd⟩ := threshold_flow hN hn hb
  have hp (u : ℝ) : 0 < g u := hb.trans_le (rate_lower hn b _)
  rcases le_total (v 1) x with h|h
  · exact h.trans (le_add_of_nonneg_right (hp _).le)
  have he' : 0 ≤ elapsedTime g x :=
    (DualClock.clock_zero g).symm.trans_le
      ((DualClock.clock_strict (rate_continuous hN b) hp).monotone hx)
  rcases h.eq_or_lt with h|h
  · exact h.ge.trans (le_add_of_nonneg_right (hp _).le)
  obtain ⟨t,ht,hs⟩ := exists_hasDerivAt_eq_slope (elapsedTime g) (fun t => 1/g t)
    h (DualClock.clock_continuous (rate_continuous hN b) hp).continuousOn
    (fun t _ => elapsed_derivative (rate_continuous hN b) hp t)
  have hlow := (one_div_le_one_div_of_le (hp _) (rate_antitone hN hn b ht.1.le)).trans_eq hs
  have haux := (le_div_iff₀ (sub_pos.mpr h)).mp hlow
  rw [one_div,inv_mul_eq_div,show elapsedTime g (v 1) = 1 from he _] at haux
  have hu := (div_le_one (hp x)).mp (haux.trans (sub_le_self _ he'))
  exact sub_le_iff_le_add'.mp hu

lemma intensity_at_trial (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Antitone N) (hM : poissonValue N ≤ 1/100) :
    ∀ t ≥ (1/50:ℝ), N t ≤ 2 * (1-Real.exp (-N t)) := by
  let q := fun t => 1-Real.exp (-N t)
  have hi := max_integrable hN hn hm.measurable
  have hl : q (1/50) * volume.real (Ioc (0:ℝ) (1/50)) ≤ poissonValue N := by
    refine (setIntegral_ge_of_const_le_real measurableSet_Ioc
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (fun t ht => sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (hm ht.2))) _)
      (hi.mono_set Ioc_subset_Ioi_self)).trans ?_
    exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun t =>
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hn t))))
      (Filter.Eventually.of_forall fun _ h => h.1)
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1/50)] at hl
  intro t ht
  have he := Real.exp_le_exp.mpr (neg_le_neg (hm ht))
  have hhalf : 1/2 ≤ Real.exp (-N t) := by unfold q at hl; linarith only [he,hl,hM]
  have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (N t)) (Real.exp_pos (-N t)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hhalf (hn t)]

theorem threshold_small (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Antitone N) (hM : poissonValue N ≤ 1/100) (hb : 0 < b) :
    threshold N b 1 ≤ b + 1/25 := by
  have h := trial_bound hN hn hb (by norm_num : (0:ℝ) ≤ 1/50)
  rw [comparisonRate,max_eq_right (by norm_num : (0:ℝ) ≤ 1/50)] at h
  have hi := max_integrable hN hn hm.measurable
  have hs := Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1/50)
  have hu : (∫ t in Ioi (1/50:ℝ), N t) ≤ 2 * poissonValue N := by
    refine (setIntegral_mono_on (hN.mono_set hs) ((hi.mono_set hs).const_mul 2)
      measurableSet_Ioi (fun t ht => intensity_at_trial hN hn hm hM t (le_of_lt ht))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
      (Filter.Eventually.of_forall fun t => sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hn t))))
      (Filter.Eventually.of_forall fun _ ht => hs ht)) (by norm_num)
  linarith only [h,hu,hM]

theorem rate_not_upper (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Antitone N) (hM : poissonValue N ≤ 1/100) (hl : 0 < l) (hl' : l ≤ 1/100) :
    optimalRate N l (1/4) < 1/4 := by
  have hlr : l ≤ 1/4 := by linarith
  obtain ⟨hmem,heq,hmin,_⟩ := minimizing_rate hN hn hl hlr
  refine lt_of_le_of_ne hmem.2 ?_
  intro he
  rw [he] at heq
  have hu := heq.trans_le (hmin l (left_mem_Icc.mpr hlr))
  have hlb : (1:ℝ)/4 ≤ threshold N (1/4) 1 := by
    obtain ⟨hv,_,h0,_,hd⟩ := threshold_flow hN hn (by norm_num : (0:ℝ) < 1/4)
    obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope (threshold N (1/4))
      (fun t => comparisonRate N (1/4) (threshold N (1/4) t)) zero_lt_one
      hv.continuousOn (fun t _ => hd t)
    rw [h0,sub_zero,sub_zero,div_one] at ht
    exact (rate_lower hn _ _).trans_eq ht
  have hC : Cert.IID.Scalar.fraction ≤ 3/4 := by linarith only [Cert.IID.Scalar.fractionBounds.2]
  unfold objective surplus at hu
  linarith only [hu,hlb,threshold_small hN hn hm hM hl,hl',
    mul_nonneg fraction_pos.le hl.le,hC]


theorem duration_choice {m B : ℝ} (hm0 : 0 < m) :
    ∃ l : ℝ, 0 < l ∧ l < 1/100 ∧
    ∀ N : ℝ → ℝ, IntegrableOn N (Ioi 0) → (∀ t, 0 ≤ N t) → Antitone N →
      (∀ t > 1, N t = 0) → (∫ t in Ioi 0, N t) ≤ B → m ≤ poissonValue N →
      poissonValue N ≤ 1/100 →
      let b := optimalRate N l (1/4)
      let T := ∫ u in Icc (0:ℝ) 1, flowSurvival N (threshold N b) u
      b ∈ Ico l (1/4) ∧ Cert.IID.Scalar.fraction ≤ T ∧
      (minimized N l (1/4) < 4*l → l < b ∧ T = Cert.IID.Scalar.fraction) := by
  obtain ⟨l,hl,hl',hfloor⟩ := small_rate_margin hm0 B
  refine ⟨l,hl,hl',?_⟩
  intro N hN hn hm hs hB hM hu
  have hlr : l ≤ 1/4 := by linarith
  have htop := rate_not_upper hN hn hm hu hl hl'.le
  obtain ⟨hmem,heq,_,_⟩ := minimizing_rate hN hn hl hlr
  obtain ⟨hT,hTe⟩ := minimum_duration hN hn hm hl hlr htop
  refine ⟨⟨hmem.1,htop⟩,hT,?_⟩
  intro hsmall
  have hleft : l < optimalRate N l (1/4) := by
    apply lt_of_le_of_ne hmem.1
    intro he
    rw [← he] at heq
    have hmin := hfloor N hN hn hm hs hB hM l (threshold N l 1) hl le_rfl
      ((threshold_flow hN hn hl).2.2.2.1 1)
    exact (not_le.mpr hsmall) (hmin.trans_eq heq)
  exact ⟨hleft,hTe hleft⟩

end FreeOrder.Upper.Pooling
end
