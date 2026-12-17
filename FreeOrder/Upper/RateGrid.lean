import FreeOrder.Upper.BandMass

/-! Deterministic control of the duration error on a mesh. A ratio of
survival factors avoids differentiating the marginal tails at atoms. -/
noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper.Pooling
variable {N : ℝ → ℝ} {b c l r t x y h : ℝ}

def pilotDuration (N : ℝ → ℝ) (b : ℝ) :=
  ∫ u in Icc (0:ℝ) 1, flowSurvival N (threshold N b) u

def durationConstant (N : ℝ → ℝ) (l : ℝ) := 2*(1+N 0)/l

lemma rate_increment (hN : IntegrableOn N (Ioi 0)) (hm : Antitone N)
    (b : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    comparisonRate N b x - comparisonRate N b y ≤ N 0 * (y-x) := by
  rw [rate_difference hN _ hx hxy]
  have h := setIntegral_mono_on
    (hN.mono_set (show Ioc x y ⊆ Ioi 0 from fun _ h => hx.trans_lt h.1))
    (integrable_const (N 0)) measurableSet_Ioc (fun _ ht => hm (hx.trans ht.1.le))
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hxy),smul_eq_mul,mul_comm] at h
  exact h

lemma rate_Lipschitz (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t) (hm : Antitone N)
    (b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |comparisonRate N b x - comparisonRate N b y| ≤ N 0 * |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (rate_antitone hN hn b h)),
      abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact rate_increment hN hm b hx h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (rate_antitone hN hn b h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact rate_increment hN hm b hy h

lemma rate_varies (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t) (hm : Antitone N)
    (hb : 0 < b) (hc : 0 < c) (ht : t ∈ Icc (0:ℝ) 1) :
    |comparisonRate N b (threshold N b t) - comparisonRate N c (threshold N c t)| ≤
      (1+N 0)*|b-c| := by
  have hv (s : ℝ) (hs : 0 < s) : 0 ≤ threshold N s t := by
    obtain ⟨_,hm',h0,_⟩ := threshold_flow hN hn hs
    exact h0.symm.trans_le (hm'.monotone ht.1)
  have h₁ := (rate_Lipschitz hN hn hm b (hv b hb) (hv c hc)).trans
    (mul_le_mul_of_nonneg_left ((threshold_lipschitz hN hn hb hc ht).trans
      (mul_le_of_le_one_right (abs_nonneg _) ht.2)) (hn 0))
  have h₂ : |comparisonRate N b (threshold N c t) - comparisonRate N c (threshold N c t)| =
      |b-c| := by rw [comparisonRate,comparisonRate,add_sub_add_right_eq_sub]
  exact (abs_sub_le _ (comparisonRate N b (threshold N c t)) _).trans
    ((add_le_add h₁ h₂.le).trans_eq (by ring))

lemma ratio_distance {A B C D e : ℝ} (hl : 0 < l) (hb : l ≤ B)
    (hD : 0 < D) (hC : C ∈ Icc 0 D) (h₁ : |A-C| ≤ e) (h₂ : |B-D| ≤ e) :
    |A/B-C/D| ≤ 2*e/l := by
  have hp := hl.trans_le hb
  have he := (abs_nonneg _).trans h₁
  have hq := (div_le_one hD).mpr hC.2
  have hq' := div_nonneg hC.1 hD.le
  have h₃ : |(B-D)*(C/D)| ≤ e := by
    rw [abs_mul,abs_of_nonneg hq']
    exact (mul_le_of_le_one_right (abs_nonneg _) hq).trans h₂
  rw [show A/B-C/D = ((A-C)-(B-D)*(C/D))/B by field_simp; ring,
    abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans
    ((add_le_add h₁ h₃).trans_eq (two_mul _).symm)) hp.le).trans
    (div_le_div_of_nonneg_left (by positivity) hl hb)

theorem duration_Lipschitz (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (hl : 0 < l) (hb : l ≤ b) (hc : l ≤ c) :
    |pilotDuration N b - pilotDuration N c| ≤ durationConstant N l * |b-c| := by
  let f := fun s u => comparisonRate N s (threshold N s 1) /
    comparisonRate N s (threshold N s u)
  have hi (s : ℝ) (hs : l ≤ s) : Continuous (f s) ∧
      pilotDuration N s = ∫ u in Icc (0:ℝ) 1, f s u := by
    have hp := hl.trans_le hs
    obtain ⟨hv,_,hz,_,hd⟩ := threshold_flow hN hn hp
    refine ⟨continuous_const.div ((rate_continuous hN s).comp hv)
      (fun u => (hp.trans_le (rate_lower hn s _)).ne'),?_⟩
    exact setIntegral_congr_fun measurableSet_Icc (fun _ hu =>
      survival_identity hN hn hm hp hv hz hd hu)
  obtain ⟨hbi,he⟩ := hi b hb
  obtain ⟨hci,hf⟩ := hi c hc
  rw [he,hf,← integral_sub hbi.integrableOn_Icc hci.integrableOn_Icc,← Real.norm_eq_abs]
  let K := durationConstant N l * |b-c|
  have hval : (∫ _ in Icc (0:ℝ) 1, K) = K := by
    rw [setIntegral_const,Real.volume_real_Icc]; norm_num
  refine le_trans (norm_integral_le_of_norm_le (integrable_const K) ?_) hval.le
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [Real.norm_eq_abs]
  have hp := hl.trans_le hb
  have hq := hl.trans_le hc
  have hct := (threshold_flow hN hn hq).2.1.monotone hu.2
  have hs := ratio_distance hl (hb.trans (rate_lower hn b _))
    (hq.trans_le (rate_lower hn c _))
    ⟨(hq.trans_le (rate_lower hn c _)).le,rate_antitone hN hn c hct⟩
    (rate_varies hN hn hm hp hq (right_mem_Icc.mpr zero_le_one))
    (rate_varies hN hn hm hp hq hu)
  exact hs.trans_eq (by unfold K durationConstant; ring)


lemma secant_error (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t) (hm : Antitone N)
    (hl : 0 < l) (hx : l ≤ x) (hxy : x < y) (ht : t ∈ Icc x y) :
    |pilotDuration N t - Cert.IID.Scalar.fraction -
      (objective N y - objective N x)/(y-x)| ≤ durationConstant N l*(y-x) := by
  have hpos (s : ℝ) (hs : s ∈ Icc x y) : 0 < s := hl.trans_le (hx.trans hs.1)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (objective N)
    (fun u => pilotDuration N u-Cert.IID.Scalar.fraction) hxy
    (objective_continuous hN hn hpos)
    (fun _ h => duration_derivative hN hn hm (hpos _ (Ioo_subset_Icc_self h)))
  rw [← he,sub_sub_sub_cancel_right]
  have hK : 0 ≤ durationConstant N l := by
    unfold durationConstant
    have hN₀ := hn 0
    positivity
  exact (duration_Lipschitz hN hn hm hl (hx.trans ht.1) (hx.trans hu.1.le)).trans
    (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
      ⟨sub_le_sub ht.2 hu.1.le,sub_le_sub hu.2.le ht.1⟩) hK)

/-- A comparison to the right neighbor is enough for the one-sided
duration estimate needed at the lower endpoint. -/
theorem grid_right (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t) (hm : Antitone N)
    (hl : 0 < l) (hb : l ≤ b) (hh : 0 < h) (f : ℝ → ℝ)
    (h₀ : |f b - objective N b| ≤ h^2)
    (h₁ : |f (b+h) - objective N (b+h)| ≤ h^2)
    (hopt : f b ≤ f (b+h)) :
    Cert.IID.Scalar.fraction - pilotDuration N b ≤ (2+durationConstant N l)*h := by
  have hlt := lt_add_of_pos_right b hh
  have he := secant_error hN hn hm hl hb hlt (left_mem_Icc.mpr hlt.le)
  rw [add_sub_cancel_left] at he
  have hs : -2*h ≤ (objective N (b+h) - objective N b)/h := by
    rw [le_div_iff₀ hh]
    linarith only [hopt,(abs_le.mp h₀).1,(abs_le.mp h₁).2]
  linarith only [hs,(abs_le.mp he).1]

theorem grid_interior (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t) (hm : Antitone N)
    (hl : 0 < l) (hb : l ≤ b-h) (hh : 0 < h) (f : ℝ → ℝ)
    (h₀ : |f b - objective N b| ≤ h^2)
    (h₁ : |f (b+h) - objective N (b+h)| ≤ h^2)
    (h₂ : |f (b-h) - objective N (b-h)| ≤ h^2)
    (hopt : f b ≤ f (b+h)) (hopt' : f b ≤ f (b-h)) :
    |pilotDuration N b - Cert.IID.Scalar.fraction| ≤ (2+durationConstant N l)*h := by
  have hlt := sub_lt_self b hh
  have he := secant_error hN hn hm hl hb hlt (right_mem_Icc.mpr hlt.le)
  rw [sub_sub_cancel] at he
  have hs : (objective N b - objective N (b-h))/h ≤ 2*h := by
    rw [div_le_iff₀ hh]
    linarith only [hopt',(abs_le.mp h₀).1,(abs_le.mp h₂).2]
  exact abs_sub_le_iff.mpr ⟨by linarith only [hs,(abs_le.mp he).2],
    grid_right hN hn hm hl (hb.trans hlt.le) hh f h₀ h₁ hopt⟩

theorem empirical_grid_duration {n k : ℕ} [NeZero k] (y : FreeOrder.Model.Reservoir n k)
    (a : ℝ) (hl : 0 < l) (hb : l ≤ b-h) (hh : 0 < h)
    (hmesh : h ≤ 1/(((n:ℝ)+1)*k^2)) (f : ℝ → ℝ)
    (h₀ : |f b - objective (empiricalTail y a) b| ≤ h^2)
    (h₁ : |f (b+h) - objective (empiricalTail y a) (b+h)| ≤ h^2)
    (h₂ : |f (b-h) - objective (empiricalTail y a) (b-h)| ≤ h^2)
    (hopt : f b ≤ f (b+h)) (hopt' : f b ≤ f (b-h)) :
    |pilotDuration (empiricalTail y a) b - Cert.IID.Scalar.fraction| ≤
      (2+2/l)/k^2 := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have hu : pilotTail y 0 ≤ n := by
    unfold pilotTail FreeOrder.Statistics.estimatedTail FreeOrder.Statistics.empiricalBlockAverage
    have hs := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin k) _ =>
      (FreeOrder.Statistics.countAbove_range 0 (fun i => y i j)).2)
    apply (inv_mul_le_iff₀ hk).mpr
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    exact hs
  have hp := (censor_dom (pilot_nonneg y) (pilot_antitone y) a 0).trans hu
  have hcoef : 2+durationConstant (empiricalTail y a) l ≤ (2+2/l)*((n:ℝ)+1) := by
    unfold durationConstant empiricalTail
    have hh' := div_le_div_of_nonneg_right hp hl.le
    simp only [div_eq_mul_inv] at hh' ⊢
    linarith only [hh',Nat.cast_nonneg (α:=ℝ) n]
  refine (grid_interior (empirical_integrable y a) (empirical_nonneg y a)
    (empirical_antitone y a) hl hb hh f h₀ h₁ h₂ hopt hopt').trans ?_
  refine (mul_le_mul hcoef hmesh hh.le (by positivity)).trans_eq ?_
  field_simp

end FreeOrder.Upper.Pooling
end
