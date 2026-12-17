import FreeOrder.Upper.PayRows

/-! Horizontal shifts give an error proportional to the row mean even
when the marginal puts atoms on either side of the threshold. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Pooling
variable {η b t u v d M ε a : ℝ}

lemma integral_between_translates {f g : ℝ → ℝ} (hf : Antitone f)
    (hn : ∀ u, 0 ≤ f u) (ht : t ≤ 1) (hd : 0 ≤ d)
    (hM : f (t-d) ≤ M) (hg : IntegrableOn g (Icc t 1))
    (h : ∀ u ∈ Icc t 1, f (u+d) ≤ g u ∧ g u ≤ f (u-d)) :
    |(∫ u in Icc t 1, g u) - (∫ u in Icc t 1, f u)| ≤ d*M := by
  have hi (x y : ℝ) : IntervalIntegrable f volume x y := hf.intervalIntegrable
  have hi' : IntervalIntegrable g volume t 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hg
  have h₁ : Antitone (fun u => f (u+d)) := fun _ _ hu => hf (add_le_add_left hu _)
  have h₂ : Antitone (fun u => f (u-d)) := fun _ _ hu => hf (sub_le_sub_right hu _)
  have hl := intervalIntegral.integral_mono_on ht h₁.intervalIntegrable hi' (fun u hu => (h u hu).1)
  have hu := intervalIntegral.integral_mono_on ht hi' h₂.intervalIntegrable (fun u hu => (h u hu).2)
  rw [intervalIntegral.integral_comp_add_right] at hl
  rw [intervalIntegral.integral_comp_sub_right] at hu
  have hbound (x : ℝ) (hx : t-d ≤ x) : (∫ u in x..x+d, f u) ≤ d*M := by
    have hh := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd) (hi x (x+d))
      (intervalIntegrable_const (c:=M)) (fun _ hy => (hf (hx.trans hy.1)).trans hM)
    rwa [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at hh
  have hnon (x : ℝ) : 0 ≤ ∫ u in x..x+d, f u :=
    intervalIntegral.integral_nonneg (le_add_of_nonneg_right hd) (fun _ _ => hn _)
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht,← intervalIntegral.integral_of_le ht]
  apply abs_sub_le_iff.mpr
  constructor
  · have hb := hbound (t-d) le_rfl
    have hq := hnon (1-d)
    rw [sub_add_cancel] at hb hq
    exact (sub_le_sub_right hu _).trans (by
      rw [intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _)]
      exact (sub_le_self _ hq).trans hb)
  · refine (sub_le_sub_left hl _).trans ?_
    rw [intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _)]
    exact (sub_le_self _ (hnon 1)).trans (hbound t (sub_le_self _ hd))

lemma reference_increment (hb : 0 < b) (h : u ≤ v) :
    b/2*(v-u) ≤ referencePath b v - referencePath b u := by
  rcases h.eq_or_lt with he|he
  · simp [he]
  obtain ⟨r,_,hr⟩ := exists_hasDerivAt_eq_slope (referencePath b)
    (fun t => b/referenceSurvival t) he (reference_path_continuous b).continuousOn
    (fun _ _ => reference_path_derivative _ _)
  exact (le_div_iff₀ (sub_pos.mpr he)).mp ((div_le_div_of_nonneg_left hb.le
    (reference_survival_positive _) (reference_range _).2).trans_eq hr)

variable {n : ℕ} (P : Instance n) (i : Fin n)

lemma actual_hazard (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hp : 0 < moment P i)
    (hb : 0 < b) (ht : 0 < t) :
    moment P i * profileHazard (normalizedExcess P i) b t =
      ∫ u in Icc t 1, tail P (referencePath b u) i := by
  let z := actualProfile P i hP hp
  rw [profileHazard,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (s:=Icc t 1) (z.path_smooth (reference_path_strict hb))] with u hu hd
  have hy := reference_value_pos hb (ht.trans_le hu.1)
  have he := ProfileSpace.support_unique (p:=z) hy (strict_support P i hP hp hy) (hd hy)
  change tail P (referencePath b u) i / moment P i =
    profileTail (normalizedExcess P i) (referencePath b u) at he
  rw [← he,mul_div_cancel₀ _ hp.ne']

lemma tail_markov (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hu : 0 < u) (hv : u ≤ v) :
    tail P v i ≤ moment P i / u := by
  have hi := (P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hP)) i
  have h := mul_meas_ge_le_integral_of_nonneg (f:=id) (P.nonnegative i) hi u
  rw [le_div_iff₀ hu,mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono
    (show Ioi v ⊆ {z : ℝ | u ≤ id z} from fun _ hz => hv.trans (le_of_lt hz))) hu.le).trans h

lemma reference_floor (hb : 0 < b) (hη : 0 < η) (ht : η ≤ t) (he : ε ≤ b*η/4)
    (hx : |u-referencePath b t| ≤ ε) : b*η/4 ≤ u := by
  linarith only [(abs_le.mp hx).1,he,scaled_reference_lower hb (hη.le.trans ht),
    mul_le_mul_of_nonneg_left ht hb.le]

theorem transfer_hazard (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hp : 0 < moment P i)
    (ha : 0 ≤ a) (hb : 0 < b) (hη : 0 < η) (ht : t ∈ Icc η 1)
    (hsmall : 2*a ≤ b*η/4) (he : ε ≤ b*η/4)
    {X : ℝ → ℝ} (hX : Measurable X) (hx : ∀ u ∈ Icc η 1, |X u-referencePath b u| ≤ ε) :
    |(∫ u in Icc t 1, tail (censored P a) (X u) i) -
      moment P i * profileHazard (normalizedExcess P i) b t| ≤
        (2*ε/b)*(moment P i/(b*η/4)) := by
  let d := 2*ε/b
  have he₀ := (abs_nonneg _).trans (hx t ht)
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : b/2*d = ε := by unfold d; field_simp
  have hdt : η/2 ≤ t-d := by
    have h : d ≤ η/2 := (div_le_iff₀ hb).mpr (by linarith only [he])
    linarith only [h,ht.1]
  have hlow : b*η/4 ≤ referencePath b (t-d) := by
    linarith only [scaled_reference_lower hb ((half_pos hη).le.trans hdt),
      mul_le_mul_of_nonneg_left hdt hb.le]
  have hm (Q : Instance n) : Antitone (fun z => tail Q z i) :=
    fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  have hi : IntegrableOn (fun u => tail (censored P a) (X u) i) (Icc t 1) := by
    apply Integrable.of_bound (((hm _).measurable.comp hX).aestronglyMeasurable) 1
    filter_upwards with u
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tail (censored P a) (X u) i from measureReal_nonneg)]
    exact measureReal_le_one
  rw [actual_hazard P i hP hp hb (hη.trans_le ht.1)]
  refine integral_between_translates ((hm P).comp_monotone (reference_path_strict hb).monotone)
    (fun _ => measureReal_nonneg) ht.2 hd (tail_markov P i hP (by positivity) hlow) hi ?_
  intro u hu
  have huu : u ∈ Icc η 1 := ⟨ht.1.trans hu.1,hu.2⟩
  have hh := hx u huu
  rw [censored_tail_above P ha (hsmall.trans (reference_floor hb hη huu.1 he hh))]
  constructor
  · apply hm P
    linarith only [(abs_le.mp hh).2,reference_increment hb (show u ≤ u+d by linarith only [hd]),hd']
  apply hm P
  linarith only [(abs_le.mp hh).1,reference_increment hb (sub_le_self u hd),hd']

theorem transfer_excess (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hp : 0 < moment P i)
    (ha : 0 ≤ a) (hb : 0 < b) (hη : 0 < η) (ht : η ≤ t)
    (hsmall : 2*a ≤ b*η/4) (he : ε ≤ b*η/4) (hx : |u-referencePath b t| ≤ ε) :
    |excess (censored P a) i u -
      moment P i * normalizedExcess P i (referencePath b t)| ≤
        moment P i * (ε/(b*η/4)) := by
  have hl := reference_floor hb hη ht he hx
  have hy : b*η/4 ≤ referencePath b t := by
    linarith only [scaled_reference_lower hb (hη.le.trans ht),mul_le_mul_of_nonneg_left ht hb.le,
      mul_pos hb hη]
  have hv : 0 < b*η/4 := by positivity
  have h := (actualProfile P i hP hp).increment hv hl hy
  change b*η/4 * |normalizedExcess P i u-normalizedExcess P i (referencePath b t)| ≤ _ at h
  have hh : moment P i*normalizedExcess P i u = excess (censored P a) i u := by
    rw [retained_excess P i ha (hsmall.trans hl),normalizedExcess,if_pos (hv.trans_le hl),
      mul_div_cancel₀ _ hp.ne']
  rw [← hh,← mul_sub,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hv).mpr (by rw [mul_comm]; exact h.trans hx)) hp.le

end FreeOrder.Upper.Pooling
end
