import FreeOrder.Upper.NullEndpoint

/-! At zero projection a single choice of the terminal reward tolerance
works for every sufficiently short discarded suffix and every scale in
the prescribed range. The reserve weight p can subsequently be chosen
arbitrarily small. -/
noncomputable section
open Set MeasureTheory
namespace FreeOrder.Upper.Pooling

def netGain (f : ℝ → ℝ) (b η a p q e K c r y : ℝ) :=
  profileGain f b η - profileLoss f b a +
    (p*c+q*r)*(terminalCoefficient-e-(∫ u in Icc η 1, weightedProfile f b u)) -
    K*(r+y)^2

lemma reserve_tolerances {d q m K : ℝ} (hd : 0 < d) (hq : 0 < q) (hm : 0 < m)
    (hK : 0 ≤ K) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ε + d*δ ≤ d/4 ∧
      (ε+d*δ)*q + 2*K*δ^2 ≤ m/2 := by
  let ε := min (d/8) (m/(8*q))
  have hε : 0 < ε := by unfold ε; positivity
  let δ := min (ε/d) (min 1 (m/(8*(K+1))))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ε ≤ d/8 := min_le_left _ _
  have he' : ε*q ≤ m/8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*q)).mp
      (show ε ≤ m/(8*q) from min_le_right _ _)
    linarith only [h]
  have hl : d*δ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hd).mp (min_le_left _ _)
  have hh : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hs : δ^2 ≤ δ := by rw [sq]; exact mul_le_of_le_one_right hδ.le hh
  have ht := (le_div_iff₀ (by positivity : 0 < 8*(K+1))).mp
    (show δ ≤ m/(8*(K+1)) from (min_le_right _ _).trans (min_le_right _ _))
  exact ⟨ε,δ,hε,hδ,by linarith only [he,hl],by
    linarith only [he',mul_le_mul_of_nonneg_right hl hq.le,
      mul_le_mul_of_nonneg_left hs hK,ht,hδ]⟩

lemma reference_endpoints {b η : ℝ} (hb : b ∈ Ioc (0:ℝ) (1/4)) (hη : 0 < η) :
    referencePath b η ≤ η ∧ b/2 ≤ referencePath b 1 := by
  have hz : referencePath b 0 = 0 := by simp [referencePath]
  have h (x : ℝ) (hx : 0 < x) :
      ∃ z : ℝ, b/referenceSurvival z = referencePath b x / x := by
    obtain ⟨z,_,he⟩ := exists_hasDerivAt_eq_slope (referencePath b)
      (fun t => b/referenceSurvival t) hx (reference_path_continuous b).continuousOn
      (fun _ _ => reference_path_derivative _ _)
    rw [hz,sub_zero,sub_zero] at he
    exact ⟨z,he⟩
  obtain ⟨z,hz'⟩ := h η hη
  obtain ⟨t,ht⟩ := h 1 zero_lt_one
  rw [div_one] at ht
  have hl := (div_le_one (reference_survival_positive z)).mpr
    (hb.2.trans (reference_range z).1)
  exact ⟨(div_le_one hη).mp (hz'.symm.trans_le hl),
    (div_le_div_of_nonneg_left hb.1.le (reference_survival_positive t)
      (reference_range t).2).trans_eq ht⟩

theorem null_surplus {K q b₀ : ℝ} (hK : 0 ≤ K) (hq : 0 < q) (hb₀ : 0 < b₀)
    (hpay : 2*K+1 ≤ terminalCoefficient*q/2) :
    ∃ ε η₀ x₀ : ℝ, 0 < ε ∧ 0 < η₀ ∧ 0 < x₀ ∧
    ∀ p ∈ Ioc (0:ℝ) q, ∃ κ > 0,
    ∀ η ∈ Ioo (0:ℝ) η₀, ∀ a ∈ Ioc η x₀, ∀ b ∈ Icc b₀ (1/4), ∀ e ∈ Icc (0:ℝ) ε,
    ∀ f : ℝ → ℝ, ConvexOn ℝ (Ioi 0) f → ContinuousOn f (Ioi 0) →
      AntitoneOn f (Ioi 0) → (∀ x ≥ 1, f x = 0) →
      prefixGain η (weightedProfile f b) = 0 →
    ∀ c r y : ℝ, 0 ≤ c → 0 ≤ r → y = a * profileTail f a → c+r = 1-f a-y →
      κ ≤ netGain f b η a p q e K c r y := by
  let m := (1/10000:ℝ)
  have hm : 0 < m := by norm_num [m]
  obtain ⟨ε,δ,hε,hδ,h₁,h₂⟩ := reserve_tolerances terminal_positive hq hm hK
  obtain ⟨u,hu,hd⟩ := unit_drop_small hδ
  obtain ⟨v,hv,hmargin⟩ := null_margin
  refine ⟨ε,min 1 v,min (b₀/4) (u*b₀),hε,by positivity,by positivity,?_⟩
  intro p hp
  have hp' := hp.1
  have hterm := terminal_positive
  refine ⟨min (min (m/2) (terminalCoefficient*p/2)) 1/3,by positivity,?_⟩
  intro η hη a ha b hb e he f hf hc hmono hs hnull c r y hc' hr' hy hsum
  have hη' : η ∈ Ioo (0:ℝ) 1 := ⟨hη.1,hη.2.trans_le (min_le_left _ _)⟩
  have hb' : b ∈ Ioc (0:ℝ) (1/4) := ⟨hb₀.trans_le hb.1,hb.2⟩
  have ha₀ : 0 < a := hη.1.trans ha.1
  have hmid : a ∈ Ioo (referencePath b η) (referencePath b 1) := by
    obtain ⟨hlo,hup⟩ := reference_endpoints hb' hη.1
    exact ⟨hlo.trans_lt ha.1,lt_of_lt_of_le
      (by linarith only [ha.2.trans (min_le_left _ _),hb.1,hb₀]) hup⟩
  have ha' : a / b ∈ Icc (0:ℝ) u :=
    ⟨(div_pos ha₀ hb'.1).le,(div_le_iff₀ hb'.1).mpr ((ha.2.trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left hb.1 hu.le))⟩
  obtain ⟨s,hs',hshape,hgap⟩ := hmargin η hη' (hη.2.le.trans (min_le_right _ _)) b hb'
    a hmid.1.le f hf hc hmono hs hnull
  obtain ⟨hy₀,hy₁,hlo,hhi⟩ := missing_share hb'.1 hη' hs' hshape hmid (hd _ ha') hy hsum
  have hθ : 0 ≤ amplitude s b := div_nonneg
    (mul_nonneg (mul_nonneg hs' hb'.1.le) fraction_pos.le) (sub_nonneg.mpr fraction_lt.le)
  have ha₁ := reserve_algebra hc' hr' hθ terminal_positive hp.1 hp.2 hK hδ.le he.1 hm hy₀
    hy₁ hlo hhi ((add_le_add he.2 le_rfl).trans h₁)
    ((add_le_add (mul_le_mul_of_nonneg_right (add_le_add he.2 le_rfl) hq.le) le_rfl).trans h₂) hpay
  have hrem := removal_limit hb'.1 hη' hs' hshape
  have hr : 0 ≤ p*c+q*r := add_nonneg (mul_nonneg hp.1.le hc') (mul_nonneg hq.le hr')
  have hle := mul_le_mul_of_nonneg_left hrem hr
  change m * (amplitude s b)^2 ≤ _ at hgap
  change _ ≤ (p*c+q*r)*(terminalCoefficient * amplitude s b) at hle
  unfold netGain
  exact ha₁.trans (by linarith only [hgap,hle])

end FreeOrder.Upper.Pooling
end
