import FreeOrder.Upper.ReferenceGram

/-! Null profiles for the weighted projection. The endpoint argument
compares secant slopes on both sides of the top value. It does not
assume the original distribution has a density. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock
variable {η b u t a d : ℝ} {f : ℝ → ℝ}

def weightedProfile (f : ℝ → ℝ) (b u : ℝ) :=
  referenceSurvival u * f (referencePath b u)

lemma reference_value_pos (hb : 0 < b) (ht : 0 < t) : 0 < referencePath b t := by
  have h := reference_path_strict hb ht
  simpa only [referencePath,intervalIntegral.integral_same] using h

lemma vanishing_reference_slope :
    Tendsto referenceSlope (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have h := ((Z_continuous.continuousAt (x:=1)).log (by rw [Z_one]; exact one_ne_zero)).neg.mul
    reference_survival_continuous.continuousAt
  have h' : ContinuousAt referenceSlope 1 := h
  have he : referenceSlope 1 = 0 := by simp [referenceSlope,Z_one]
  exact he ▸ h'.continuousWithinAt

lemma quotient_slope_limit (a : ℝ) :
    Tendsto (fun u => (-a * referenceSlope u) / (referenceSurvival u)^2)
      (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hq : Tendsto referenceSurvival (𝓝[<] (1:ℝ)) (𝓝 1) := by
    have h := (reference_survival_continuous.continuousAt (x:=1)).continuousWithinAt
      (s:=Iio 1)
    rw [ContinuousWithinAt,reference_start] at h
    exact h
  have h := (vanishing_reference_slope.const_mul (-a)).div (hq.pow 2) (by norm_num)
  rw [mul_zero,zero_div] at h
  exact h

lemma quotient_deriv (a d : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => a/referenceSurvival u+d)
      ((-a * referenceSlope t) / (referenceSurvival t)^2) t := by
  have h := ((hasDerivAt_const t a).div (reference_derivative ht) (reference_survival_positive t).ne').add_const d
  rw [zero_mul,zero_sub,← neg_mul] at h
  exact h

lemma top_secant (a d : ℝ) (hb : 0 < b) (hη : η ∈ Ioo (0:ℝ) 1)
    (haff : ∀ t ∈ Icc η 1, f (referencePath b t) = a/referenceSurvival t + d)
    (hf : ConvexOn ℝ (Ioi 0) f) {x : ℝ} (hx : referencePath b 1 < x) :
    f (referencePath b 1) ≤ f x := by
  let V := referencePath b 1
  have hV : 0 < V := reference_value_pos hb zero_lt_one
  by_contra! hlt
  let R := (f x - f V)/(x-V)
  have hR : R < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hx)
  have hneg : R*(b/2) < 0 := mul_neg_of_neg_of_pos hR (half_pos hb)
  have hsmall : ∀ᶠ t in 𝓝[<] (1:ℝ), R*(b/2) < -a*referenceSlope t / (referenceSurvival t)^2 :=
    (quotient_slope_limit a).eventually (lt_mem_nhds hneg)
  obtain ⟨u,hu,hbound⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hη.2).mp hsmall
  have hlu := hη.1.trans_le hu.1
  have hvu : referencePath b u < V := reference_path_strict hb hu.2
  have hsc := hf.slope_mono_adjacent (show referencePath b u ∈ Ioi 0 from
    reference_value_pos hb hlu) (show x ∈ Ioi 0 from hV.trans hx) hvu hx
  have hsc' : f V - f (referencePath b u) ≤ R * (V-referencePath b u) :=
    (div_le_iff₀ (sub_pos.mpr hvu)).mp hsc
  obtain ⟨s,_,hsec⟩ := exists_hasDerivAt_eq_slope (referencePath b)
    (fun t => b / referenceSurvival t) hu.2 (reference_path_continuous b).continuousOn
    (fun _ _ => reference_path_derivative _ _)
  have hvlow : b/2 ≤ b/referenceSurvival s :=
    div_le_div_of_nonneg_left hb.le (reference_survival_positive _) (reference_range s).2
  have hstep : b/2*(1-u) ≤ V-referencePath b u :=
    (le_div_iff₀ (sub_pos.mpr hu.2)).mp (hvlow.trans_eq hsec)
  have hc : Continuous (fun t => a/referenceSurvival t+d) :=
    (continuous_const.div reference_survival_continuous
      (fun _ => (reference_survival_positive _).ne')).add continuous_const
  obtain ⟨w,hw,hs⟩ := exists_hasDerivAt_eq_slope (fun t => a/referenceSurvival t+d)
    (fun t => -a*referenceSlope t / (referenceSurvival t)^2) hu.2 hc.continuousOn
    (fun _ h => quotient_deriv _ _ ⟨hlu.trans h.1,h.2⟩)
  have hh : R*(b/2) < -a*referenceSlope w / (referenceSurvival w)^2 := hbound hw
  rw [hs,← haff _ (right_mem_Icc.mpr hη.2.le),← haff u ⟨hu.1,hu.2.le⟩] at hh
  have hfinal := (lt_div_iff₀ (sub_pos.mpr hu.2)).mp hh
  have hmono := mul_le_mul_of_nonpos_left hstep hR.le
  unfold V at hsc' hmono
  linarith only [hfinal,hmono,hsc']

theorem null_shape (hb : 0 < b) (hη : η ∈ Ioo (0:ℝ) 1)
    (hf : ConvexOn ℝ (Ioi 0) f) (hc : ContinuousOn f (Ioi 0))
    (hm : AntitoneOn f (Ioi 0)) (hs : ∀ x ≥ 1, f x = 0)
    (hnull : prefixGain η (weightedProfile f b) = 0) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ t ∈ Icc η 1,
      f (referencePath b t) = s*(b/referenceSurvival t-b) := by
  have hsub (t : ℝ) (ht : t ∈ Icc η 1) : referencePath b t ∈ Ioi 0 :=
    reference_value_pos hb (hη.1.trans_le ht.1)
  have hw : ContinuousOn (weightedProfile f b) (Icc η 1) :=
    reference_survival_continuous.continuousOn.mul
      (hc.comp (reference_path_continuous b).continuousOn hsub)
  obtain ⟨a,d,h⟩ := (prefix_affine (Ioo_subset_Ico_self hη) hw).2 hnull
  have haff (t : ℝ) (ht : t ∈ Icc η 1) :
      f (referencePath b t) = a/referenceSurvival t + d := by
    have he := h t ht
    unfold weightedProfile at he
    apply mul_left_cancel₀ (reference_survival_positive t).ne'
    rw [mul_add,mul_div_cancel₀ _ (reference_survival_positive _).ne']
    linarith only [he]
  let V := referencePath b 1
  have hV : 0 < V := reference_value_pos hb zero_lt_one
  have hzero : f V = 0 := by
    have h1 : 1 ≤ V+1 := by linarith
    have h2 : V < V+1 := by linarith
    have he := le_antisymm (top_secant a d hb hη haff hf h2) (hm hV (hV.trans h2) h2.le)
    exact he.trans (hs _ h1)
  have hsum := haff _ (right_mem_Icc.mpr hη.2.le)
  rw [reference_start,div_one] at hsum
  have hda : d = -a := by change f V = a+d at hsum; linarith only [hzero,hsum]
  have ha : 0 ≤ a := by
    have hη' := haff _ (left_mem_Icc.mpr hη.2.le)
    have hq : referenceSurvival η < 1 :=
      (reference_strict (Ioo_subset_Icc_self hη) (right_mem_Icc.mpr zero_le_one)
        hη.2).trans_eq reference_start
    have hleft : f V ≤ f (referencePath b η) :=
      hm (reference_value_pos hb hη.1) hV (reference_path_strict hb hη.2).le
    have hle : a ≤ a/referenceSurvival η := by linarith only [hzero,hleft,hη',hda]
    rw [le_div_iff₀ (reference_survival_positive _)] at hle
    exact nonneg_of_mul_nonneg_left (by linarith only [hle] : 0 ≤ a * (1-referenceSurvival η))
      (sub_pos.mpr hq)
  refine ⟨a/b,div_nonneg ha hb.le,?_⟩
  intro t ht
  rw [haff t ht,hda]
  have hq := (reference_survival_positive t).ne'
  field_simp
  ring

end FreeOrder.Upper.Pooling
end
