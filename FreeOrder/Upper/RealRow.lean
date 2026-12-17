import FreeOrder.Upper.ElevatedMargin
import FreeOrder.Upper.PilotRisk

/-! The normalized mean shares of an actual censored distribution form
an admissible compact state at the reference scale. The threshold
inequality is weak at the lower side and strict in the upper tail. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Pooling
variable {n : ℕ} (P : Instance n) (i : Fin n) {a x b b₀ : ℝ}

def deletedMean (a : ℝ) := moment P i - moment (censored P a) i
def keptLowMean (a x : ℝ) := cappedMoment (censored P a) x i - x*tail (censored P a) x i

lemma mean_cap_add (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hx : 0 ≤ x) :
    cappedMoment P x i + excess P i x = moment P i := by
  rw [cappedMoment,excess,moment,← integral_add (capped_integrable P _ hx i)
    (excess_int P i hP _)]
  apply integral_congr_ae
  filter_upwards with t
  rcases le_total t x with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
  rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  ring

lemma kept_low_identity (a : ℝ) (hx : 0 ≤ x) :
    keptLowMean P i a x = ∫ z, (Iic x).indicator id z ∂(censored P a).law i := by
  let μ := (censored P a).law i
  have he : (Iic x).indicator (id : ℝ → ℝ) =
      (fun z => min z x - (Ioi x).indicator (fun _ => x) z) := by
    funext z
    by_cases h : z ≤ x
    · simp [h,not_lt.mpr h]
    · simp [h,not_le.mp h,min_eq_right (not_le.mp h).le]
  rw [he,integral_sub (capped_integrable _ _ hx i) ((integrable_const _).indicator measurableSet_Ioi),
    integral_indicator_const _ measurableSet_Ioi,smul_eq_mul,mul_comm]
  rfl

lemma retained_excess (ha : 0 ≤ a) (hx : 2*a ≤ x) :
    excess (censored P a) i x = excess P i x := by
  have hx0 : 0 ≤ x := by linarith only [ha,hx]
  let f := fun z : ℝ => max (z-x) 0
  have hm : Measurable f := (measurable_id.sub measurable_const).max measurable_const
  change (∫ z, f z ∂(cutoffLaw.prod (P.law i)).map (retain a)) = _
  rw [integral_map (measurable_retain a).aemeasurable hm.aestronglyMeasurable]
  calc
    _ = ∫ z : ℝ × ℝ, f z.2 ∂cutoffLaw.prod (P.law i) := by
      apply integral_congr_ae
      have hu : ∀ᵐ z ∂cutoffLaw.prod (P.law i), z.1 ∈ Ioc (1:ℝ) 2 :=
        measurePreserving_fst.quasiMeasurePreserving.ae
          (show ∀ᵐ t ∂cutoffLaw, t ∈ Ioc (1:ℝ) 2 from ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hu] with z hz
      unfold retain
      split
      · rfl
      rename_i h
      have h' := (not_lt.mp h).trans ((mul_le_mul_of_nonneg_right hz.2 ha).trans hx)
      unfold f
      rw [max_eq_right (sub_nonpos.mpr hx0),max_eq_right (sub_nonpos.mpr h')]
    _ = _ := by rw [integral_fun_snd,probReal_univ,one_smul]; rfl

def rowState (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hp : 0 < moment P i)
    (a x b : ℝ) : State :=
  ((actualProfile P i hP hp,b),deletedMean P i a/moment P i,
    keptLowMean P i a x/moment P i,x*tail (censored P a) x i/moment P i)

theorem row_admissible (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hp : 0 < moment P i)
    (ha : 0 ≤ a) (hx : 2*a ≤ x) (hx0 : 0 < x) (hb : b ∈ Icc b₀ (1/4)) :
    rowState P i hP hp a x b ∈ admissible b₀ x := by
  let C := deletedMean P i a
  let R := keptLowMean P i a x
  let Y := x * tail (censored P a) x i
  have hc : 0 ≤ C := sub_nonneg.mpr (moment_censored_le P a i hP)
  have hr : 0 ≤ R := sub_nonneg.mpr (cappedMoment_markov (censored P a) ⟨hx0,le_rfl⟩ i)
  have hy : 0 ≤ Y := mul_nonneg hx0.le measureReal_nonneg
  have he : C+R+Y+excess P i x = moment P i := by
    have h := mean_cap_add (censored P a) i (censored_bounded P a hP) hx0.le
    rw [retained_excess P i ha hx] at h
    unfold C R Y deletedMean keptLowMean
    linarith only [h]
  have hd : ∀ u : ℝ, 0 ≤ u → u ≤ moment P i → u/moment P i ∈ Icc (0:ℝ) 1 :=
    fun u hu hu' => ⟨div_nonneg hu hp.le,(div_le_one hp).mpr hu'⟩
  have hf := excess_nonneg P i x
  refine ⟨hb,hd C hc (by linarith only [hr,hy,hf,he]),
    hd R hr (by linarith only [hc,hy,hf,he]),hd Y hy (by linarith only [hc,hr,hf,he]),?_,?_⟩
  · change C/moment P i + R/moment P i = 1-normalizedExcess P i x - Y/moment P i
    rw [normalizedExcess,if_pos hx0]
    field_simp
    linarith only [he]
  · change SupportsTail (normalizedExcess P i) x (Y/moment P i/x)
    have hY : Y/moment P i/x = tail P x i/moment P i := by
      unfold Y
      rw [censored_tail_above P ha hx]
      field_simp
    rw [hY]
    exact strict_support P i hP hp hx0

end FreeOrder.Upper.Pooling
end
