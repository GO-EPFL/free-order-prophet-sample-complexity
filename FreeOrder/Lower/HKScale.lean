import FreeOrder.Lower.HKWorld
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform and local estimates for changing the scale of the
Hill--Kertz law. The uniform estimate also covers the upper strip
between the two different support endpoints. -/

open Set MeasureTheory FreeOrder.FullInfo
noncomputable section
namespace FreeOrder.Lower.HillKertz
variable {c : ℝ} (hc : 0 < c) (h1 : c < 1)

def floorSlope (c : ℝ) : ℝ := (1-c)^2/c
def scaleConstant (c : ℝ) : ℝ := (1/c) / floorSlope c

include hc h1

theorem floor_pos : 0 < floorSlope c :=
  div_pos (sq_pos_of_pos (sub_pos.mpr h1)) hc

theorem scaleConstant_pos : 0 < scaleConstant c :=
  div_pos (one_div_pos.mpr hc) (floor_pos hc h1)

theorem secant_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ coordinate c 1) :
    floorSlope c*(y-x) ≤ (curve hc h1).G y-(curve hc h1).G x ∧
    (curve hc h1).G y-(curve hc h1).G x ≤ (1/c)*(y-x) := by
  rcases hxy.eq_or_lt with he | hlt
  · simp [he]
  have hs := Ioo_subset_Ioo hx hy
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (curve hc h1).G
    (fun z => (speed c ((curve hc h1).G z))⁻¹) hlt (curve hc h1).continuous.continuousOn
    (fun _ hz => curve_deriv hc h1 (hs hz))
  refine ⟨(le_div_iff₀ (sub_pos.mpr hlt)).mp
    ((derivative_floor hc h1 (hs ht)).trans_eq he), ?_⟩
  apply (div_le_iff₀ (sub_pos.mpr hlt)).mp
  rw [← he, speed, inv_div]
  have hlow := (clockCoordinate_bounds (inverse_interior hc h1 (hs ht))).1
  have hup : denom c ((curve hc h1).G t) ≤ 1 :=
    sub_le_self _ (mul_nonneg hc.le hlow)
  exact div_le_div_of_nonneg_right (pow_le_one₀
    (denom_pos hc h1 ((curve hc h1).range t)).le hup) hc.le

theorem scaled_increment {x r : ℝ} (hr : 1 ≤ r) (hx : 0 < x)
    (hxT : x ≤ r*coordinate c 1) :
    intensity hc h1 (x/r) - intensity hc h1 x ∈ Icc 0 (scaleConstant c*(r-1)) := by
  have hrp := zero_lt_one.trans_le hr
  have hu := div_pos hx hrp
  have hux := div_le_self hx.le hr
  have huV : x/r ≤ coordinate c 1 := (div_le_iff₀ hrp).mpr (by rwa [mul_comm])
  have hxg := G_positive hc h1 hx
  have hug := G_positive hc h1 hu
  have hlo := (secant_bounds hc h1 le_rfl hu.le huV).1
  rw [(curve hc h1).zero, sub_zero, sub_zero] at hlo
  have hupp : (curve hc h1).G x-(curve hc h1).G (x/r) ≤ (1/c)*(x-x/r) := by
    rcases le_total x (coordinate c 1) with hle | hge
    · exact (secant_bounds hc h1 hu.le hux hle).2
    rw [(at_top hc h1 hge).trans (curve hc h1).top.symm]
    exact (secant_bounds hc h1 hu.le huV le_rfl).2.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub hge le_rfl) (by positivity))
  have hl := Real.log_le_log hug ((curve hc h1).mono hux)
  unfold intensity
  refine ⟨by linarith only [hl], ?_⟩
  rw [show -Real.log ((curve hc h1).G (x/r)) - -Real.log ((curve hc h1).G x) =
      Real.log ((curve hc h1).G x / (curve hc h1).G (x/r)) by
        rw [Real.log_div hxg.ne' hug.ne']; ring]
  apply (Real.log_le_sub_one_of_pos (div_pos hxg hug)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hug]
  have hm := mul_le_mul_of_nonneg_left hlo
    (mul_nonneg (scaleConstant_pos hc h1).le (sub_nonneg.mpr hr))
  have he : scaleConstant c * (r-1) * (floorSlope c*(x/r)) = (1/c)*(x-x/r) := by
    have hf := floor_pos hc h1
    unfold scaleConstant
    field_simp
  rw [he] at hm
  linarith only [hm,hupp]

def logSlope (x : ℝ) : ℝ := -((denom c ((curve hc h1).G x))^2/c) / (curve hc h1).G x

theorem intensity_derivative {x : ℝ} (hx : x ∈ Ioo 0 (coordinate c 1)) :
    HasDerivAt (intensity hc h1) (logSlope hc h1 x) x := by
  have h := ((curve_deriv hc h1 hx).log (G_positive hc h1 hx.1).ne').neg
  simp only [speed, inv_div] at h
  unfold logSlope
  rw [neg_div]
  exact h

theorem logSlope_compact {a b : ℝ} (ha : 0 < a) (hb : b < coordinate c 1) :
    ∃ K : ℝ, 0 < K ∧ (∀ x ∈ Icc a b, |logSlope hc h1 x| ≤ K) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        |logSlope hc h1 y - logSlope hc h1 x| ≤ K*|y-x| := by
  let G := (curve hc h1).G
  let w := fun x => denom c (G x)
  let v := fun x => w x ^ 2 / c
  let d := fun x => -c * Real.log (G x) * v x
  let D := fun x => ((-(2 * w x ^ 1 * d x / c)) * G x - (-(w x ^ 2 / c)) * v x) / G x ^ 2
  have hsub : Icc a b ⊆ Ioo 0 (coordinate c 1) :=
    fun _ hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  have hgp (x : ℝ) (hx : x ∈ Icc a b) : G x ≠ 0 := (G_positive hc h1 (hsub hx).1).ne'
  have hG : ContinuousOn G (Icc a b) := (curve hc h1).continuous.continuousOn
  have hw : ContinuousOn w (Icc a b) := (denom_continuous c).comp_continuousOn hG
  have hv : ContinuousOn v (Icc a b) := (hw.pow 2).div_const c
  have hd : ContinuousOn d (Icc a b) := (continuousOn_const.mul (hG.log hgp)).mul hv
  have hD : ContinuousOn D (Icc a b) :=
    (((((continuousOn_const.mul (hw.pow 1)).mul hd).div_const c).neg.mul hG).sub
      (hv.neg.mul hv)).div (hG.pow 2) (fun x hx => pow_ne_zero 2 (hgp x hx))
  have hl : ContinuousOn (logSlope hc h1) (Icc a b) := hv.neg.div hG hgp
  have hder (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (logSlope hc h1) (D x) x := by
    have hG' : HasDerivAt G (v x) x := by
      simpa only [v,w,G,speed,inv_div] using curve_deriv hc h1 (hsub hx)
    have hw' : HasDerivAt w (d x) x :=
      (denominator_derivative c (G_positive hc h1 (hsub hx).1)).comp x hG'
    have hh := (((hw'.pow 2).div_const c).neg.div hG' (hgp x hx))
    simp only [Nat.cast_ofNat] at hh
    exact hh
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hl
  refine ⟨max 1 (max K L), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact (hL x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  intro x hx y hy
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hder z hz).hasDerivWithinAt) hK hx hy
  simp only [Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _))

end FreeOrder.Lower.HillKertz
