import FreeOrder.Lower.HKCurve
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact identities for the maximum curve and its logarithmic intensity. -/

open Set Filter MeasureTheory FreeOrder.Model FreeOrder.FullInfo
open scoped Topology
noncomputable section
namespace FreeOrder.Lower.HillKertz

variable {c : ℝ} (hc : 0 < c) (h1 : c < 1)
include hc h1

theorem inverse_coordinate {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    (curve hc h1).G (coordinate c y) = y := by
  have hm := coordinate_increasing hc h1
  have hy' : coordinate c y ∈ Icc 0 (coordinate c 1) := by
    constructor
    · exact (coordinate_zero c).ge.trans
        (hm.monotoneOn (left_mem_Icc.mpr zero_le_one) hy hy.1)
    · exact hm.monotoneOn hy (right_mem_Icc.mpr zero_le_one) hy.2
  exact hm.injOn ((curve hc h1).range _) hy (inverse hc h1 hy')

theorem change_coordinate (f : ℝ → ℝ) :
    (∫ x in (0:ℝ)..coordinate c 1, f x) =
      ∫ y in (0:ℝ)..1, f (coordinate c y) * speed c y := by
  have hcc := coordinate_continuous hc h1
  have hi := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := 1) (f := coordinate c) (f' := speed c) (g := f)
    (by rw [uIcc_of_le zero_le_one]; exact hcc)
    (by simp only [min_eq_left zero_le_one, max_eq_right zero_le_one]
        exact fun _ hy => coordinate_deriv hc h1 hy)
    (by simp only [min_eq_left zero_le_one, max_eq_right zero_le_one]
        exact fun _ hy => (speed_pos hc h1 (Ioo_subset_Icc_self hy)).le)
  rw [coordinate_zero] at hi
  exact hi.symm

omit hc h1 in
theorem denominator_derivative (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (denom c) (-c * Real.log x) x := by
  have hlog := Real.hasDerivAt_mul_log hx.ne'
  have hd := ((((hasDerivAt_id' x).sub hlog).const_sub 1).const_mul c).const_sub 1
  have he : denom c = fun y => 1-c*(1-(y-y*Real.log y)) := by
    funext y
    simp only [denom, clockCoordinate, mul_sub, mul_one]
  rw [he]
  convert hd using 1 <;> first | rfl | ring

/-- The exact continuous benchmark equality V = c(M+1). -/
theorem critical :
    coordinate c 1 = c*((∫ t in (0:ℝ)..coordinate c 1, 1-(curve hc h1).G t) + 1) := by
  let f := fun y : ℝ => c*y/denom c y
  let d := fun y : ℝ => speed c y - c*((1-y)*speed c y)
  have hn : ∀ x ∈ Icc 0 1, denom c x ≠ 0 := fun _ hx => (denom_pos hc h1 hx).ne'
  have hfc : ContinuousOn f (Icc 0 1) :=
    (continuousOn_const.mul continuousOn_id).div (denom_continuous c).continuousOn hn
  have hdc : ContinuousOn d (Icc 0 1) :=
    (speed_continuous hc h1).sub (continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).mul (speed_continuous hc h1)))
  have hder (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f (d x) x := by
    have hn' := hn x (Ioo_subset_Icc_self hx)
    have hd := ((hasDerivAt_id' x).const_mul c).div (denominator_derivative c hx.1) hn'
    unfold f d speed
    convert hd using 1 <;> first | rfl | (field_simp; unfold denom clockCoordinate; ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hfc hder
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one hdc)
  have he : f 1 - f 0 = c := by simp [f, denom, clockCoordinate]
  rw [he] at hint
  have hsi : IntervalIntegrable (speed c) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (speed_continuous hc h1)
  have hul : IntervalIntegrable (fun y => (1-y)*speed c y) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      ((continuousOn_const.sub continuousOn_id).mul (speed_continuous hc h1))
  unfold d at hint
  rw [intervalIntegral.integral_sub hsi (hul.const_mul c),
    intervalIntegral.integral_const_mul] at hint
  rw [change_coordinate hc h1]
  have hrew : (∫ y in (0:ℝ)..1, (1-(curve hc h1).G (coordinate c y))*speed c y) =
      ∫ y in (0:ℝ)..1, (1-y)*speed c y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro y hy
    simp only [inverse_coordinate hc h1 hy]
  rw [hrew]
  change (∫ y in (0:ℝ)..1, speed c y) = _
  linarith only [hint]

def generator (x : ℝ) : ℝ := 1 / denom c ((curve hc h1).G x)
def intensity (x : ℝ) : ℝ := - Real.log ((curve hc h1).G x)

theorem generator_continuous : Continuous (generator hc h1) :=
  continuous_const.div ((denom_continuous c).comp (curve hc h1).continuous)
    (fun x => (denom_pos hc h1 ((curve hc h1).range x)).ne')

theorem generator_top : generator hc h1 (coordinate c 1) = 1 := by
  simp [generator, (curve hc h1).top, denom, clockCoordinate]

theorem root_clock
    (hroot : (∫ x in Ioo (0 : ℝ) 1, 1/(c⁻¹-1+x*(1-Real.log x))) = 1) :
    (∫ x in (0:ℝ)..coordinate c 1, 1 / generator hc h1 x) = 1 := by
  rw [change_coordinate hc h1, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine Eq.trans ?_ hroot
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have hden := (denom_pos hc h1 (Ioo_subset_Icc_self hy)).ne'
  have he : c⁻¹-1+y*(1-Real.log y) = denom c y / c := by
    unfold denom clockCoordinate
    field_simp
    ring
  dsimp only [generator, speed]
  rw [inverse_coordinate hc h1 (Ioo_subset_Icc_self hy), he]
  field_simp

theorem generator_derivative {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (coordinate c 1)) :
    HasDerivAt (generator hc h1) (-intensity hc h1 x) x := by
  have hy := inverse_interior hc h1 hx
  have hden := (denom_pos hc h1 (Ioo_subset_Icc_self hy)).ne'
  have hder := (denominator_derivative c hy.1).comp x (curve_deriv hc h1 hx)
  have h := (hasDerivAt_const x (1:ℝ)).div hder hden
  unfold generator intensity
  convert h using 1 <;> first | rfl | (simp only [speed, neg_neg, Function.comp_apply]; field_simp; ring)

theorem at_top {x : ℝ} (hx : coordinate c 1 ≤ x) :
    (curve hc h1).G x = 1 := by
  exact le_antisymm ((curve hc h1).range _).2
    ((curve hc h1).top.symm.trans_le ((curve hc h1).mono hx))

theorem log_moment (j : ℕ) (hj : j ≠ 0) :
    IntegrableOn (fun x => intensity hc h1 x ^ j) (Ioi (0:ℝ)) := by
  have hm := coordinate_increasing hc h1
  have him : coordinate c '' Ioo (0:ℝ) 1 = Ioo 0 (coordinate c 1) := by
    rw [(coordinate_continuous hc h1).image_Ioo_of_strictMonoOn zero_le_one hm, coordinate_zero]
  have hl : IntegrableOn (fun y => (-Real.log y)^j) (Ioo (0:ℝ) 1) := by
    simpa using log_monomial_integrable 0 j
  have hg := IntegrableOn.continuousOn_mul_of_subset (speed_continuous hc h1) hl
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hi : IntegrableOn (fun x => intensity hc h1 x ^ j) (Ioo 0 (coordinate c 1)) := by
    rw [← him, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      (f' := speed c) measurableSet_Ioo (fun _ hy => (coordinate_deriv hc h1 hy).hasDerivWithinAt)
      (hm.monotoneOn.mono Ioo_subset_Icc_self)]
    apply hg.congr_fun _ measurableSet_Ioo
    intro y hy
    simp only [intensity, inverse_coordinate hc h1 (Ioo_subset_Icc_self hy), smul_eq_mul]
  rw [← Ioc_union_Ioi_eq_Ioi (endpoint_pos hc h1).le, integrableOn_union]
  refine ⟨(integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).mpr hi, ?_⟩
  apply integrableOn_zero.congr_fun _ measurableSet_Ioi
  intro x hx
  simp [intensity, at_top hc h1 (le_of_lt hx), zero_pow hj]

theorem generator_tail {x : ℝ} (hx : 0 ≤ x) :
    generator hc h1 x = 1 + ∫ y in Ioi x, intensity hc h1 y := by
  have hvanish : ∀ y ∈ Ioi (coordinate c 1), intensity hc h1 y = 0 := by
    intro y hy
    simp [intensity, at_top hc h1 (le_of_lt hy)]
  rcases le_total x (coordinate c 1) with hle | hge
  · have hi : IntegrableOn (intensity hc h1) (Ioi 0) := by
      simpa using log_moment hc h1 1 one_ne_zero
    have hdiff : ∀ t ∈ Ioo x (coordinate c 1),
        HasDerivAt (generator hc h1) (-intensity hc h1 t) t :=
      fun _ ht => generator_derivative hc h1 ⟨hx.trans_lt ht.1,ht.2⟩
    have hsi : IntervalIntegrable (intensity hc h1) volume x (coordinate c 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
        (hi.mono_set (fun _ hy => hx.trans_lt hy.1))
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (generator_continuous hc h1).continuousOn hdiff hsi.neg
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hle,
        generator_top hc h1] at he
    rw [← Ioc_union_Ioi_eq_Ioi hle, integral_union_eq_left_of_forall measurableSet_Ioi hvanish]
    linarith only [he]
  · rw [setIntegral_eq_zero_of_forall_eq_zero (t := Ioi x) (fun y hy => hvanish y (hge.trans_lt hy))]
    simp [generator, at_top hc h1 hge, denom, clockCoordinate]

end FreeOrder.Lower.HillKertz
