import FreeOrder.Lower.DensityFloor
import FreeOrder.FullInfo.ClockLoss
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.ProjIcc

/-! Construct the Hill--Kertz maximum curve as the inverse of the
explicit primitive. The resulting ordinary laws are genuine probability
measures, including at the lower endpoint. -/

open Set Filter MeasureTheory FreeOrder.Model FreeOrder.FullInfo
open scoped Topology
noncomputable section
namespace FreeOrder.Lower

/-- Invert an increasing value coordinate, extending its inverse by
constants outside the range. -/
def curveFromCoordinate (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (hm : StrictMonoOn f (Icc 0 1)) (hz : f 0 = 0) : MaximumCurve (f 1) := by
  have hle : 0 ≤ f 1 := hz.ge.trans (hm.monotoneOn (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one)
  have him : f '' Icc (0:ℝ) 1 = Icc 0 (f 1) := by
    rw [hf.image_Icc_of_monotoneOn zero_le_one hm.monotoneOn, hz]
  let e : Icc (0:ℝ) 1 ≃o Icc (0:ℝ) (f 1) :=
    (hm.orderIso f (Icc (0:ℝ) 1)).trans (OrderIso.setCongr _ _ him)
  let g := fun x => (e.symm (projIcc 0 (f 1) hle x) : ℝ)
  have hel (x : Icc (0:ℝ) 1) : (e x : ℝ) = f x := rfl
  have hinv (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : g (f x) = x := by
    let z : Icc (0:ℝ) 1 := ⟨x,hx⟩
    change g (e z) = ↑z
    unfold g
    rw [projIcc_val, e.symm_apply_apply]
  refine ⟨g, continuous_subtype_val.comp (e.symm.continuous.comp (continuous_projIcc)),
    fun _ _ h => e.symm.monotone (monotone_projIcc hle h),
    fun _ => Subtype.property _, ?_, hinv 1 (right_mem_Icc.mpr zero_le_one)⟩
  simpa only [hz] using hinv 0 (left_mem_Icc.mpr zero_le_one)

theorem curveFromCoordinate_inverse (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (hm : StrictMonoOn f (Icc 0 1)) (hz : f 0 = 0) {x : ℝ} (hx : x ∈ Icc 0 (f 1)) :
    f ((curveFromCoordinate f hf hm hz).G x) = x := by
  have hle : 0 ≤ f 1 := hx.1.trans hx.2
  have him : f '' Icc (0:ℝ) 1 = Icc 0 (f 1) := by
    rw [hf.image_Icc_of_monotoneOn zero_le_one hm.monotoneOn, hz]
  let e : Icc (0:ℝ) 1 ≃o Icc (0:ℝ) (f 1) :=
    (hm.orderIso f (Icc (0:ℝ) 1)).trans (OrderIso.setCongr _ _ him)
  change (e (e.symm (projIcc 0 (f 1) hle x)) : ℝ) = x
  rw [e.apply_symm_apply, projIcc_of_mem _ hx]

namespace HillKertz

def speed (c y : ℝ) := c / denom c y ^ 2
def coordinate (c y : ℝ) := ∫ t in (0:ℝ)..y, speed c t

variable {c : ℝ} (hc : 0 < c) (h1 : c < 1)
include hc h1

theorem speed_continuous : ContinuousOn (speed c) (Icc 0 1) :=
  continuousOn_const.div ((denom_continuous c).continuousOn.pow 2)
    (fun _ hx => (pow_pos (denom_pos hc h1 hx) 2).ne')

theorem speed_pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < speed c x :=
  div_pos hc (pow_pos (denom_pos hc h1 hx) 2)

theorem coordinate_continuous : ContinuousOn (coordinate c) (Icc 0 1) := by
  have hs : IntegrableOn (speed c) (uIcc (0:ℝ) 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact (speed_continuous hc h1).integrableOn_Icc
  unfold coordinate
  simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hs

theorem coordinate_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (coordinate c) (speed c x) x := by
  have hsc := speed_continuous hc h1
  have hs : ContinuousOn (speed c) (Icc 0 x) := hsc.mono (Icc_subset_Icc_right hx.2.le)
  exact intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable_of_Icc hx.1.le hs)
    ((hsc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hx)
    (hsc.continuousAt (Icc_mem_nhds hx.1 hx.2))

theorem coordinate_increasing : StrictMonoOn (coordinate c) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (coordinate_continuous hc h1)
  rw [interior_Icc]
  intro x hx
  rw [(coordinate_deriv hc h1 hx).deriv]
  exact speed_pos hc h1 (Ioo_subset_Icc_self hx)

omit hc h1 in
theorem coordinate_zero (c : ℝ) : coordinate c 0 = 0 := by simp [coordinate]

def curve : MaximumCurve (coordinate c 1) :=
  curveFromCoordinate (coordinate c) (coordinate_continuous hc h1)
    (coordinate_increasing hc h1) (coordinate_zero c)

theorem inverse {x : ℝ} (hx : x ∈ Icc 0 (coordinate c 1)) :
    coordinate c ((curve hc h1).G x) = x :=
  curveFromCoordinate_inverse _ _ _ _ hx

theorem inverse_interior {x : ℝ} (hx : x ∈ Ioo 0 (coordinate c 1)) :
    (curve hc h1).G x ∈ Ioo (0:ℝ) 1 := by
  have he := inverse hc h1 (Ioo_subset_Icc_self hx)
  have hr := (curve hc h1).range x
  exact ⟨((coordinate_increasing hc h1).lt_iff_lt (left_mem_Icc.mpr zero_le_one) hr).mp
    ((coordinate_zero c).trans_lt (hx.1.trans_eq he.symm)),
    ((coordinate_increasing hc h1).lt_iff_lt hr (right_mem_Icc.mpr zero_le_one)).mp
    (he.trans_lt hx.2)⟩

theorem curve_deriv {x : ℝ} (hx : x ∈ Ioo 0 (coordinate c 1)) :
    HasDerivAt (curve hc h1).G (speed c ((curve hc h1).G x))⁻¹ x := by
  have hy := inverse_interior hc h1 hx
  refine HasDerivAt.of_local_left_inverse (curve hc h1).continuous.continuousAt
    (coordinate_deriv hc h1 hy) (speed_pos hc h1 (Ioo_subset_Icc_self hy)).ne' ?_
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy'
  exact inverse hc h1 hy'

theorem endpoint_pos : 0 < coordinate c 1 :=
  (coordinate_zero c).symm.trans_lt ((coordinate_increasing hc h1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one)

theorem derivative_floor {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (coordinate c 1)) :
    (1-c)^2/c ≤ (speed c ((curve hc h1).G x))⁻¹ := by
  have hu := (clockCoordinate_bounds (inverse_interior hc h1 hx)).2
  have hlow : 1-c ≤ denom c ((curve hc h1).G x) := by
    unfold denom
    linarith only [mul_le_mul_of_nonneg_left hu hc.le]
  unfold speed
  rw [inv_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr h1.le) hlow _) hc.le

/-- Uniform density floor for the n-th root ordinary law, on the entire
support, derived directly from the explicit Hill--Kertz coordinate. -/
theorem ordinary_density (n : ℕ) [NeZero n] :
    ENNReal.ofReal (((1-c)^2/c)/n) • volume.restrict (Ioc 0 (coordinate c 1)) ≤
      (curve hc h1).ordinary n := by
  apply (curve hc h1).density_of_derivative n (endpoint_pos hc h1).le
    (by positivity) (s := fun x => (speed c ((curve hc h1).G x))⁻¹)
  · exact fun _ hx => curve_deriv hc h1 hx
  · exact fun _ hx => derivative_floor hc h1 hx

end HillKertz
end FreeOrder.Lower
