import FreeOrder.Upper.GridCalibration
import Mathlib.MeasureTheory.Function.Floor

/-! Quantization of the checkpoint score with two sentinels. The lower
and upper sentinels may have arbitrarily large atoms, as may any
numerical score before quantization. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace FreeOrder.Upper.Ranks
variable {l u h x y e : ℝ}

def discretize (l u h x : ℝ) :=
  if x ≤ l then l-1 else if u < x then u+1 else l + (⌈(x-l)/h⌉₊:ℝ)*h

lemma discretize_measurable (l u h : ℝ) : Measurable (discretize l u h) := by
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  have hm : Measurable (fun t : ℝ => ⌈(t-l)/h⌉₊) :=
    ((measurable_id.sub measurable_const).div_const h).nat_ceil
  exact measurable_const.add (((measurable_of_countable (f:=fun n : ℕ => (n:ℝ))).comp hm).mul_const h)

lemma discretize_left (hx : x ∈ Icc l u) (hh : 0 < h) (hy : y ≤ x-h) :
    discretize l u h y < x := by
  unfold discretize
  split
  · linarith only [hx.1]
  rename_i hly
  rw [if_neg (show ¬ u < y from by linarith only [hx.2,hh,hy])]
  have h := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr (not_le.mp hly).le) hh.le)
  have h' := mul_lt_mul_of_pos_right h hh
  rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at h'
  linarith only [h',hy]

lemma discretize_right (hx : x ∈ Icc l u) (hh : 0 < h)
    (hy : discretize l u h y ≤ x) : y ≤ x := by
  unfold discretize at hy
  split at hy
  · exact le_trans (by assumption) hx.1
  split at hy
  · linarith only [hx.2,hy]
  have hl := (div_le_iff₀ hh).mp (Nat.le_ceil ((y-l)/h))
  linarith only [hl,hy]

theorem discrete_bracket (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hx : x ∈ Icc l u) (hh : 0 < h) (he : 0 ≤ e)
    (hstep : x - h < l ∨ orderCDF μ x - orderCDF μ (x-h) ≤ e)
    (hsmall : orderCDF μ x - orderCDF μ l ≤ e ∨ l ≤ x-h) :
    let ν := μ.map (discretize l u h)
    orderCDF μ x - e ≤ ν.real (Iio x) ∧ orderCDF ν x ≤ orderCDF μ x + e := by
  have hm := discretize_measurable l u h
  constructor
  · rw [map_measureReal_apply hm measurableSet_Iio]
    rcases hstep with hl|hstep₁
    · rcases hsmall with hsm|hsm
      · refine le_trans (by linarith only [hsm] : orderCDF μ x - e ≤ orderCDF μ l)
          (measureReal_mono ?_)
        intro y hy
        change discretize l u h y < x
        rw [discretize,if_pos (show y ≤ l from hy)]
        linarith only [hx.1]
      · exact (not_le.mpr hl hsm).elim
    · refine le_trans (by linarith only [hstep₁] : orderCDF μ x - e ≤ orderCDF μ (x-h))
        (measureReal_mono (fun _ hy => discretize_left hx hh hy))
  · unfold orderCDF
    rw [map_measureReal_apply hm measurableSet_Iic]
    exact (measureReal_mono (fun _ hy => discretize_right hx hh hy)).trans
      (le_add_of_nonneg_right he)


theorem quantized_calibration (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {C η c d K : ℝ} (hη : 0 < η) (hc : 0 < c) (hh : 0 < h) (hK : 0 ≤ K)
    (hC : C ∈ Icc (1/2:ℝ) (3/4))
    (hslope : ∀ x ∈ Icc (1-η) (1+η), ∀ y ∈ Icc (1-η) (1+η), x ≤ y →
      c*(y-x) ≤ orderCDF μ y - orderCDF μ x ∧ orderCDF μ y - orderCDF μ x ≤ K*(y-x))
    (hpilot : |orderCDF μ 1 - C| ≤ d) (hd : d+K*h ≤ c*η/2) (k : ℕ) (hk : 4 ≤ k) :
    ∃ (j : ℕ) (hj : 0 < j) (hj1 : j+1 ≤ k) (p : ℝ), p ∈ Icc (0:ℝ) 1 ∧
      (j:ℝ)+p = ((k:ℝ)+1)*C ∧
      let L := multiplier k j hj hj1 p
      let A := L ⁻¹' Icc (1-η) (1+η)
      let P := mixedLaw (μ.map (discretize (1-η) (1+η) h)) k
      P.real Aᶜ * (c*η/2)^2 ≤ 1 / (4*((k:ℝ)+1)) ∧
      c^2 * (∫ z in A, (L z - 1)^2 ∂P) ≤ 2 / (4*((k:ℝ)+1)) + 2*(d+K*h)^2 ∧
      |∫ z in A, orderCDF μ (L z) - C ∂P| ≤ P.real Aᶜ + K*h := by
  obtain ⟨j,hj,hj1,p,hp,hindex⟩ := adjacent_indices k hk hC.1 hC.2
  haveI : IsProbabilityMeasure (μ.map (discretize (1-η) (1+η) h)) :=
    Measure.isProbabilityMeasure_map (discretize_measurable _ _ _).aemeasurable
  refine ⟨j,hj,hj1,p,hp,hindex,grid_calibration _ k j hj hj1 p hp hindex
    ⟨by linarith only [hC.1],by linarith only [hC.2]⟩ hη hc (mul_nonneg hK hh.le)
    hpilot hd (orderCDF_monotone μ).measurable ?_
    (fun x hx y hy hxy => (hslope x hx y hy hxy).1)⟩
  intro x hx
  apply discrete_bracket μ hx hh (mul_nonneg hK hh.le)
  · rcases lt_or_ge (x-h) (1-η) with hl|hl
    · exact Or.inl hl
    have hx' : x-h ≤ x := sub_le_self _ hh.le
    have hu := (hslope (x-h) ⟨hl,hx'.trans hx.2⟩ x hx hx').2
    rw [sub_sub_cancel] at hu
    exact Or.inr hu
  · rcases le_total (1-η) (x-h) with hl|hl
    · exact Or.inr hl
    exact Or.inl ((hslope _ (left_mem_Icc.mpr (hx.1.trans hx.2)) _ hx hx.1).2.trans
      (mul_le_mul_of_nonneg_left (by linarith) hK))

end FreeOrder.Upper.Ranks
end
