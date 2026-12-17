import FreeOrder.Lower.HKCurve

/-! The reference path for the entropy identity. Its independent variable
is elapsed time, so the normalization follows from the root equation. -/

open Set Filter MeasureTheory FreeOrder.FullInfo FreeOrder.Lower
open scoped Topology
noncomputable section
namespace FreeOrder.Upper.DualClock

def velocity (y : ℝ) := Cert.IID.Scalar.fraction⁻¹ - 1 + y * (1 - Real.log y)

def elapsed (y : ℝ) := ∫ t in (0:ℝ)..y, 1 / velocity t

lemma velocity_eq (y : ℝ) :
    velocity y = Cert.IID.Scalar.fraction⁻¹ - clockCoordinate y := by
  unfold velocity clockCoordinate
  ring

theorem velocity_continuous : Continuous velocity := by
  rw [show velocity = fun y => Cert.IID.Scalar.fraction⁻¹ - clockCoordinate y from
    funext velocity_eq]
  exact continuous_const.sub clockCoordinate_continuous

theorem velocity_bounds {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    0 < velocity y ∧ velocity y ≤ 2 := by
  obtain ⟨hl,hu⟩ := Cert.IID.Scalar.fractionBounds
  have hpos : 0 < Cert.IID.Scalar.fraction := by linarith
  have hlo : 1 < Cert.IID.Scalar.fraction⁻¹ := by
    rw [← one_div, lt_div_iff₀ hpos]
    linarith
  have hhi : Cert.IID.Scalar.fraction⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hpos]
    linarith
  have hc : 0 ≤ clockCoordinate y ∧ clockCoordinate y ≤ 1 := by
    rcases hy.1.eq_or_lt with h|h
    · subst y; simp [clockCoordinate]
    rcases hy.2.eq_or_lt with h'|h'
    · subst y; simp [clockCoordinate]
    exact clockCoordinate_bounds ⟨h,h'⟩
  rw [velocity_eq]
  exact ⟨sub_pos.mpr (hc.2.trans_lt hlo),(sub_le_self _ hc.1).trans hhi⟩

theorem reciprocal_continuous :
    ContinuousOn (fun y => 1 / velocity y) (Icc (0:ℝ) 1) :=
  continuousOn_const.div velocity_continuous.continuousOn
    (fun _ h => (velocity_bounds h).1.ne')

theorem elapsed_continuous : ContinuousOn elapsed (Icc (0:ℝ) 1) := by
  have hs : IntegrableOn (fun y => 1 / velocity y) (uIcc (0:ℝ) 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact reciprocal_continuous.integrableOn_Icc
  unfold elapsed
  simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hs

theorem elapsed_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt elapsed (1 / velocity x) x := by
  have hs := reciprocal_continuous.mono (Icc_subset_Icc_right hx.2.le)
  exact intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable_of_Icc hx.1.le hs)
    ((reciprocal_continuous.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hx)
    (reciprocal_continuous.continuousAt (Icc_mem_nhds hx.1 hx.2))

theorem elapsed_strict : StrictMonoOn elapsed (Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) elapsed_continuous
  rw [interior_Icc]
  intro x hx
  rw [(elapsed_deriv hx).deriv]
  exact one_div_pos.mpr (velocity_bounds (Ioo_subset_Icc_self hx)).1

theorem elapsed_zero : elapsed 0 = 0 := by simp [elapsed]

theorem elapsed_one : elapsed 1 = 1 := by
  rw [elapsed, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact iid_root_integral

def reference : MaximumCurve (elapsed 1) :=
  curveFromCoordinate elapsed elapsed_continuous elapsed_strict elapsed_zero

def Z : ℝ → ℝ := reference.G

theorem Z_zero : Z 0 = 0 := reference.zero

theorem Z_one : Z 1 = 1 := by
  have h : Z (elapsed 1) = 1 := reference.top
  rwa [elapsed_one] at h

theorem Z_continuous : Continuous Z := reference.continuous

theorem Z_range (t : ℝ) : Z t ∈ Icc (0:ℝ) 1 := reference.range t

theorem elapsed_Z {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : elapsed (Z t) = t :=
  curveFromCoordinate_inverse _ _ _ _ (by rwa [elapsed_one])

theorem Z_strict : StrictMonoOn Z (Icc (0:ℝ) 1) := by
  intro s hs t ht hst
  apply (elapsed_strict.lt_iff_lt (Z_range s) (Z_range t)).mp
  rwa [elapsed_Z hs, elapsed_Z ht]

theorem Z_positive {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : 0 < Z t :=
  Z_zero.symm.trans_lt (Z_strict (left_mem_Icc.mpr zero_le_one)
    (Ioc_subset_Icc_self ht) ht.1)

theorem Z_interior {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : Z t ∈ Ioo (0:ℝ) 1 :=
  ⟨Z_positive (Ioo_subset_Ioc_self ht), (Z_strict (Ioo_subset_Icc_self ht)
    (right_mem_Icc.mpr zero_le_one) ht.2).trans_eq Z_one⟩

theorem Z_deriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt Z (velocity (Z t)) t := by
  have hins : ∀ᶠ u in 𝓝 t, elapsed (Z u) = u := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    exact elapsed_Z hu
  have hh := HasDerivAt.of_local_left_inverse Z_continuous.continuousAt
    (elapsed_deriv (Z_interior ht)) (one_div_pos.mpr (velocity_bounds (Z_range t)).1).ne' hins
  simpa only [one_div,inv_inv] using hh

theorem Z_le {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Z t ≤ 2*t := by
  rcases ht.1.eq_or_lt with h|h
  · subst t; simp [Z_zero]
  obtain ⟨u,_,hu⟩ := exists_hasDerivAt_eq_slope Z (fun s => velocity (Z s)) h
    Z_continuous.continuousOn (fun _ hs => Z_deriv ⟨hs.1,hs.2.trans_le ht.2⟩)
  rw [Z_zero,sub_zero,sub_zero] at hu
  exact (div_le_iff₀ h).mp (hu.symm.trans_le (velocity_bounds (Z_range u)).2)

end FreeOrder.Upper.DualClock
end
