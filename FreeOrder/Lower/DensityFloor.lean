import FreeOrder.Lower.RootLaw

/-! Lower density bounds for finite ordinary offers obtained by taking
a root of a distribution function. We work directly with Stieltjes
measures, so irregular behavior away from the test interval is allowed. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace FreeOrder.Lower

/-- Subtracting a piecewise-linear ramp from a CDF with a slope floor
leaves a Stieltjes function, hence a nonnegative measure. -/
theorem stieltjes_dominates_interval (f : StieltjesFunction ℝ)
    {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    (hs : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → d*(y-x) ≤ f y-f x) :
    ENNReal.ofReal d • volume.restrict (Ioc a b) ≤ f.measure := by
  let c := fun x : ℝ => max a (min b x)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcm : Monotone c := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
  have hmem (x : ℝ) : c x ∈ Icc a b :=
    ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
  let u : StieltjesFunction ℝ := {
    toFun := fun x => d*(c x-a)
    mono' := fun _ _ h => mul_le_mul_of_nonneg_left
      (sub_le_sub (hcm h) le_rfl) hd
    right_continuous' := fun x =>
      (continuous_const.mul (hc.sub continuous_const)).continuousAt.continuousWithinAt }
  have hbot : Tendsto u atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot a] with x hx
    change 0 = d*(max a (min b x)-a)
    rw [max_eq_left ((min_le_right _ _).trans hx), sub_self, mul_zero]
  have heq : u.measure = ENNReal.ofReal d • volume.restrict (Ioc a b) := by
    have htop : Tendsto u atTop (𝓝 (d*(b-a))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop b] with x hx
      change d*(b-a) = d*(max a (min b x)-a)
      rw [min_eq_left hx, max_eq_right hab]
    haveI : IsFiniteMeasure u.measure :=
      ⟨by rw [u.measure_univ hbot htop]; exact ENNReal.ofReal_lt_top⟩
    apply Measure.ext_of_Iic
    intro x
    rw [u.measure_Iic hbot, sub_zero, Measure.smul_apply,
      Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic, Real.volume_Ioc,
      smul_eq_mul, ← ENNReal.ofReal_mul hd]
    change ENNReal.ofReal (d*(max a (min b x)-a)) = ENNReal.ofReal (d*(min b x-a))
    rcases le_total a (min b x) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, sub_self, mul_zero, ENNReal.ofReal_zero,
        ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr h))]
  have hmono : Monotone (fun x => f x - u x) := by
    intro x y hxy
    change f x - d*(c x-a) ≤ f y - d*(c y-a)
    rcases (hcm hxy).eq_or_lt with he | hlt
    · rw [he]
      exact sub_le_sub (f.mono hxy) le_rfl
    have hx : x ≤ c x := by
      have hxb : x ≤ b := by
        by_contra! h
        have hbc : b ≤ c x := le_max_of_le_right (le_min le_rfl h.le)
        exact (not_le_of_gt hlt) ((hmem y).2.trans hbc)
      exact le_max_of_le_right (le_min hxb le_rfl)
    have hy : c y ≤ y := by
      have hay : a ≤ y := by
        by_contra! h
        have hca : c y ≤ a := max_le le_rfl ((min_le_right _ _).trans h.le)
        exact (not_le_of_gt hlt) (hca.trans (hmem x).1)
      exact max_le hay (min_le_right _ _)
    linarith only [f.mono hx, f.mono hy, hs _ (hmem x) _ (hmem y) hlt.le]
  let R : StieltjesFunction ℝ := {
    toFun := fun x => f x - u x
    mono' := hmono
    right_continuous' := fun x => (f.right_continuous x).sub (u.right_continuous x) }
  have hf : f = u + R := by
    ext x
    change f x = u x + (f x - u x)
    ring
  rw [← heq, hf, StieltjesFunction.measure_add]
  exact Measure.le_add_right le_rfl

namespace MaximumCurve
variable {V : ℝ} (A : MaximumCurve V) (n : ℕ) [NeZero n]

theorem density_floor {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    (hinc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → d*(y-x) ≤ A.G y-A.G x) :
    ENNReal.ofReal (d/n) • volume.restrict (Ioc a b) ≤ A.ordinary n := by
  refine stieltjes_dominates_interval (A.rootCDF n) hab (by positivity) ?_
  intro x hx y hy hxy
  have hpow := power_step (A.root_nonneg n x) ((A.rootCDF n).mono hxy) (A.root_le_one n y) n
  have heq (t : ℝ) : A.rootCDF n t ^ n = A.G t :=
    Real.rpow_inv_natCast_pow (A.range t).1 (NeZero.ne n)
  rw [heq, heq] at hpow
  rw [div_mul_eq_mul_div]
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  exact (div_le_iff₀ hn).mpr (by linarith only [hpow, hinc _ hx _ hy hxy])

theorem density_of_derivative {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    {s : ℝ → ℝ} (hder : ∀ x ∈ Ioo a b, HasDerivAt A.G (s x) x)
    (hlow : ∀ x ∈ Ioo a b, d ≤ s x) :
    ENNReal.ofReal (d/n) • volume.restrict (Ioc a b) ≤ A.ordinary n := by
  refine A.density_floor n hab hd ?_
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with he | hlt
  · simp [he]
  have hs : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope A.G s hlt A.continuous.continuousOn
    (fun z hz => hder z (hs hz))
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp ((hlow t (hs ht)).trans_eq he)

theorem replacement_density {a b d p H : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    {s : ℝ → ℝ} (hder : ∀ x ∈ Ioo a b, HasDerivAt A.G (s x) x)
    (hlow : ∀ x ∈ Ioo a b, d ≤ s x) (hp : p ≤ 1) :
    ENNReal.ofReal ((1-p)*(d/n)) • volume.restrict (Ioc a b) ≤
      replaceLaw (A.ordinary n) p H := by
  have hu := A.density_of_derivative n hab hd hder hlow
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr hp), ← smul_smul]
  unfold replaceLaw
  apply Measure.le_add_right
  intro E
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_right (hu E) _

end MaximumCurve
end FreeOrder.Lower
