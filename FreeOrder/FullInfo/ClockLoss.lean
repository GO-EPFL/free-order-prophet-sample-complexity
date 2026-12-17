import FreeOrder.FullInfo.ClockMargin

/-! # The exact Poisson loss in the Hill--Kertz coordinate

The primitive is continuous at zero because x log x tends to zero.
Adding the nonnegative price to the integrand gives a nonnegative
derivative, so the fundamental theorem applies without an integrability
assumption at zero.
-/

open Real Set MeasureTheory
noncomputable section
namespace FreeOrder.FullInfo

def denom (c x : ℝ) : ℝ := 1 - c * clockCoordinate x
def lossIntegrand (c x : ℝ) : ℝ := x * ((-c * Real.log x) / denom c x)^2
def lossPrimitive (c x : ℝ) : ℝ := Real.log (denom c x) + c*(x*Real.log x)/denom c x

theorem denom_pos {c x : ℝ} (hc : 0 < c) (hc' : c < 1) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < denom c x := by
  rcases hx.1.eq_or_lt with he|hl
  · subst x
    simpa [denom, clockCoordinate] using sub_pos.mpr hc'
  rcases hx.2.eq_or_lt with he|hh
  · subst x
    simp [denom, clockCoordinate]
  exact priceKernel_pos hc hc' ⟨hl, hh⟩

theorem denom_continuous (c : ℝ) : Continuous (denom c) :=
  continuous_const.sub (continuous_const.mul clockCoordinate_continuous)

theorem lossPrimitive_continuous {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ContinuousOn (lossPrimitive c) (Icc 0 1) := by
  have h : ContinuousOn (denom c) (Icc 0 1) := (denom_continuous c).continuousOn
  have hn : ∀ x ∈ Icc (0:ℝ) 1, denom c x ≠ 0 := fun _ hx => (denom_pos hc hc' hx).ne'
  exact (h.log hn).add ((continuousOn_const.mul Real.continuous_mul_log.continuousOn).div h hn)

theorem lossPrimitive_deriv {c x : ℝ} (hc : 0 < c) (hc' : c < 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (lossPrimitive c) (priceKernel c x + lossIntegrand c x) x := by
  have hn := (denom_pos hc hc' (Ioo_subset_Icc_self hx)).ne'
  have hx0 := hx.1.ne'
  have hlog : HasDerivAt (fun z => z * Real.log z) (Real.log x + 1) x := by
    have h := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0)
    simpa [hx0] using! h
  have hd : HasDerivAt (denom c) (-c * Real.log x) x := by
    have deriv := (((hasDerivAt_id' x).sub hlog).const_sub 1).const_mul c
    have h := deriv.const_sub 1
    have he : denom c = (fun y : ℝ => 1 - c * (1 - (y - y * Real.log y))) := by
      funext y
      simp only [denom, clockCoordinate, mul_sub, mul_one]
    rw [he]
    convert h using 1 <;> first | rfl | ring
  have h := (hd.log hn).add ((hlog.const_mul c).div hd hn)
  change HasDerivAt (fun y => Real.log (denom c y) + c*(y*Real.log y)/denom c y)
    (c / denom c x + x * ((-c*Real.log x) / denom c x)^2) x
  convert h using 1 <;> first | rfl | (field_simp; ring)

theorem exact_clock_loss {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (heq : (∫ x in Ioo (0 : ℝ) 1, 1/(c⁻¹ - 1 + x*(1-Real.log x))) = 1) :
    (∫ y : ℝ in Ioo 0 1, lossIntegrand c y) = -Real.log (1-c)-1 := by
  have hp : (∫ x in Ioo (0:ℝ) 1, priceKernel c x) = 1 := by
    refine Eq.trans ?_ heq
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    have hr : c⁻¹ - 1 + x * (1 - Real.log x) = (1 - c * clockCoordinate x) / c := by
      unfold clockCoordinate
      field_simp
      ring
    dsimp only
    rw [hr, one_div, inv_div]
    rfl
  have hi : IntegrableOn (priceKernel c) (Ioo (0:ℝ) 1) :=
    Integrable.of_integral_ne_zero (by rw [hp]; norm_num)
  let f := fun x => priceKernel c x + lossIntegrand c x
  have hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (lossPrimitive c) (f x) x :=
    fun _ hx => lossPrimitive_deriv hc hc' hx
  have hcfn := lossPrimitive_continuous hc hc'
  have hnn : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ f x := by
    intro x hx
    exact add_nonneg (div_nonneg hc.le (priceKernel_pos hc hc' hx).le)
      (mul_nonneg hx.1.le (sq_nonneg _))
  have hf := intervalIntegral.integrableOn_deriv_of_nonneg hcfn hd hnn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hcfn hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hf)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc
  have hdiff : lossIntegrand c = fun x => f x - priceKernel c x := by
    funext x
    simp [f]
  rw [hdiff, integral_sub (hf.mono_set Ioo_subset_Ioc_self) hi, hftc, hp]
  simp [lossPrimitive,denom,clockCoordinate]

theorem iid_gain_exceeds_loss :
    let c := Cert.IID.Scalar.fraction
    (1/2:ℝ) * (∫ y : ℝ in Ioo 0 1, lossIntegrand c y) + 7/10000 <
      ∫ y : ℝ in Ioo 0 1, gainIntegrand c (clockCoordinate y) := by
  obtain ⟨hlo,hhi⟩ := Cert.IID.Scalar.fractionBounds
  dsimp only
  rw [exact_clock_loss (by linarith) (by linarith) iid_root_integral]
  have hh := iid_clock_margin
  dsimp only at hh
  linarith only [hh]

end FreeOrder.FullInfo
end
