import FreeOrder.FullInfo.Extremal
import FreeOrder.FullInfo.ClockSeries

/-! # The strictly positive clock margin at the i.i.d. root -/

open Set MeasureTheory Real
noncomputable section
namespace FreeOrder.FullInfo

theorem iid_root_integral :
    (∫ x in Set.Ioo (0 : ℝ) 1,
      1 / (Cert.IID.Scalar.fraction⁻¹ - 1 + x * (1 - Real.log x))) = 1 := by
  have he : Cert.IID.Scalar.fraction⁻¹ - 1 = Cert.IID.Scalar.root := by
    unfold Cert.IID.Scalar.fraction Cert.IID.Path.γ
    rw [one_div,inv_inv,add_sub_cancel_left]
  rw [he, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  exact Cert.IID.Scalar.isRoot.2

theorem iid_clock_margin :
    let c := Cert.IID.Scalar.fraction
    7/10000 < (∫ y : ℝ in Set.Ioo 0 1, gainIntegrand c (clockCoordinate y)) -
      (-Real.log (1-c)-1)/2 := by
  obtain ⟨hlo,hhi⟩ := Cert.IID.Scalar.fractionBounds
  exact clock_margin_of_equation (by linarith) (by linarith) iid_root_integral

end FreeOrder.FullInfo
end
