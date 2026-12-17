import FreeOrder.Lower.ProphetAtom
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Finite ordinary offers with an exactly prescribed maximum

If G is a continuous distribution function on [0,V], the ordinary
offer has distribution function G^(1/n). Its n-fold maximum has CDF G.
A lower slope for G gives a lower bound on the full marginal measure
on the interval, without differentiating G^(1/n) at zero.
-/
open Set Filter MeasureTheory FreeOrder.Model
open scoped Topology Classical
noncomputable section
namespace FreeOrder.Lower

/-- An ordinary maximum distribution with support in [0,V].
The function is extended to the whole real line. -/
structure MaximumCurve (V : ℝ) where
  G : ℝ → ℝ
  continuous : Continuous G
  mono : Monotone G
  range : ∀ x, G x ∈ Icc (0:ℝ) 1
  zero : G 0 = 0
  top : G V = 1

namespace MaximumCurve
variable {V : ℝ} (A : MaximumCurve V) (n : ℕ) [NeZero n]

def rootCDF : StieltjesFunction ℝ where
  toFun x := A.G x ^ (n⁻¹ : ℝ)
  mono' := fun _ _ h => Real.rpow_le_rpow (A.range _).1 (A.mono h) (by positivity)
  right_continuous' := fun x =>
    (A.continuous.continuousAt.rpow_const (Or.inr (by positivity))).continuousWithinAt

def ordinary : Measure ℝ := (A.rootCDF n).measure

omit [NeZero n] in
theorem root_nonneg (x : ℝ) : 0 ≤ A.rootCDF n x :=
  Real.rpow_nonneg (A.range x).1 _

omit [NeZero n] in
theorem root_le_one (x : ℝ) : A.rootCDF n x ≤ 1 := by
  have h : A.rootCDF n x ≤ (1:ℝ) ^ (n⁻¹ : ℝ) :=
    Real.rpow_le_rpow (A.range _).1 (A.range x).2 (by positivity)
  simpa using h

theorem root_zero : A.rootCDF n 0 = 0 := by
  change A.G 0 ^ (n⁻¹ : ℝ) = 0
  rw [A.zero, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n)))]

omit [NeZero n] in
theorem root_top : A.rootCDF n V = 1 := by
  change A.G V ^ (n⁻¹ : ℝ) = 1
  rw [A.top, Real.one_rpow]

theorem bot_limit : Tendsto (A.rootCDF n) atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
  exact le_antisymm (A.root_nonneg n x) (((A.rootCDF n).mono hx).trans_eq (A.root_zero n))

omit [NeZero n] in
theorem top_limit : Tendsto (A.rootCDF n) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop V] with x hx
  exact le_antisymm ((A.root_top n).symm.trans_le ((A.rootCDF n).mono hx)) (A.root_le_one n x)

instance probability : IsProbabilityMeasure (A.ordinary n) where
  measure_univ := by
    unfold ordinary
    rw [StieltjesFunction.measure_univ _ (A.bot_limit n) (A.top_limit n), sub_zero,
      ENNReal.ofReal_one]

theorem cdf (x : ℝ) : (A.ordinary n).real (Iic x) = A.rootCDF n x := by
  unfold ordinary
  rw [measureReal_def, StieltjesFunction.measure_Iic _ (A.bot_limit n), sub_zero,
    ENNReal.toReal_ofReal (A.root_nonneg n x)]

theorem powered_cdf (x : ℝ) : (A.ordinary n).real (Iic x)^n = A.G x := by
  rw [A.cdf]
  exact Real.rpow_inv_natCast_pow (A.range x).1 (NeZero.ne n)

theorem supported : ∀ᵐ x ∂A.ordinary n, x ∈ Ioc (0:ℝ) V := by
  have hlow : ∀ᵐ x ∂A.ordinary n, 0 < x := by
    rw [ae_iff]
    have he : {x : ℝ | ¬0 < x} = Iic 0 := by ext x; exact not_lt
    rw [he]
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    rw [A.cdf, A.root_zero]
  have hhigh : ∀ᵐ x ∂A.ordinary n, x ≤ V := by
    rw [ae_iff]
    have he : {x : ℝ | ¬ x ≤ V} = Ioi V := by ext x; exact not_le
    rw [he]
    unfold ordinary
    rw [StieltjesFunction.measure_Ioi _ (A.top_limit n), A.root_top, sub_self,
      ENNReal.ofReal_zero]
  exact hlow.and hhigh

def instanceOf : Instance n where
  law _ := A.ordinary n
  probability _ := A.probability n
  nonnegative _ := (A.supported n).mono fun _ hx => hx.1.le

theorem maximum_cdf (x : ℝ) :
    (A.instanceOf n).valuesLaw.real {z | ∀ i, z i ≤ x} = A.G x := by
  rw [all_offers_below (A.instanceOf n) (μ := A.ordinary n) (fun _ => rfl), A.powered_cdf]

theorem ordinary_tail {x : ℝ} (hx : 0 < A.G x) :
    (A.ordinary n).real (Ioi x) = 1-Real.exp (-((-Real.log (A.G x))/n)) := by
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, A.cdf]
  change 1 - (A.G x ^ (n⁻¹ : ℝ)) = _
  rw [Real.rpow_def_of_pos hx, neg_div, neg_neg, div_eq_mul_inv]

end MaximumCurve

/-- A secant bound for an integer power on the unit interval. -/
theorem power_step {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (n : ℕ) :
    y^n - x^n ≤ n * (y-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := mul_le_mul_of_nonneg_right ih (hx.trans hxy)
    have hb := mul_le_mul_of_nonneg_right (pow_le_one₀ hx (hxy.trans hy) (n := n))
      (sub_nonneg.mpr hxy)
    have hc := mul_le_mul_of_nonneg_left hy
      (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hxy))
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith only [ha,hb,hc]

end FreeOrder.Lower
