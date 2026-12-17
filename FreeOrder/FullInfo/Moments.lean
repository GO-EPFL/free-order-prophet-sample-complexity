import FreeOrder.FullInfo.ClockArithmetic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Integral interpretation of the clock moments

The rational numbers certified in 'ClockArithmetic' are moments of
the Hill--Kertz coordinate.  Substituting y = exp(-x) reduces the
first identity to Euler's gamma integral.
-/

open MeasureTheory Finset Real

namespace FreeOrder.FullInfo

theorem initialSum_eq (f : ℕ → ℚ) (n : ℕ) :
    initialSum f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [initialSum]
  | succ n ih => rw [initialSum, ih, Finset.sum_range_succ]

theorem factorial_eq (n : ℕ) : factorial n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factorial, ih, Nat.factorial_succ]

theorem binomial_eq {n k : ℕ} (hk : k ≤ n) : binomial n k = n.choose k := by
  simp only [binomial, factorial_eq, Nat.choose_eq_factorial_div_factorial hk]

theorem moment_expansion (m : ℕ) :
    (moment m : ℝ) = ∑ h ∈ range (m+1), (-1 : ℝ) ^ h * m.choose h *
      ∑ j ∈ range (h+1), ((h.choose j : ℝ) * Nat.factorial j) / (h + 1 : ℝ) ^ (j+1) := by
  unfold moment
  rw [initialSum_eq, Rat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro h hh
  rw [binomial_eq (Nat.le_of_lt_succ (Finset.mem_range.mp hh)), initialSum_eq]
  push_cast
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [binomial_eq (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), factorial_eq]

theorem exp_neg_image :
    (fun x : ℝ => Real.exp (-x)) '' Set.Ioi (0 : ℝ) = Set.Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
  · intro hy
    exact ⟨-Real.log y, neg_pos.mpr (Real.log_neg hy.1 hy.2), by simp [Real.exp_log hy.1]⟩

theorem log_monomial_integral (h j : ℕ) :
    (∫ y : ℝ in Set.Ioo 0 1, y^h * (-Real.log y)^j) =
      (Nat.factorial j : ℝ) / (h + 1 : ℝ)^(j+1) := by
  have d : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t => Real.exp (-t))
      (-Real.exp (-x)) (Set.Ioi 0) x := by
    intro x _
    simpa using ((hasDerivAt_id' x).neg.exp).hasDerivWithinAt (s := Set.Ioi 0)
  have inj : Set.InjOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := by
    intro x _ y _ hxy
    exact neg_injective (Real.exp_injective hxy)
  rw [← exp_neg_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d inj]
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j:ℝ)+1) (r := (h:ℝ)+1)
    (by positivity) (by positivity)
  rw [add_sub_cancel_right] at hgamma
  rw [Real.Gamma_nat_eq_factorial, ← Nat.cast_succ j] at hgamma
  simp only [Real.rpow_natCast] at hgamma
  calc
    _ = ∫ x : ℝ in Set.Ioi 0, x ^ j * Real.exp (-(((h:ℝ)+1) * x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      simp only [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, Real.log_exp, neg_neg]
      rw [show -(((h:ℝ)+1)*x) = (-x) + (h:ℝ) * (-x) by ring, Real.exp_add, Real.exp_nat_mul]
      ring
    _ = _ := by simpa [one_div, div_eq_mul_inv, mul_comm] using hgamma

theorem log_monomial_integrable (h j : ℕ) :
    IntegrableOn (fun y : ℝ => y^h * (-Real.log y)^j) (Set.Ioo 0 1) := by
  apply Integrable.of_integral_ne_zero
  rw [log_monomial_integral]
  have hp := Nat.factorial_pos j
  positivity

private theorem log_inner_pow (h : ℕ) (y : ℝ) :
    (y * (1 - Real.log y)) ^ h =
    ∑ j ∈ range (h+1), (h.choose j : ℝ) * (y^h * (-Real.log y)^j) := by
  rw [mul_pow, show 1 - Real.log y = -Real.log y + 1 by ring, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [one_pow]
  ring

theorem log_inner_integrable (h : ℕ) :
    IntegrableOn (fun y : ℝ => (y * (1 - Real.log y)) ^ h) (Set.Ioo 0 1) := by
  simp only [log_inner_pow, IntegrableOn]
  exact integrable_finsetSum _ fun j _ => (log_monomial_integrable h j).const_mul _

theorem log_inner_integral (h : ℕ) :
    (∫ y : ℝ in Set.Ioo 0 1, (y * (1 - Real.log y)) ^ h) =
    ∑ j ∈ range (h+1), ((h.choose j : ℝ) * Nat.factorial j) / (h + 1 : ℝ) ^ (j+1) := by
  simp only [log_inner_pow]
  rw [integral_finsetSum _ (fun j _ => (log_monomial_integrable h j).const_mul (h.choose j : ℝ))]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [integral_const_mul, log_monomial_integral, mul_div_assoc]

noncomputable def clockCoordinate (y : ℝ) : ℝ := 1 - y * (1 - Real.log y)

theorem clock_pow_expansion (m : ℕ) (y : ℝ) :
    clockCoordinate y ^ m = ∑ h ∈ range (m+1),
      ((-1 : ℝ)^h * m.choose h) * (y * (1 - Real.log y)) ^ h := by
  have : clockCoordinate y = -1 * (y * (1 - Real.log y)) + 1 := by
    unfold clockCoordinate
    ring
  rw [this, add_pow]
  refine Finset.sum_congr rfl ?_
  intro h _
  rw [mul_pow, one_pow]
  ring

theorem moment_integrable (m : ℕ) :
    IntegrableOn (fun y : ℝ => clockCoordinate y ^ m) (Set.Ioo 0 1) := by
  simp only [clock_pow_expansion, IntegrableOn]
  exact integrable_finsetSum _ fun h _ => (log_inner_integrable h).const_mul _

/-- The rational kernel computation agrees with the paper's integral for every index. -/
theorem moment_integral (m : ℕ) :
    (∫ y : ℝ in Set.Ioo 0 1, clockCoordinate y ^ m) = (moment m : ℝ) := by
  simp only [clock_pow_expansion]
  rw [integral_finsetSum _ (fun h _ =>
    (log_inner_integrable h).const_mul ((-1 : ℝ)^h * m.choose h)), moment_expansion]
  refine Finset.sum_congr rfl ?_
  intro h _
  rw [integral_const_mul, log_inner_integral]

end FreeOrder.FullInfo
