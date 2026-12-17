import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A change of arrival density with two vanishing moments

We work on a measure space rather than choosing representatives of L² classes.
In Section 5 the measure is time restricted to the prefix, the weight is
the time left in that prefix, and q is the limiting survival function.
The proofs below compute the two regression coefficients directly.
-/

noncomputable section
open MeasureTheory
namespace FreeOrder.Upper

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w q f : Ω → ℝ)

/-- Determinant of the weighted Gram matrix of the constant and survival. -/
def gramDet : ℝ :=
  (∫ t, w t ∂μ) * (∫ t, q t * (q t * w t) ∂μ) - (∫ t, q t * w t ∂μ) ^ 2

def intercept : ℝ :=
  ((∫ t, f t * w t ∂μ) * (∫ t, q t * (q t * w t) ∂μ) -
    (∫ t, q t * (f t * w t) ∂μ) * (∫ t, q t * w t ∂μ)) / gramDet μ w q

def slope : ℝ :=
  ((∫ t, w t ∂μ) * (∫ t, q t * (f t * w t) ∂μ) -
    (∫ t, q t * w t ∂μ) * (∫ t, f t * w t ∂μ)) / gramDet μ w q

def residual (t : Ω) : ℝ :=
  f t - intercept μ w q f - slope μ w q f * q t

/-- The term denoted by w P[f] in the paper. -/
def adjustment (t : Ω) : ℝ := w t * residual μ w q f t

private lemma normal_eqs {a b c d e : ℝ} (hn : a * c - b ^ 2 ≠ 0) :
    d - ((d*c - e*b)/(a*c - b^2)) * a - ((a*e - b*d)/(a*c - b^2)) * b = 0 ∧
    e - ((d*c - e*b)/(a*c - b^2)) * b - ((a*e - b*d)/(a*c - b^2)) * c = 0 := by
  constructor
  · apply (mul_right_cancel₀ hn)
    rw [sub_mul, sub_mul, mul_right_comm (_ / _) a, mul_right_comm (_ / _) b,
      div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn]
    ring
  · apply (mul_right_cancel₀ hn)
    rw [sub_mul, sub_mul, mul_right_comm (_ / _) b, mul_right_comm (_ / _) c,
      div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn]
    ring

theorem adjustment_integrable (hw : Integrable w μ)
    (hqw : Integrable (fun t ↦ q t * w t) μ)
    (hfw : Integrable (fun t ↦ f t * w t) μ) :
    Integrable (adjustment μ w q f) μ := by
  have he : adjustment μ w q f = fun t ↦
      f t * w t - intercept μ w q f * w t - slope μ w q f * (q t * w t) := by
    funext t
    unfold adjustment residual
    ring
  rw [he]
  exact (hfw.sub (hw.const_mul _)).sub (hqw.const_mul _)

/-- The two cancellations are Lebesgue integral identities for the actual
density change, so they also apply to atomic reference measures. -/
theorem adjustment_moments (hw : Integrable w μ)
    (hqw : Integrable (fun t ↦ q t * w t) μ)
    (hqqw : Integrable (fun t ↦ q t * (q t * w t)) μ)
    (hfw : Integrable (fun t ↦ f t * w t) μ)
    (hqfw : Integrable (fun t ↦ q t * (f t * w t)) μ)
    (hn : gramDet μ w q ≠ 0) :
    (∫ t, adjustment μ w q f t ∂μ) = 0 ∧
    (∫ t, q t * adjustment μ w q f t ∂μ) = 0 := by
  have he : adjustment μ w q f = fun t ↦
      f t * w t - intercept μ w q f * w t - slope μ w q f * (q t * w t) := by
    funext t
    unfold adjustment residual
    ring
  have heq : (fun t ↦ q t * adjustment μ w q f t) = fun t ↦
      q t * (f t * w t) - intercept μ w q f * (q t * w t) -
      slope μ w q f * (q t * (q t * w t)) := by
    funext t
    unfold adjustment residual
    ring
  unfold gramDet at hn
  constructor
  · rw [he, integral_sub (hfw.sub' (hw.const_mul _)) (hqw.const_mul _),
      integral_sub hfw (hw.const_mul _), integral_const_mul, integral_const_mul]
    exact (normal_eqs (d := ∫ t, f t * w t ∂μ)
      (e := ∫ t, q t * (f t * w t) ∂μ) hn).1
  · rw [heq, integral_sub (hqfw.sub' (hqw.const_mul _)) (hqqw.const_mul _),
      integral_sub hqfw (hqw.const_mul _), integral_const_mul, integral_const_mul]
    exact (normal_eqs (d := ∫ t, f t * w t ∂μ)
      (e := ∫ t, q t * (f t * w t) ∂μ) hn).2

/-- For a varying test profile g, the adjustment pairs only with its residual.
Setting g = f gives the squared gain in the zero-elevation limit. -/
theorem adjustment_pairing (g : Ω → ℝ)
    (hm : (∫ t, adjustment μ w q f t ∂μ) = 0)
    (hr : (∫ t, q t * adjustment μ w q f t ∂μ) = 0)
    (ha : Integrable (adjustment μ w q f) μ)
    (hqa : Integrable (fun t ↦ q t * adjustment μ w q f t) μ)
    (hga : Integrable (fun t ↦ g t * adjustment μ w q f t) μ) :
    (∫ t, g t * adjustment μ w q f t ∂μ) =
    ∫ t, w t * (residual μ w q g t * residual μ w q f t) ∂μ := by
  have he : (fun t ↦ w t * (residual μ w q g t * residual μ w q f t)) =
      fun t ↦ g t * adjustment μ w q f t -
      intercept μ w q g * adjustment μ w q f t -
      slope μ w q g * (q t * adjustment μ w q f t) := by
    funext t
    unfold adjustment residual
    ring
  rw [he, integral_sub (hga.sub' (ha.const_mul _)) (hqa.const_mul _),
    integral_sub hga (ha.const_mul _), integral_const_mul, integral_const_mul,
    hm, hr, mul_zero, mul_zero, sub_zero, sub_zero]

/-- A nonnegative gain with null space precisely the affine profiles
(up to null sets where the weight vanishes). -/
theorem adjustment_gain (hw : Integrable w μ)
    (hqw : Integrable (fun t ↦ q t * w t) μ)
    (hqqw : Integrable (fun t ↦ q t * (q t * w t)) μ)
    (hfw : Integrable (fun t ↦ f t * w t) μ)
    (hqfw : Integrable (fun t ↦ q t * (f t * w t)) μ)
    (hffw : Integrable (fun t ↦ f t * (f t * w t)) μ)
    (hn : gramDet μ w q ≠ 0) (hwpos : ∀ᵐ t ∂μ, 0 < w t) :
    (∫ t, f t * adjustment μ w q f t ∂μ) =
      (∫ t, w t * (residual μ w q f t)^2 ∂μ) ∧
    0 ≤ (∫ t, f t * adjustment μ w q f t ∂μ) ∧
    ((∫ t, f t * adjustment μ w q f t ∂μ) = 0 ↔
      ∀ᵐ t ∂μ, f t = intercept μ w q f + slope μ w q f * q t) := by
  obtain ⟨hm,hr⟩ := adjustment_moments μ w q f hw hqw hqqw hfw hqfw hn
  have ha := adjustment_integrable μ w q f hw hqw hfw
  have hqa : Integrable (fun t ↦ q t * adjustment μ w q f t) μ := by
    convert (hqfw.sub (hqw.const_mul (intercept μ w q f))).sub
      (hqqw.const_mul (slope μ w q f)) using 1
    ext t
    simp only [Pi.sub_apply, adjustment, residual]
    ring
  have hfa : Integrable (fun t ↦ f t * adjustment μ w q f t) μ := by
    convert (hffw.sub (hfw.const_mul (intercept μ w q f))).sub
      (hqfw.const_mul (slope μ w q f)) using 1
    ext t
    simp only [Pi.sub_apply, adjustment, residual]
    ring
  have hg := adjustment_pairing μ w q f f hm hr ha hqa hfa
  simp only [← pow_two] at hg
  have hsq : Integrable (fun t ↦ w t * (residual μ w q f t)^2) μ := by
    convert (hfa.sub (ha.const_mul (intercept μ w q f))).sub
      (hqa.const_mul (slope μ w q f)) using 1
    ext t
    simp only [Pi.sub_apply, adjustment, residual]
    ring
  have hnn : 0 ≤ᵐ[μ] (fun t ↦ w t * (residual μ w q f t)^2) := by
    filter_upwards [hwpos] with t ht
    exact mul_nonneg ht.le (sq_nonneg _)
  refine ⟨hg, hg.symm ▸ integral_nonneg_of_ae hnn, ?_⟩
  rw [hg, integral_eq_zero_iff_of_nonneg_ae hnn hsq]
  constructor
  · intro h
    filter_upwards [h,hwpos] with t ht hwt
    change w t * (residual μ w q f t)^2 = 0 at ht
    have hz := (mul_eq_zero.mp ht).resolve_left hwt.ne'
    have hx := sq_eq_zero_iff.mp hz
    unfold residual at hx
    linarith
  · intro h
    filter_upwards [h] with t ht
    simp [residual, ht]


/-- The Gram condition follows from nonconstancy, without an assumed inverse.
The proof uses strict positivity of the weighted variance. -/
theorem gramDet_pos (hw : Integrable w μ)
    (hqw : Integrable (fun t ↦ q t * w t) μ)
    (hqqw : Integrable (fun t ↦ q t * (q t * w t)) μ)
    (hwpos : ∀ᵐ t ∂μ, 0 < w t) (hμ : 0 < ∫ t, w t ∂μ)
    (hvar : ∀ c : ℝ, ¬ (∀ᵐ t ∂μ, q t = c)) :
    0 < gramDet μ w q := by
  let m := ∫ t, w t ∂μ
  let v := ∫ t, q t * w t ∂μ
  let b := v / m
  have hmb : b*m = v := div_mul_cancel₀ _ hμ.ne'
  have hd : (fun t ↦ w t * (q t-b)^2) =
      (fun t ↦ q t * (q t * w t) - (2*b) * (q t * w t) + b^2 * w t) := by
    funext t
    ring
  have hi : Integrable (fun t ↦ w t * (q t-b)^2) μ := by
    rw [hd]
    exact (hqqw.sub' (hqw.const_mul (2*b))).add (hw.const_mul (b^2))
  have hp : 0 ≤ᵐ[μ] (fun t ↦ w t * (q t-b)^2) := by
    filter_upwards [hwpos] with t ht
    exact mul_nonneg ht.le (sq_nonneg _)
  have hv : 0 < ∫ t, w t * (q t-b)^2 ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hp) ?_
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp he.symm
    apply hvar b
    filter_upwards [hz, hwpos] with t ht hwt
    change w t * (q t-b)^2 = 0 at ht
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left hwt.ne'))
  have ht : (∫ t, w t * (q t-b)^2 ∂μ) =
      (∫ t, q t * (q t * w t) ∂μ) - 2*b*v + b^2*m := by
    rw [hd, integral_add (hqqw.sub' (hqw.const_mul (2*b))) (hw.const_mul (b^2)),
      integral_sub hqqw (hqw.const_mul (2*b)), integral_const_mul,
      integral_const_mul]
  have he : gramDet μ w q = m * ∫ t, w t * (q t-b)^2 ∂μ := by
    rw [ht]
    change m * (∫ t, q t * (q t * w t) ∂μ) - v^2 = _
    rw [← hmb]
    ring
  rw [he]
  exact mul_pos hμ hv

end FreeOrder.Upper
