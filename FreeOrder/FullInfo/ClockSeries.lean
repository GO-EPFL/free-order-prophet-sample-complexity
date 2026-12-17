import FreeOrder.FullInfo.Price
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# From the clock's logarithm to a finite polynomial

The comparison allows a loss of one full geometric tail in estimating
the logarithm. The last harmonic number supplies the compensating term.
-/

open MeasureTheory Finset Real
namespace FreeOrder.FullInfo
noncomputable section

def logPrefix (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, x^(i+1) / ((i:ℝ)+1)

def hNumber (n : ℕ) : ℝ := (harmonic n : ℝ)

theorem hNumber_succ (n : ℕ) : hNumber (n+1) = hNumber n + 1 / ((n:ℝ)+1) := by
  unfold hNumber harmonic
  rw [initialSum]
  push_cast
  rfl

theorem hNumber_mono : Monotone hNumber := by
  apply monotone_nat_of_le_succ
  intro n
  rw [hNumber_succ]
  exact le_add_of_nonneg_right (by positivity)

theorem hNumber_ge (n : ℕ) (hn : 2 ≤ n) : 3/2 ≤ hNumber n := by
  refine le_trans (b := hNumber 2) ?_ (hNumber_mono hn)
  have hz : hNumber 0 = 0 := by simp [hNumber, harmonic, initialSum]
  change 3 / 2 ≤ hNumber (0+1+1)
  rw [hNumber_succ, hNumber_succ, hz]
  norm_num

theorem logPrefix_sandwich {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (n : ℕ) :
    logPrefix x n ≤ -Real.log (1-x) ∧
    -Real.log (1-x) ≤ logPrefix x n + x^(n+1)/(1-x) := by
  have hh : |x| < 1 := by rwa [abs_of_nonneg hx]
  constructor
  · exact sum_le_hasSum (range n) (fun i _ => by positivity)
      (Real.hasSum_pow_div_log_of_abs_lt_one hh)
  · have a := Real.abs_log_sub_add_sum_range_le hh n
    rw [abs_of_nonneg hx] at a
    unfold logPrefix
    linarith [(abs_le.mp a).1]

def harmonicPrefix (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, x^(i+1) * hNumber (i+1)

theorem harmonicPrefix_identity (x : ℝ) (n : ℕ) :
    logPrefix x n = (1-x)*harmonicPrefix x n + x^(n+1)*hNumber n := by
  induction n with
  | zero => simp [harmonicPrefix, hNumber, harmonic, initialSum, logPrefix]
  | succ n ih =>
    have hs : harmonicPrefix x (n+1) = harmonicPrefix x n + x^(n+1) * hNumber (n+1) :=
      Finset.sum_range_succ _ _
    rw [logPrefix, Finset.sum_range_succ, ← logPrefix, ih, hs, hNumber_succ, pow_succ x (n+1)]
    ring

def gainPolynomial (c t : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, c^(i+2) * t^(i+1) *
    ((1 + (2/5:ℝ) * c) * hNumber (i+1) - (1+(2/5:ℝ)) / ((i:ℝ)+1))

def gainIntegrand (c t : ℝ) : ℝ :=
  c * ((1 + (2/5:ℝ)*c) * (-Real.log (1-c*t)) / (1-c*t) -
    (1+(2/5:ℝ)) * (-Real.log (1-c*t)))

theorem gainPolynomial_eq (c t : ℝ) (n : ℕ) :
    gainPolynomial c t n = c * ((1 + (2/5:ℝ) * c)*harmonicPrefix (c*t) n -
      (1+(2/5:ℝ)) * logPrefix (c*t) n) := by
  rw [gainPolynomial, harmonicPrefix, logPrefix, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, pow_succ c (i+1)]
  ring

theorem gainPolynomial_le {c t : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    gainPolynomial c t n ≤ gainIntegrand c t := by
  have hx := mul_nonneg hc ht.1
  have hx' := (mul_le_of_le_one_right hc ht.2).trans_lt hc'
  have hd := sub_pos.mpr hx'
  obtain ⟨hl,hu⟩ := logPrefix_sandwich hx hx' n
  have ha : 0 ≤ 1 + (2/5:ℝ)*c := by positivity
  have hH : (1+(2/5:ℝ)) ≤ (1+(2/5:ℝ)*c)*hNumber n := by
    nlinarith [hNumber_ge n hn]
  rw [gainPolynomial_eq, gainIntegrand]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl ha) hd.le
  have h2 := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 1+2/5 by norm_num)
  refine le_trans ?_ (sub_le_sub h1 h2)
  rw [harmonicPrefix_identity]
  have h3 := mul_le_mul_of_nonneg_right hH (pow_nonneg hx (n+1))
  field_simp
  linarith

theorem gainPolynomial_integrable (c : ℝ) (n : ℕ) :
    IntegrableOn (fun y => gainPolynomial c (clockCoordinate y) n) (Set.Ioo 0 1) := by
  apply integrable_finsetSum
  intro i _
  exact ((moment_integrable (i+1)).const_mul (c^(i+2))).mul_const _

theorem gainPolynomial_integral (c : ℚ) (n : ℕ) :
    (∫ y : ℝ in Set.Ioo 0 1, gainPolynomial c (clockCoordinate y) n) =
      (gainSum c (2/5) n : ℝ) := by
  unfold gainPolynomial gainSum
  rw [integral_finsetSum _ (fun i _ =>
    ((moment_integrable (i+1)).const_mul ((c:ℝ)^(i+2))).mul_const
      ((1+(2/5:ℝ)*c)*hNumber (i+1) - (1+(2/5:ℝ))/((i:ℝ)+1))), initialSum_eq, Rat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [integral_mul_const, integral_const_mul, moment_integral, hNumber]
  push_cast
  rfl


theorem gainPolynomial_mono {c d t : ℝ} (hc : 37/50 ≤ c) (hle : c ≤ d) (hd : d < 1)
    (ht : 0 ≤ t) (n : ℕ) : gainPolynomial c t n ≤ gainPolynomial d t n := by
  have hc0 : 0 ≤ c := by linarith
  have hd0 := hc0.trans hle
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = 0
  · subst i
    have h1 : hNumber 1 = 1 := by norm_num [hNumber,harmonic,initialSum]
    have hsq : d^2 * (1-d) ≤ c^2 * (1-c) := by
      have hd' : 37/50 ≤ d := hc.trans hle
      have ha : c + d ≤ c^2 + c*d + d^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd'),
                   sq_nonneg (c-37/50),sq_nonneg (d-37/50)]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hle)]
    rw [h1]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hsq ht]
  · have hi2 : 2 ≤ i+1 := by omega
    have hh := hNumber_ge (i+1) hi2
    have hhp : 0 ≤ hNumber (i+1) := by linarith
    have hq : (1+(2/5:ℝ))/((i:ℝ)+1) ≤ 1+2/5 := by
      apply div_le_self (by norm_num)
      simp
    have hh' : 0 ≤ (1+(2/5:ℝ)*c)*hNumber (i+1) - (1+(2/5:ℝ))/((i:ℝ)+1) := by
      nlinarith [mul_nonneg hc0 hhp]
    have hcmp := mul_le_mul_of_nonneg_right hle hhp
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hle _) (pow_nonneg ht _))
      (by linarith) hh' (by positivity)

theorem clockCoordinate_continuous : Continuous clockCoordinate := by
  have h : clockCoordinate = (fun x : ℝ => 1 - (x - x * Real.log x)) := by
    funext x
    unfold clockCoordinate
    ring
  rw [h]
  exact continuous_const.sub (continuous_id.sub Real.continuous_mul_log)

theorem gainIntegrand_integrable {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    IntegrableOn (fun y => gainIntegrand c (clockCoordinate y)) (Set.Ioo 0 1) := by
  have hapos (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 < 1 - c * clockCoordinate x := by
    rcases hx.1.eq_or_lt with he|hl
    · subst x
      simpa [clockCoordinate] using sub_pos.mpr hc'
    rcases hx.2.eq_or_lt with he|hh
    · subst x
      simp [clockCoordinate]
    exact priceKernel_pos hc hc' ⟨hl,hh⟩
  have h1 : ContinuousOn (fun x => 1 - c * clockCoordinate x) (Set.Icc (0:ℝ) 1) :=
    (continuous_const.sub (continuous_const.mul clockCoordinate_continuous)).continuousOn
  have h2 := h1.log (fun x hx => (hapos x hx).ne')
  have h3 : ContinuousOn (fun y => gainIntegrand c (clockCoordinate y)) (Set.Icc 0 1) := by
    unfold gainIntegrand
    exact continuousOn_const.mul (((continuousOn_const.mul h2.neg).div h1
      (fun x hx => (hapos x hx).ne')).sub (continuousOn_const.mul h2.neg))
  exact h3.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem analytic_gain_bound {c : ℝ} (hc : 37/50 ≤ c) (hc' : c < 1) :
    1939/10000 < ∫ y : ℝ in Set.Ioo 0 1, gainIntegrand c (clockCoordinate y) := by
  let l : ℚ := 37/50
  have hlt : (l:ℝ) ≤ c := by norm_num [l]; exact hc
  have h0 : 0 < c := by linarith
  have hcmp := setIntegral_mono_on (gainPolynomial_integrable (l:ℝ) 20)
    (gainIntegrand_integrable h0 hc') measurableSet_Ioo (fun x hx =>
    (gainPolynomial_mono (by norm_num [l]) hlt hc' (clockCoordinate_bounds hx).1 20).trans
      (gainPolynomial_le h0.le hc' (clockCoordinate_bounds hx) (by decide)))
  rw [gainPolynomial_integral] at hcmp
  refine lt_of_lt_of_le ?_ hcmp
  have hreal := (Rat.cast_lt (K := ℝ)).mpr gain_bound
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at hreal
  exact hreal

def logRemainderBound (x : ℚ) (n : ℕ) : ℚ :=
  (initialSum (fun j => x ^ (j+1) / ((j+1 : ℕ) : ℚ)) n + x^(n+1)/(1-x) - 1)/2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem logRemainderBound_cert : logRemainderBound (3/4) 60 < 1932/10000 := by
  decide +kernel

theorem logRemainderBound_cast (x : ℚ) (n : ℕ) :
    (logPrefix x n + (x:ℝ)^(n+1)/(1-x) - 1)/2 =
      (logRemainderBound x n : ℝ) := by
  rw [logRemainderBound, initialSum_eq, logPrefix]
  push_cast
  rfl

theorem analytic_loss_bound {c : ℝ} (hc : c ≤ 3/4) :
    (-Real.log (1-c)-1)/2 < 1932/10000 := by
  let u : ℚ := 3/4
  have hu : 0 < (u:ℝ) ∧ (u:ℝ) < 1 := by norm_num [u]
  have hcu : c ≤ (u:ℝ) := by norm_num [u]; exact hc
  have hs := (logPrefix_sandwich hu.1.le hu.2 60).2
  have hl := Real.log_le_log (sub_pos.mpr hu.2) (sub_le_sub_left hcu 1)
  have hf : (logRemainderBound u 60 : ℝ) < 1932/10000 := by
    have hreal := (Rat.cast_lt (K := ℝ)).mpr logRemainderBound_cert
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at hreal
    exact hreal
  rw [← logRemainderBound_cast] at hf
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sub_le_sub (le_trans (neg_le_neg hl) hs) le_rfl) (by norm_num)) hf

/-- The normalized gain in the Hill--Kertz coordinate strictly exceeds the loss.
The hypothesis is exactly the interval already proved from the root equation. -/
theorem analytic_clock_margin {c : ℝ} (hc : 37/50 ≤ c) (hc' : c ≤ 3/4) :
    7/10000 < (∫ y : ℝ in Set.Ioo 0 1, gainIntegrand c (clockCoordinate y)) -
      (-Real.log (1-c)-1)/2 := by
  have hg := analytic_gain_bound hc (by linarith)
  have hl := analytic_loss_bound hc'
  linarith only [hg, hl]

theorem clock_margin_of_equation {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (heq : (∫ x in Set.Ioo (0 : ℝ) 1, 1 / (c⁻¹ - 1 + x * (1 - Real.log x))) = 1) :
    7/10000 < (∫ y : ℝ in Set.Ioo 0 1, gainIntegrand c (clockCoordinate y)) -
      (-Real.log (1-c)-1)/2 := by
  obtain ⟨hlo,hhi⟩ := hillKertz_bracket hc hc' heq
  exact analytic_clock_margin (by linarith) (by linarith)


end
end FreeOrder.FullInfo
