import FreeOrder.FullInfo.Moments
import Mathlib.Tactic.FieldSimp

/-! # Bounding the Hill--Kertz root by integrated geometric polynomials -/

open MeasureTheory Finset Real
namespace FreeOrder.FullInfo

theorem clockCoordinate_bounds {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ clockCoordinate x ∧ clockCoordinate x ≤ 1 := by
  have hpos := hx.1
  have hl := Real.log_neg hx.1 hx.2
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hh := mul_le_mul_of_nonneg_left h hpos.le
  rw [mul_sub, mul_inv_cancel₀ hpos.ne'] at hh
  unfold clockCoordinate
  constructor
  · linarith
  · exact sub_le_self _ (mul_nonneg hpos.le (by linarith))

noncomputable def priceKernel (c x : ℝ) : ℝ := c / (1 - c * clockCoordinate x)

noncomputable def pricePolynomial (c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ range (n+1), c^(m+1) * clockCoordinate x^m

theorem pricePolynomial_integrable (c : ℝ) (n : ℕ) :
    IntegrableOn (pricePolynomial c n) (Set.Ioo 0 1) := by
  exact integrable_finsetSum _ (fun i _ => (moment_integrable i).const_mul (c^(i+1)))

theorem pricePolynomial_integral (c : ℚ) (n : ℕ) :
    (∫ x in Set.Ioo (0 : ℝ) 1, pricePolynomial c n x) = (priceSum c n : ℝ) := by
  unfold pricePolynomial priceSum
  rw [integral_finsetSum _ (fun i _ => (moment_integrable i).const_mul ((c:ℝ)^(i+1))),
    initialSum_eq, Rat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [integral_const_mul, moment_integral, Rat.cast_mul, Rat.cast_pow]

theorem priceKernel_pos {c x : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < 1 - c * clockCoordinate x := by
  exact sub_pos.mpr ((mul_le_of_le_one_right hc.le (clockCoordinate_bounds hx).2).trans_lt hc')

theorem priceKernel_mono {a b x : ℝ} (ha : 0 < a) (hle : a ≤ b) (hb : b < 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : priceKernel a x ≤ priceKernel b x := by
  rw [priceKernel, priceKernel, div_le_div_iff₀
      (priceKernel_pos ha (hle.trans_lt hb) hx) (priceKernel_pos (ha.trans_le hle) hb hx)]
  linarith

theorem priceKernel_remainder {c x : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    priceKernel c x - pricePolynomial c n x =
      c ^ (n + 2) * clockCoordinate x ^ (n+1) / (1 - c * clockCoordinate x) := by
  have hd := priceKernel_pos hc hc' hx
  have hs : pricePolynomial c n x =
      c * ∑ m ∈ range (n+1), (c * clockCoordinate x)^m := by
    rw [pricePolynomial, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [mul_pow, pow_succ]
    ring
  rw [hs, priceKernel, geom_sum_eq (sub_pos.mp hd).ne, mul_pow,
    show c * clockCoordinate x - 1 = -(1 - c * clockCoordinate x) by ring]
  field_simp
  ring

theorem priceKernel_sandwich {c x : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    pricePolynomial c n x ≤ priceKernel c x ∧
      priceKernel c x ≤ pricePolynomial c n x + c^(n+2)/(1-c) := by
  obtain ⟨h₀,h₁⟩ := clockCoordinate_bounds hx
  have hd := priceKernel_pos hc hc' hx
  constructor
  · rw [← sub_nonneg, priceKernel_remainder hc hc' hx n]
    positivity
  · rw [add_comm, ← sub_le_iff_le_add, priceKernel_remainder hc hc' hx n]
    exact div_le_div₀ (by positivity) (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h₀ h₁))
      (sub_pos.mpr hc')
      (sub_le_sub_left (mul_le_of_le_one_right hc.le h₁) 1)

theorem price_upper_integral (c : ℚ) (n : ℕ) :
    (∫ x in Set.Ioo (0 : ℝ) 1, pricePolynomial c n x + (c:ℝ)^(n+2)/(1-c)) =
      (priceBound c n : ℝ) := by
  rw [integral_add (pricePolynomial_integrable c n) (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)),
      pricePolynomial_integral, setIntegral_const, Real.volume_real_Ioo, sub_zero,
      max_eq_left zero_le_one, one_smul, priceBound]
  push_cast
  rfl

/-- Only the equation defining the competitive constant is required. -/
theorem hillKertz_bracket {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (heq : (∫ x in Set.Ioo (0 : ℝ) 1,
      1 / (c⁻¹ - 1 + x * (1 - Real.log x))) = 1) :
    744/1000 < c ∧ c < 746/1000 := by
  have hker : (∫ x in Set.Ioo (0 : ℝ) 1, priceKernel c x) = 1 := by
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
  have hint : IntegrableOn (priceKernel c) (Set.Ioo (0:ℝ) 1) :=
    Integrable.of_integral_ne_zero (by rw [hker]; norm_num)
  let lo : ℚ := 744/1000
  let hi : ℚ := 746/1000
  have hlo : 0 < (lo:ℝ) ∧ (lo:ℝ) < 1 := by norm_num [lo]
  have hhi : 0 < (hi:ℝ) ∧ (hi:ℝ) < 1 := by norm_num [hi]
  have low : (lo:ℝ) < c := by
    by_contra! h
    have ha : IntegrableOn (fun x => pricePolynomial lo 30 x +
        (lo:ℝ)^(30+2)/(1-lo)) (Set.Ioo (0:ℝ) 1) :=
      (pricePolynomial_integrable lo 30).add (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    have comp := setIntegral_mono_on hint ha measurableSet_Ioo
      (fun _ hx => (priceKernel_mono hc h hlo.2 hx).trans
        (priceKernel_sandwich hlo.1 hlo.2 hx 30).2)
    rw [hker, price_upper_integral] at comp
    have hh : (priceBound lo 30 : ℝ) < 1 := by
      exact_mod_cast price_bound_low_tight
    exact hh.not_ge comp
  have high : c < (hi:ℝ) := by
    by_contra! h
    have comp := setIntegral_mono_on (pricePolynomial_integrable hi 12) hint measurableSet_Ioo
      (fun _ hx => (priceKernel_sandwich hhi.1 hhi.2 hx 12).1.trans
        (priceKernel_mono hhi.1 h hc' hx))
    rw [hker, pricePolynomial_integral] at comp
    have hh : 1 < (priceSum hi 12 : ℝ) := by
      exact_mod_cast price_bound_high_tight
    exact hh.not_ge comp
  simpa [lo,hi] using And.intro low high

end FreeOrder.FullInfo
