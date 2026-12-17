import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-product error in the Poisson approximation

The Taylor argument is applied to a *single* factor, including the
endpoint p=1. No logarithms or lower bound on the positive support are
needed. For Q = ∑ pᵢ² the normalized remainder lies between −Q²/2
and (∑ pᵢ³)/2 uniformly over every finite index set.
-/

noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper.Pooling

def deficit (p : ℝ) : ℝ := 1 - (1-p)*Real.exp p

/-- Positive exponential Taylor coefficients give the sharper direction
needed for the upper bound on the loss of the prophet. -/
theorem deficit_bounds {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) :
    p^2/2 ≤ deficit p ∧ deficit p ≤ p^2/2 + p^3/2 := by
  have he := Real.exp_bound' hp h1 (n := 3) (by decide)
  have hl := Real.sum_le_exp_of_nonneg hp 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at he hl
  have he' : Real.exp p ≤ 1+p+p^2/2+p^3/2 := by
    linarith only [he,pow_nonneg hp 3]
  have hl' : 1+p+p^2/2 ≤ Real.exp p := by linarith only [hl]
  unfold deficit
  constructor
  · linarith only [mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr h1),sq_nonneg (p^2)]
  · linarith only [mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr h1)]

theorem deficit_unit {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ deficit p ∧ deficit p ≤ p^2 ∧ deficit p ≤ 1 := by
  obtain ⟨hl,hu⟩ := deficit_bounds hp h1
  refine ⟨le_trans (by positivity) hl,?_,?_⟩
  · linarith only [hu,mul_le_mul_of_nonneg_left h1 (sq_nonneg p)]
  · exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr h1) (Real.exp_pos p).le)

variable {ι : Type*}

/-- Two Bonferroni bounds, proved by inserting one factor at a time. -/
theorem product_deficit (s : Finset ι) (d : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ d i) (hu : ∀ i ∈ s, d i ≤ 1) :
    let D := ∑ i ∈ s, d i
    let F := 1 - ∏ i ∈ s, (1-d i)
    0 ≤ F ∧ F ≤ 1 ∧ F ≤ D ∧ D-D^2/2 ≤ F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hn hu
    have h := ih hn.2 hu.2
    let D := ∑ j ∈ s, d j
    let F := 1 - ∏ j ∈ s, (1-d j)
    have hh : 0 ≤ F ∧ F ≤ 1 ∧ F ≤ D ∧ D-D^2/2 ≤ F := h
    dsimp only
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have he : 1 - (1-d i)*(∏ j ∈ s, (1-d j)) = F + d i - d i*F := by
      unfold F
      ring
    rw [he]
    refine ⟨?_,?_,?_,?_⟩
    · linarith only [hh.1,mul_le_mul_of_nonneg_left hh.2.1 hn.1]
    · linarith only [mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hh.2.1)]
    · change _ ≤ d i + D
      linarith only [hh.2.2.1,mul_nonneg hn.1 hh.1]
    · change d i + D - (d i+D)^2/2 ≤ _
      linarith only [hh.2.2.2,sq_nonneg (d i),mul_le_mul_of_nonneg_left hh.2.2.1 hn.1]

def cdf (s : Finset ι) (p : ι → ℝ) : ℝ := Real.exp (-(∑ i ∈ s, p i))
def gap (s : Finset ι) (p : ι → ℝ) : ℝ := cdf s p - ∏ i ∈ s, (1-p i)

theorem gap_identity (s : Finset ι) (p : ι → ℝ) :
    gap s p = cdf s p * (1-∏ i ∈ s, (1-deficit (p i))) := by
  have he (i : ι) : 1-deficit (p i) = (1-p i)*Real.exp (p i) := by
    unfold deficit
    ring
  simp_rw [he]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  unfold gap cdf
  rw [Real.exp_neg]
  have hn := (Real.exp_pos (∑ i ∈ s, p i)).ne'
  field_simp

/-- Both sides of the second-order expansion, even when one pᵢ is one. -/
theorem poisson_product (s : Finset ι) (p : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ p i) (h1 : ∀ i ∈ s, p i ≤ 1) :
    let G := cdf s p
    let Q := ∑ i ∈ s, (p i)^2
    let E := gap s p - G * Q/2
    0 ≤ gap s p ∧ gap s p ≤ G * min 1 Q ∧
      -(G * Q^2/2) ≤ E ∧ E ≤ G * (∑ i ∈ s, (p i)^3)/2 := by
  let d := fun i ↦ deficit (p i)
  let D := ∑ i ∈ s, d i
  let Q := ∑ i ∈ s, (p i)^2
  have hd (i : ι) (hi : i ∈ s) := deficit_unit (h0 i hi) (h1 i hi)
  have hb (i : ι) (hi : i ∈ s) := deficit_bounds (h0 i hi) (h1 i hi)
  have hn : 0 ≤ D := Finset.sum_nonneg (fun i h ↦ (hd i h).1)
  have hq : D ≤ Q := Finset.sum_le_sum (fun i h ↦ (hd i h).2.1)
  have hl : Q/2 ≤ D := by
    unfold Q D
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun i h ↦ (hb i h).1)
  have hu : D ≤ Q/2 + (∑ i ∈ s, (p i)^3)/2 := by
    unfold D Q
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i h ↦ (hb i h).2)
  have hG : 0 ≤ cdf s p := (Real.exp_pos _).le
  obtain ⟨hF,hF1,hFD,hDF⟩ := product_deficit s d
    (fun i hi ↦ (hd i hi).1) (fun i hi ↦ (hd i hi).2.2)
  have hsub : Q/2-Q^2/2 ≤ 1 - ∏ i ∈ s, (1-d i) := by
    refine le_trans ?_ hDF
    change Q/2-Q^2/2 ≤ D-D^2/2
    linarith only [hl, pow_le_pow_left₀ hn hq 2]
  dsimp only
  rw [gap_identity]
  refine ⟨mul_nonneg hG hF, mul_le_mul_of_nonneg_left
    (le_min hF1 (hFD.trans hq)) hG,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left hsub hG
    change -(cdf s p * Q^2/2) ≤ cdf s p * (1-∏ i ∈ s, (1-d i)) - cdf s p * Q/2
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left (hFD.trans hu) hG
    change cdf s p * (1-∏ i ∈ s, (1-d i)) - cdf s p * Q/2 ≤ _
    linarith only [h]



/-- Uniform upper remainder on x ≥ a with p i ≤ μ i / a. At fixed a,
the remainder is at most (d / (2*a³)) times the squared mean sum. -/
theorem high_remainder (s : Finset ι) (p μ : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ p i) (h1 : ∀ i ∈ s, p i ≤ 1)
    {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (ht : ∀ i ∈ s, a * p i ≤ μ i)
    (hμ : ∀ i ∈ s, μ i ≤ d) :
    gap s p ≤ cdf s p * (∑ i ∈ s, (p i)^2)/2 +
      (d / (2*a^3)) * ∑ i ∈ s, (μ i)^2 := by
  have hlo := (poisson_product s p h0 h1).2.2.2
  have hG : cdf s p ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Finset.sum_nonneg h0))
  have ht3 : 0 ≤ ∑ i ∈ s, (p i)^3 := Finset.sum_nonneg (fun i hi ↦ pow_nonneg (h0 i hi) 3)
  have hp3 : (∑ i ∈ s, (p i)^3)/2 ≤ (d / (2*a^3)) * ∑ i ∈ s, (μ i)^2 := by
    rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hpos : 0 ≤ a*p i := mul_nonneg ha.le (h0 i hi)
    have hc := mul_le_mul (ht i hi |>.trans (hμ i hi))
      (pow_le_pow_left₀ hpos (ht i hi) 2) (sq_nonneg _) hd
    rw [← mul_div_right_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hc]
  have hh := mul_le_of_le_one_left ht3 hG
  exact sub_le_iff_le_add'.mp (hlo.trans
    ((div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)).trans hp3))

/-- Integral form for the upper range of the prophet comparison. The same
real constant works for every finite number of variables. -/
theorem high_integral (s : Finset ι) (p : ℝ → ι → ℝ) (μ : ι → ℝ)
    {a d : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hd : 0 ≤ d)
    (h0 : ∀ x ∈ Icc a 1, ∀ i ∈ s, 0 ≤ p x i)
    (h1 : ∀ x ∈ Icc a 1, ∀ i ∈ s, p x i ≤ 1)
    (ht : ∀ x ∈ Icc a 1, ∀ i ∈ s, a * p x i ≤ μ i)
    (hμ : ∀ i ∈ s, μ i ≤ d)
    (hi : IntegrableOn (fun x ↦ cdf s (p x) * (∑ i ∈ s, (p x i)^2)/2) (Icc a 1)) :
    (∫ x in Icc a 1, gap s (p x)) ≤
      (∫ x in Icc a 1, cdf s (p x) * (∑ i ∈ s, (p x i)^2)/2) +
      (d / (2*a^3)) * ∑ i ∈ s, (μ i)^2 := by
  let K := (d / (2*a^3)) * ∑ i ∈ s, (μ i)^2
  let f := fun x ↦ cdf s (p x) * (∑ i ∈ s, (p x i)^2)/2
  have hk : 0 ≤ K := mul_nonneg (div_nonneg hd (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hc : IntegrableOn (fun _ : ℝ ↦ K) (Icc a 1) := integrableOn_const
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have H : (∫ x in Icc a 1, gap s (p x)) ≤ ∫ x in Icc a 1, f x + K := by
    refine integral_mono_of_nonneg ?_ (hi.add hc) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (poisson_product s (p x) (h0 x hx) (h1 x hx)).1
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact high_remainder s (p x) μ (h0 x hx) (h1 x hx) ha hd (ht x hx) hμ
  rw [integral_add hi hc,setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le ha1] at H
  exact H.trans (add_le_add_right (mul_le_of_le_one_left hk (by linarith)) _)

end FreeOrder.Upper.Pooling
