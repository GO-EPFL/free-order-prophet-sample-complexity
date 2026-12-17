import FreeOrder.Upper.PoissonProduct
import Mathlib.Analysis.Real.Sqrt

/-!
# Uniform pooling loss at the lower end

For x>0 the elementary tail inequality x pᵢ(x) ≤ μᵢ bounds
x ∑pᵢ(x)² by ∑μᵢpᵢ(x). Its integral costs at most ∑μᵢ². A single
split at any t>0 thus bounds the unweighted integral by t+Q/t without
singular integrals or additional moment hypotheses.
-/

noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper.Pooling
variable {ι : Type*} (s : Finset ι) (p : ℝ → ι → ℝ) (μ : ι → ℝ)

def weightedTail (x : ℝ) := ∑ i ∈ s, μ i * p x i

theorem weightedTail_lower (x : ℝ) (hp : ∀ i ∈ s, 0 ≤ p x i)
    (hm : ∀ i ∈ s, x * p x i ≤ μ i) :
    x * (∑ i ∈ s, (p x i)^2) ≤ weightedTail s p μ x := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm i hi) (hp i hi)

theorem weightedTail_integrable {a : ℝ}
    (hi : ∀ i ∈ s, IntegrableOn (fun x ↦ p x i) (Ioc 0 a)) :
    IntegrableOn (weightedTail s p μ) (Ioc 0 a) :=
  integrable_finsetSum _ (fun i h ↦ (hi i h).const_mul (μ i))

theorem weightedTail_integral {a : ℝ}
    (hm : ∀ i ∈ s, 0 ≤ μ i) (hi : ∀ i ∈ s, IntegrableOn (fun x ↦ p x i) (Ioc 0 a))
    (hmean : ∀ i ∈ s, (∫ x in Ioc 0 a, p x i) ≤ μ i) :
    (∫ x in Ioc 0 a, weightedTail s p μ x) ≤ ∑ i ∈ s, (μ i)^2 := by
  unfold weightedTail
  rw [integral_finsetSum _ (fun i h ↦ (hi i h).const_mul (μ i))]
  apply Finset.sum_le_sum
  intro i h
  rw [integral_const_mul,sq]
  exact mul_le_mul_of_nonneg_left (hmean i h) (hm i h)

theorem low_point {x t K r : ℝ} (hx : 0 < x) (ht : 0 < t) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hp : ∀ i ∈ s, 0 ≤ p x i) (h1 : ∀ i ∈ s, p x i ≤ 1)
    (hm : ∀ i ∈ s, x * p x i ≤ μ i)
    (hG : cdf s (p x) ≤ K*(x+r)) :
    gap s (p x) ≤ K*(weightedTail s p μ x +
      r*((Ioc (0:ℝ) t).indicator (fun _ ↦ (1:ℝ)) x + t⁻¹ * weightedTail s p μ x)) := by
  let q := ∑ i ∈ s, (p x i)^2
  let m := min 1 q
  have hq : 0 ≤ q := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hm0 : 0 ≤ m := le_min zero_le_one hq
  have hw := weightedTail_lower s p μ x hp hm
  have hw0 := le_trans (mul_nonneg hx.le hq) hw
  have hmx : x * m ≤ weightedTail s p μ x :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hx.le).trans hw
  have ha : m ≤ (Ioc (0:ℝ) t).indicator (fun _ ↦ (1:ℝ)) x + t⁻¹ * weightedTail s p μ x := by
    by_cases hs : x ≤ t
    · rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) t from ⟨hx, hs⟩)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr ht.le) hw0))
    · rw [indicator_of_notMem (show x ∉ Ioc (0:ℝ) t from fun h ↦ hs h.2),zero_add]
      exact (le_inv_mul_iff₀ ht).mpr
        ((mul_le_mul_of_nonneg_right (le_of_not_ge hs) hm0).trans hmx)
  refine (poisson_product s (p x) hp h1).2.1.trans
    ((mul_le_mul_of_nonneg_right hG hm0).trans ?_)
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hmx (mul_le_mul_of_nonneg_left ha hr)) hK

theorem low_integral_split {a t K r : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hp : ∀ x ∈ Ioc 0 a, ∀ i ∈ s, 0 ≤ p x i) (h1 : ∀ x ∈ Ioc 0 a, ∀ i ∈ s, p x i ≤ 1)
    (hm : ∀ i ∈ s, 0 ≤ μ i) (htail : ∀ x ∈ Ioc 0 a, ∀ i ∈ s, x * p x i ≤ μ i)
    (hi : ∀ i ∈ s, IntegrableOn (fun x ↦ p x i) (Ioc 0 a))
    (hmean : ∀ i ∈ s, (∫ x in Ioc 0 a, p x i) ≤ μ i)
    (hG : ∀ x ∈ Ioc 0 a, cdf s (p x) ≤ K*(x+r)) :
    (∫ x in Ioc 0 a, gap s (p x)) ≤
      K*((∑ i ∈ s, (μ i)^2) + r*(t + t⁻¹ * ∑ i ∈ s, (μ i)^2)) := by
  let W := weightedTail s p μ
  let z := (Ioc (0:ℝ) t).indicator (fun _ ↦ (1:ℝ))
  have hiw := weightedTail_integrable s p μ hi
  have hiz : IntegrableOn z (Ioc 0 a) :=
    (integrable_const (1:ℝ)).indicator measurableSet_Ioc
  have hz : (∫ x in Ioc 0 a, z x) ≤ t := by
    unfold z
    rw [integral_indicator_const _ measurableSet_Ioc,
      measureReal_restrict_apply measurableSet_Ioc,smul_eq_mul,mul_one]
    refine le_trans (measureReal_mono inter_subset_left (by rw [Real.volume_Ioc]; finiteness)) ?_
    rw [Real.volume_real_Ioc_of_le ht.le, sub_zero]
  have hw := weightedTail_integral s p μ hm hi hmean
  have hx : IntegrableOn (fun x ↦ z x + t⁻¹ * W x) (Ioc 0 a) :=
    hiz.add (hiw.const_mul _)
  have hy : IntegrableOn (fun x ↦ W x + r*(z x + t⁻¹ * W x)) (Ioc 0 a) :=
    hiw.add (hx.const_mul _)
  calc
    _ ≤ ∫ x in Ioc 0 a, K*(W x+r*(z x+t⁻¹*W x)) := by
      refine integral_mono_of_nonneg ?_ (hy.const_mul _) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx'
        exact (poisson_product s _ (hp x hx') (h1 x hx')).1
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx'
        exact low_point s p μ hx'.1 ht hK hr (hp x hx') (h1 x hx') (htail x hx')
          (hG x hx')
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hiw (hx.const_mul _),integral_const_mul,
        integral_add hiz (hiw.const_mul _),integral_const_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hw
        (mul_le_mul_of_nonneg_left (add_le_add hz
          (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr ht.le))) hr)) hK



/-- Optimize the split, including the case of zero squared mass.
The mixed term is paid by a quarter of F, just as in the paper. -/
theorem low_integral {a K F : ℝ} (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hp : ∀ x ∈ Ioc 0 a, ∀ i ∈ s, 0 ≤ p x i) (h1 : ∀ x ∈ Ioc 0 a, ∀ i ∈ s, p x i ≤ 1)
    (hm : ∀ i ∈ s, 0 ≤ μ i) (htail : ∀ x ∈ Ioc 0 a, ∀ i ∈ s, x * p x i ≤ μ i)
    (hi : ∀ i ∈ s, IntegrableOn (fun x ↦ p x i) (Ioc 0 a))
    (hmean : ∀ i ∈ s, (∫ x in Ioc 0 a, p x i) ≤ μ i)
    (hG : ∀ x ∈ Ioc 0 a, cdf s (p x) ≤ K*(x+Real.sqrt F)) :
    (∫ x in Ioc 0 a, gap s (p x)) ≤
      F/4 + (K+4*K^2) * (∑ i ∈ s, (μ i)^2) := by
  let Q := ∑ i ∈ s, (μ i)^2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hz : Q = 0
  · have hzero (x : ℝ) (hx : x ∈ Ioc 0 a) (i : ι) (hi' : i ∈ s) : p x i = 0 := by
      have hm2 : (μ i)^2 ≤ Q :=
        Finset.single_le_sum (f := fun i ↦ (μ i)^2) (fun _ _ ↦ sq_nonneg _) hi'
      have hmi : μ i = 0 := sq_eq_zero_iff.mp
        (le_antisymm (hm2.trans hz.le) (sq_nonneg _))
      have hxi := htail x hx i hi'
      rw [hmi] at hxi
      exact le_antisymm (nonpos_of_mul_nonpos_right hxi hx.1) (hp x hx i hi')
    have hgap : (∫ x in Ioc 0 a, gap s (p x)) = 0 := by
      calc
        _ = ∫ _ in Ioc 0 a, (0:ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro x hx
          have hpi := hzero x hx
          have hprod : (∏ i ∈ s, (1 - p x i)) = 1 :=
            Finset.prod_eq_one (fun i h ↦ by rw [hpi i h,sub_zero])
          change gap s (p x) = 0
          unfold gap cdf
          rw [Finset.sum_eq_zero hpi,neg_zero,Real.exp_zero,hprod,sub_self]
        _ = 0 := by simp
    change _ ≤ F/4 + (K+4*K^2)*Q
    rw [hgap,hz,mul_zero,add_zero]
    positivity
  have ht : 0 < Real.sqrt Q := Real.sqrt_pos.mpr (lt_of_le_of_ne hQ (Ne.symm hz))
  have hinv : (Real.sqrt Q)⁻¹ * Q = Real.sqrt Q := by
    calc
      _ = (Real.sqrt Q)⁻¹ * (Real.sqrt Q * Real.sqrt Q) := by rw [Real.mul_self_sqrt hQ]
      _ = _ := inv_mul_cancel_left₀ ht.ne' _
  have hmain := low_integral_split s p μ ht hK (Real.sqrt_nonneg F) hp h1 hm htail hi hmean hG
  refine hmain.trans ?_
  change K*(Q + Real.sqrt F*(Real.sqrt Q + (Real.sqrt Q)⁻¹ * Q)) ≤ F/4 + (K+4*K^2)*Q
  rw [hinv]
  have hs := sq_nonneg (Real.sqrt F / 2 - 2*K*Real.sqrt Q)
  have he : (Real.sqrt F / 2 - 2*K*Real.sqrt Q)^2 =
      (Real.sqrt F)^2/4 + 4*K^2*(Real.sqrt Q)^2 - 2*K*Real.sqrt Q*Real.sqrt F := by ring
  rw [he, Real.sq_sqrt hF, Real.sq_sqrt hQ] at hs
  linarith only [hs]

end FreeOrder.Upper.Pooling
