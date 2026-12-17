import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Survival and conditional reach in a preassigned order

The index set is an arbitrary finite set. The functions c and D are respectively
the probabilities of an initial cap and of a main qualification before time t.
They are disjoint for a given label. The product model below is the survival
formula for independently sampled placements and independent live values.
-/

noncomputable section
open MeasureTheory
namespace FreeOrder.Upper

variable {ι Ω : Type*} [DecidableEq ι]

def survival (s : Finset ι) (c : ι → ℝ) (D : ι → Ω → ℝ) (t : Ω) : ℝ :=
  ∏ i ∈ s, (1 - c i - D i t)

theorem survival_erase {s : Finset ι} {i : ι} (hi : i ∈ s) (c : ι → ℝ)
    (D : ι → Ω → ℝ) (t : Ω) :
    survival s c D t = survival (s.erase i) c D t * (1 - c i - D i t) :=
  (Finset.prod_erase_mul s (fun j ↦ 1 - c j - D j t) hi).symm

theorem reach_correction {s : Finset ι} {i : ι} (hi : i ∈ s) (c : ι → ℝ)
    (D : ι → Ω → ℝ) (t : Ω) (ρ : ℝ) :
    ρ * survival (s.erase i) c D t - survival s c D t =
      survival s c D t * (ρ - 1) +
      ρ * survival (s.erase i) c D t * (c i + D i t) := by
  rw [survival_erase hi c D t]
  ring

/-- Bellman residual at a main inspection. This version, unlike a ratio of
reaches, also handles zero survival exactly. -/
theorem main_residual {s : Finset ι} {i : ι} (hi : i ∈ s) (c : ι → ℝ)
    (D : ι → Ω → ℝ) (t : Ω) (ρ r U h : ℝ) :
    (1-r) * ρ * survival (s.erase i) c D t * U - survival s c D t * h =
      -(survival s c D t * (h-U)) +
      survival (s.erase i) c D t * (ρ-1 + D i t + c i) * U -
      r * survival (s.erase i) c D t * ρ * U := by
  rw [survival_erase hi c D t]
  ring

theorem main_residual_sum (s : Finset ι) (c : ι → ℝ)
    (D : ι → Ω → ℝ) (t : Ω) (ρ r U h : ι → ℝ) :
    (∑ i ∈ s, (1 - r i) * ρ i * survival (s.erase i) c D t * U i) -
      survival s c D t * ∑ i ∈ s, h i =
      -(survival s c D t * ∑ i ∈ s, (h i - U i)) +
      (∑ i ∈ s, survival (s.erase i) c D t * (ρ i-1+D i t+c i)*U i) -
      ∑ i ∈ s, r i * survival (s.erase i) c D t * ρ i * U i := by
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ main_residual hi c D t (ρ i) (r i) (U i) (h i)

/-- The gain from omitting one's own qualification, at a fixed time, pays
for the part of the tilt proportional to the cumulative hazard. -/
theorem reach_base_point {u q qmin ρ β A avg α c D : ℝ}
    (hu : q ≤ u) (hq : qmin ≤ q) (hm : 0 ≤ qmin)
    (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hα : 0 ≤ α)
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hpay : α*A ≤ ρ*D)
    (hprod : q = u * (1-c-D)) :
    (α+β)*qmin*A - β*avg*q + q * (ρ - 1 - β*(A-avg)) ≤ ρ*u - q := by
  have hqD := mul_le_mul_of_nonneg_right hu (mul_nonneg hρ hD)
  have h1 := mul_le_mul_of_nonneg_left hpay (hm.trans hq)
  have h2 := mul_le_mul_of_nonneg_right hq (mul_nonneg hα hA)
  have h3 := mul_le_mul_of_nonneg_right hq (mul_nonneg hβ hA)
  have h4 := mul_nonneg (mul_nonneg hρ ((hm.trans hq).trans hu)) hc
  have h5 := congrArg (fun z : ℝ ↦ ρ * z) hprod
  linarith only [h1,h2,h3,h4,h5,hqD]

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- If the projected change is orthogonal to qStar, its contribution to
reach is bounded by the *difference* from qStar times its L¹ norm. -/
theorem reach_error_integral {q qStar ψ : Ω → ℝ} {ε : ℝ}
    (horth : (∫ t, qStar t * ψ t ∂μ) = 0)
    (h1 : Integrable (fun t ↦ q t * ψ t) μ)
    (h2 : Integrable (fun t ↦ qStar t * ψ t) μ)
    (hψ : Integrable ψ μ) (hclose : ∀ᵐ t ∂μ, |q t - qStar t| ≤ ε) :
    |∫ t, q t * ψ t ∂μ| ≤ ε * ∫ t, |ψ t| ∂μ := by
  calc
    _ = |∫ t, q t * ψ t - qStar t * ψ t ∂μ| := by rw [integral_sub h1 h2, horth, sub_zero]
    _ ≤ ∫ t, |q t * ψ t - qStar t * ψ t| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ t, ε * |ψ t| ∂μ := by
      apply integral_mono_ae (h1.sub' h2).abs (hψ.abs.const_mul ε)
      filter_upwards [hclose] with t ht
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    _ = _ := integral_const_mul _ _

/-- A general prefix comparison for the reach of an assigned label.
Take μ to be Lebesgue measure restricted to J and f to be the conditional
reach density. The leading bracket is the positive coefficient in Section 5.
-/
theorem reach_prefix {f q qStar ψ A : Ω → ℝ} {ε β α avg qmin j K : ℝ}
    (horth : (∫ t, qStar t * ψ t ∂μ) = 0)
    (h1 : Integrable (fun t ↦ q t * ψ t) μ)
    (h2 : Integrable (fun t ↦ qStar t * ψ t) μ)
    (hψ : Integrable ψ μ) (hcl : ∀ᵐ t ∂μ, |q t - qStar t| ≤ ε)
    (hε : 0 ≤ ε)
    (hf : Integrable f μ) (hq : Integrable q μ) (ha : Integrable A μ)
    (havg : (∫ t, A t ∂μ) = j * avg)
    (herr : (∫ t, |ψ t| ∂μ) ≤ K * avg)
    (hpt : ∀ᵐ t ∂μ, (α+β)*qmin*A t - β*avg*q t + q t * ψ t ≤ f t - q t) :
    ((α+β)*qmin*j - β*(∫ t, q t ∂μ) - ε*K) * avg ≤
      (∫ t, f t ∂μ) - ∫ t, q t ∂μ := by
  have hb := (abs_le.mp ((reach_error_integral horth h1 h2 hψ hcl).trans
    (mul_le_mul_of_nonneg_left herr hε))).1
  have hg := integral_mono_ae
    (((ha.const_mul ((α+β)*qmin)).sub' (hq.const_mul (β*avg))).add h1)
    (hf.sub' hq) hpt
  rw [integral_add' ((ha.const_mul _).sub' (hq.const_mul _)) h1,
    integral_sub (ha.const_mul _) (hq.const_mul _), integral_sub hf hq,
    integral_const_mul, integral_const_mul, havg] at hg
  linarith only [hb,hg]

theorem limiting_reach_margin {C : ℝ} (hC : C ≤ 3/4) :
    1/20 ≤ (1+2/5)*(1-C) - (2/5)*C := by linarith

/-- Reserve reach uses a union bound for earlier terminal placements.
The estimate is exact for the split probability in Section 6. -/
theorem reserve_reach_margin {C ξ early late err : ℝ}
    (hC : 0 ≤ C) (hC1 : C ≤ 1) (hξ : 0 < ξ)
    (hτ : (1-C)/(C+ξ) ≤ 1) (hi : 1-err ≤ early)
    (ht : 1-C-ξ/2 ≤ late) (he : err ≤ (1-C)/(C+ξ)*ξ/2) (he0 : 0 ≤ err) :
    C ≤ (1 - (1-C)/(C+ξ))*early + (1-C)/(C+ξ)*late := by
  let τ := (1-C)/(C+ξ)
  have hp : 0 < C+ξ := add_pos_of_nonneg_of_pos hC hξ
  have hn : 0 ≤ τ := div_nonneg (sub_nonneg.mpr hC1) hp.le
  have hv : τ*(C+ξ) = 1-C := div_mul_cancel₀ _ hp.ne'
  have hb := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hτ)
  have hlen := mul_le_mul_of_nonneg_left ht hn
  change err ≤ τ * ξ / 2 at he
  change (1-τ)*(1-err) ≤ (1-τ)*early at hb
  change C ≤ (1-τ)*early + τ*late
  linarith only [he, hb, hlen, hv, mul_nonneg hn he0]

end FreeOrder.Upper
