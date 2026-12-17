import FreeOrder.Upper.ClockBill

/-! The law of an inspection time, including its reserve atoms. Testing
against bounded measurable functions suffices for the plan's payoff,
reach, and the probability of qualifying before any other clock. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open scoped Classical
namespace FreeOrder.Upper.Clock
open FreeOrder.Upper.Pooling
variable {n : ℕ} {S : Type} [MeasurableSpace S]

structure TimeLaw (T : Fin n → S → ℝ) (ν : Fin n → Measure S) where
  τ : ℝ
  r : Fin n → ℝ
  ρ : Fin n → ℝ → ℝ
  split : τ ∈ Icc (0:ℝ) 1
  reserve : ∀ i, r i ∈ Icc (0:ℝ) 1
  density : ∀ i, IntervalIntegrable (ρ i) volume 0 1
  test : ∀ i (g : ℝ → ℝ), Measurable g → (∀ t, g t ∈ Icc (0:ℝ) 1) →
    (∫ s, g (T i s) ∂ν i) =
      r i*((1-τ)*g (-1)+τ*g 2)+(1-r i)*(∫ t in (0:ℝ)..1, g t*ρ i t)

namespace TimeLaw
variable {T : Fin n → S → ℝ} {ν : Fin n → Measure S} [∀ i, IsProbabilityMeasure (ν i)]
variable (B : TimeLaw T ν) (P : Instance n) (i : Fin n)
variable {a : ℝ} {w : ℝ → ℝ} (hT : ∀ i, Measurable (T i)) (hw : Measurable w)

def draw (ν : Fin n → Measure S) (i : Fin n) := (ν i).prod cutoffLaw
instance draw_prob (i : Fin n) : IsProbabilityMeasure (draw ν i) := by unfold draw; infer_instance

def rate (f : ℝ → ℝ) (t : ℝ) := (1-B.r i)*B.ρ i t*bill P i a w f t

omit [∀ i, IsProbabilityMeasure (ν i)] in
include hw in
theorem rate_int {f : ℝ → ℝ} (hf : Measurable f)
    (hfu : ∀ᵐ x ∂P.law i, f x ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (B.rate P i (a:=a) (w:=w) f) volume 0 1 := by
  have h := (B.density i).const_mul (1-B.r i)
  have hm := h.aestronglyMeasurable
  apply h.mono_fun
  · rw [uIoc_of_le zero_le_one]
    exact hm.mul (bill_meas P i a hw hf).aestronglyMeasurable
  filter_upwards with t
  rw [rate,norm_mul,Real.norm_eq_abs (bill _ _ _ _ _ _),
    abs_of_nonneg (bill_unit P i a (w:=w) hfu t).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (bill_unit P i a (w:=w) hfu t).2

include hT hw in
theorem payment {f : ℝ → ℝ} (hf : Measurable f)
    (hfu : ∀ᵐ x ∂P.law i, f x ∈ Icc (0:ℝ) 1)
    (g : ℝ → ℝ) (hg : Measurable g) (hgu : ∀ t, g t ∈ Icc (0:ℝ) 1) :
    (∫ z, g (T i z.1) * (∫ x, {x | live a w (T i z.1) z.2 x}.indicator f x ∂P.law i)
       ∂draw ν i) =
      g (-1)*((1-B.τ)*B.r i*bill P i a w f (-1)) +
      (∫ t in (0:ℝ)..1, g t * B.rate P i (a:=a) (w:=w) f t) +
      g 2*B.τ*B.r i*bill P i a w f 2 := by
  have hunit (t : ℝ) : g t * bill P i a w f t ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hgu t).1 (bill_unit P i a hfu t).1,
      mul_le_one₀ (hgu t).2 (bill_unit P i a hfu t).1 (bill_unit P i a hfu t).2⟩
  have h := B.test i (fun t => g t * bill P i a w f t) (hg.mul (bill_meas P i a hw hf)) hunit
  have he : (∫ t in (0:ℝ)..1, g t * B.rate P i (a:=a) (w:=w) f t) =
      (1-B.r i) * (∫ t in (0:ℝ)..1, g t * bill P i a w f t * B.ρ i t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [rate]
    ring
  rw [draw,seed_avg P i a _ (hT i) hw hf hfu hg hgu,h,he]
  ring
end TimeLaw
end FreeOrder.Upper.Clock
end
