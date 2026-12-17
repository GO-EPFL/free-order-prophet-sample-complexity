import FreeOrder.Model.Policy
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Testing bounds for observations from a common law

The interior modification in the lower bound has bounded likelihood
ratio. We use its second moment rather than square-root affinity.
Tensorization applies directly to the actual nested reservoir and the
private seed used by a free-order learner.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Lower
open FreeOrder.Model

/-- A density for μ relative to ν whose second moment is at most exp(r). -/
structure Likelihood {α : Type*} [MeasurableSpace α] (μ ν : Measure α) (r : ℝ) where
  f : α → ℝ
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f ν
  sqIntegrable : Integrable (fun x => f x ^ 2) ν
  density : μ = ν.withDensity (fun x => ENNReal.ofReal (f x))
  moment : ∫ x, f x ^ 2 ∂ν ≤ Real.exp r

namespace Likelihood

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} {μ' ν' : Measure β} {r r' : ℝ}

def refl (μ : Measure α) [IsProbabilityMeasure μ] : Likelihood μ μ 0 where
  f := fun _ => 1
  measurable := measurable_const
  nonneg := fun _ => zero_le_one
  integrable := integrable_const _
  sqIntegrable := integrable_const _
  density := by simp
  moment := by simp

theorem event (L : Likelihood μ ν r) {s : Set α} (hs : MeasurableSet s) :
    μ s = ENNReal.ofReal (∫ x in s, L.f x ∂ν) := by
  calc
    μ s = (ν.withDensity (fun x => ENNReal.ofReal (L.f x))) s :=
      congrArg (fun m₀ : Measure α => m₀ s) L.density
    _ = _ := by
      rw [withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal L.integrable.integrableOn
        (Filter.Eventually.of_forall L.nonneg)]

theorem event_real (L : Likelihood μ ν r) {s : Set α} (hs : MeasurableSet s) :
    μ.real s = ∫ x in s, L.f x ∂ν := by
  rw [measureReal_def, L.event hs, ENNReal.toReal_ofReal (integral_nonneg L.nonneg)]

def prod [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (L : Likelihood μ ν r) (L' : Likelihood μ' ν' r') :
    Likelihood (μ.prod μ') (ν.prod ν') (r+r') where
  f := fun z => L.f z.1 * L'.f z.2
  measurable := (L.measurable.comp measurable_fst).mul (L'.measurable.comp measurable_snd)
  nonneg := fun z => mul_nonneg (L.nonneg _) (L'.nonneg _)
  integrable := L.integrable.mul_prod L'.integrable
  sqIntegrable := by
    simp only [mul_pow]
    exact L.sqIntegrable.mul_prod L'.sqIntegrable
  density := by
    calc
      _ = (ν.withDensity (fun x => ENNReal.ofReal (L.f x))).prod
            (ν'.withDensity (fun y => ENNReal.ofReal (L'.f y))) :=
        congrArg₂ Measure.prod L.density L'.density
      _ = _ := by
        rw [prod_withDensity L.measurable.ennreal_ofReal L'.measurable.ennreal_ofReal]
        simp only [ENNReal.ofReal_mul (L.nonneg _)]
  moment := by
    simp only [mul_pow, Real.exp_add]
    rw [integral_prod_mul (fun x => L.f x ^ 2) (fun y => L'.f y ^ 2)]
    exact mul_le_mul L.moment L'.moment (integral_nonneg (fun x => sq_nonneg _))
      (Real.exp_pos _).le

def power [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : Likelihood μ ν r) (k : ℕ) :
    Likelihood (Measure.pi (fun _ : Fin k => μ)) (Measure.pi (fun _ : Fin k => ν))
      (k*r) := by
  let f : (Fin k → α) → ℝ := fun x => ∏ i, L.f (x i)
  have hfi : Integrable f (Measure.pi (fun _ : Fin k => ν)) :=
    Integrable.fintype_prod (f := fun _ => L.f) (fun _ => L.integrable)
  have hfp (x : Fin k → α) : 0 ≤ f x :=
    Finset.prod_nonneg (fun _ _ => L.nonneg _)
  refine ⟨f,Finset.measurable_prod _ (fun i _ => L.measurable.comp (measurable_pi_apply i)),
    hfp,hfi,?_,?_,?_⟩
  · simp only [f, ← Finset.prod_pow]
    exact Integrable.fintype_prod (f := fun _ x => L.f x ^ 2) (fun _ => L.sqIntegrable)
  · apply Measure.pi_eq
    intro s hs
    have hm := MeasurableSet.univ_pi hs
    have hprod (x : Fin k → α) : (univ.pi s).indicator f x =
        ∏ i, (s i).indicator L.f (x i) := by
      by_cases hx : x ∈ univ.pi s
      · rw [indicator_of_mem hx]
        exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm
      · rw [indicator_of_notMem hx]
        have hex : ∃ i, x i ∉ s i := by
          simpa only [Set.mem_pi, mem_univ, forall_true_left, not_forall] using hx
        obtain ⟨i,hi⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
    rw [withDensity_apply _ hm, ← ofReal_integral_eq_lintegral_ofReal hfi.integrableOn
      (Filter.Eventually.of_forall hfp), ← integral_indicator hm]
    simp_rw [hprod]
    rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
    · apply Finset.prod_congr rfl
      intro i _
      rw [integral_indicator (hs i), L.event (hs i)]
    · intro i _
      rw [integral_indicator (hs i)]
      exact integral_nonneg L.nonneg
  · simp only [f, ← Finset.prod_pow, Real.exp_nat_mul]
    rw [integral_fintype_prod_eq_pow (fun x => L.f x ^ 2), Fintype.card_fin]
    exact pow_le_pow_left₀ (integral_nonneg (fun x => sq_nonneg _)) L.moment k

/-- No measurable-event supremum or countability restriction on the seed is needed. -/
theorem event_distance [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : Likelihood μ ν r) {η : ℝ} (hη : 0 < η) (hr : Real.exp r ≤ 1+η^2)
    (s : Set α) (hs : MeasurableSet s) : μ.real s ≤ ν.real s + η := by
  have hmean : (∫ x, L.f x ∂ν) = 1 := by simpa using (L.event_real MeasurableSet.univ).symm
  let q := fun x => (L.f x - 1)^2
  have hq : q = fun x => L.f x ^ 2 - 2 * L.f x + 1 := by
    funext x
    unfold q
    ring
  have hiq : Integrable q ν := by
    rw [hq]
    exact (L.sqIntegrable.sub (L.integrable.const_mul _)).add (integrable_const _)
  have hlu : (∫ x, q x ∂ν) ≤ η^2 := by
    have hsub : Integrable (fun x => L.f x ^ 2 - 2 * L.f x) ν :=
      L.sqIntegrable.sub (L.integrable.const_mul (2:ℝ))
    rw [hq, integral_add hsub (integrable_const (1:ℝ)),
      integral_sub L.sqIntegrable (L.integrable.const_mul (2:ℝ)), integral_const_mul, hmean,
      integral_const, probReal_univ, one_smul]
    linarith [L.moment]
  have hpoint : ∀ x, 2*η*(s.indicator L.f x - s.indicator (fun _ => (1:ℝ)) x) ≤
      q x + η^2 := by
    intro x
    by_cases h : x ∈ s
    · simp only [indicator_of_mem h, q]
      nlinarith only [sq_nonneg (L.f x - 1 - η)]
    · simp only [indicator_of_notMem h, q]
      nlinarith only [sq_nonneg (L.f x - 1), sq_nonneg η]
  have hit := L.integrable.indicator hs
  have hio := (integrable_const (μ := ν) (1:ℝ)).indicator hs
  have hc := integral_mono ((hit.sub hio).const_mul (2*η))
    (hiq.add (integrable_const (η^2))) hpoint
  change (∫ x, 2*η*(s.indicator L.f x - s.indicator (fun _ => (1:ℝ)) x) ∂ν) ≤
      (∫ x, q x + η^2 ∂ν) at hc
  rw [integral_const_mul, integral_sub hit hio, integral_indicator hs, ← L.event_real hs,
    integral_indicator_const _ hs, smul_eq_mul, mul_one, integral_add hiq (integrable_const _),
    integral_const, probReal_univ, one_smul] at hc
  apply le_of_mul_le_mul_left _ hη
  nlinarith only [hc, hlu]

end Likelihood

/-- Tensorization for exactly the live offers, k observations of each label,
and an independent learner seed. -/
theorem iid_transcript_distance {n k : ℕ} (P₀ P₁ : Instance n)
    {μ₀ μ₁ : Measure ℝ} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hi₀ : ∀ i, P₀.law i = μ₀) (hi₁ : ∀ i, P₁.law i = μ₁)
    {S : Type} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    {r η : ℝ} (L : Likelihood μ₀ μ₁ r) (hη : 0 < η)
    (hinfo : Real.exp ((n:ℝ)*(k+1)*r) ≤ 1 + η^2)
    (s : Set (Values n × Reservoir n k × S)) (hs : MeasurableSet s) :
    (P₀.valuesLaw.prod ((P₀.reservoirLaw k).prod ν)).real s ≤
      (P₁.valuesLaw.prod ((P₁.reservoirLaw k).prod ν)).real s + η := by
  have h₀ : P₀.law = fun _ => μ₀ := funext hi₀
  have h₁ : P₁.law = fun _ => μ₁ := funext hi₁
  unfold Instance.valuesLaw Instance.reservoirLaw
  rw [h₀,h₁]
  apply ((L.power n).prod (((L.power k).power n).prod (.refl ν))).event_distance hη _ s hs
  convert hinfo using 2
  ring

end FreeOrder.Lower
