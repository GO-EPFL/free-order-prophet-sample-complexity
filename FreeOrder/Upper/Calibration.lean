import FreeOrder.Upper.UniformRanks
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Population ranks of the learner's validation scores

The law μ below is the law of one independent simulated score, conditional
on the first sample block. A strictly increasing bounded encoding lets the
endpoints 0 and ∞ be represented by real points. The tag breaks score ties.
-/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Ranks

def validationLaw (μ : Measure ℝ) (k : ℕ) : Measure (Fin k → TaggedValue) :=
  Measure.pi (fun _ ↦ independentTaggedLaw μ)

instance validationLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    IsProbabilityMeasure (validationLaw μ k) := by
  unfold validationLaw
  infer_instance

/-- The selected score and tag, before taking the population rank. -/
def selectedPair (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k) (x : Fin k → TaggedValue) :
    TaggedValue :=
  sampleOrderStatistic (k+1-j) (by omega) (by simp; omega) x

def rank (μ : Measure ℝ) (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k)
    (x : Fin k → TaggedValue) : ℝ :=
  orderCDF (independentTaggedLaw μ) (selectedPair k j hj hjk x)

section
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (k j : ℕ) (hj : 0 < j) (hjk : j ≤ k)

theorem measurable_rank : Measurable (rank μ k j hj hjk) :=
  (measurable_orderCDF (independentTaggedLaw μ) measurableSet_taggedValue_le).comp
    (measurable_sampleOrderStatistic (ι := Fin k) (k+1-j) (by omega) (by simp; omega))

theorem rank_unit (x : Fin k → TaggedValue) : rank μ k j hj hjk x ∈ Icc (0:ℝ) 1 :=
  orderCDF_mem_unit _ _

theorem integrable_rank_pow (p : ℕ) :
    Integrable (fun x ↦ rank μ k j hj hjk x ^ p) (validationLaw μ k) := by
  apply Integrable.of_bound ((measurable_rank μ k j hj hjk).pow_const p).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro x
  have h := rank_unit μ k j hj hjk x
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h.1 p)]
  exact pow_le_one₀ h.1 h.2

theorem rank_integral_transport (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ x, g (rank μ k j hj hjk x) ∂validationLaw μ k) =
      ∫ a, g (uniformQuantile k j hj hjk a) ∂Sample.clocksLaw k := by
  let F := orderCDF (independentTaggedLaw μ)
  have hu : MeasurePreserving F (independentTaggedLaw μ) Sample.uniformClock :=
    tagged_orderCDF_uniform (independentTaggedLaw μ)
      (independentTaggedLaw_tag_mem_open μ) (independentTaggedLaw_vertical_continuous μ)
  have hp : MeasurePreserving (fun x : Fin k → TaggedValue ↦ fun i ↦ F (x i))
      (validationLaw μ k) (Sample.clocksLaw k) :=
    measurePreserving_pi (fun _ : Fin k ↦ independentTaggedLaw μ)
      (fun _ ↦ Sample.uniformClock) (f := fun _ ↦ F) (fun _ ↦ hu)
  have he : rank μ k j hj hjk = fun x ↦ uniformQuantile k j hj hjk (fun i ↦ F (x i)) := by
    funext x
    exact sampleOrderStatistic_map (k+1-j) (by omega) (by simp; omega) x F (orderCDF_monotone _)
  have hm := integral_map (μ := validationLaw μ k) hp.measurable.aemeasurable
    (hg.comp (measurable_uniformQuantile k j hj hjk)).aestronglyMeasurable
  rw [hp.map_eq] at hm
  rw [he]
  exact hm.symm

theorem expected_rank :
    (∫ x, rank μ k j hj hjk x ∂validationLaw μ k) = (j:ℝ) / (k+1:ℝ) := by
  exact (rank_integral_transport μ k j hj hjk id measurable_id).trans
    (integral_uniformQuantile k j hj hjk)

theorem expected_rank_sq :
    (∫ x, rank μ k j hj hjk x ^ 2 ∂validationLaw μ k) =
      (j:ℝ)*((j:ℝ)+1)/(((k:ℝ)+1)*((k:ℝ)+2)) := by
  exact (rank_integral_transport μ k j hj hjk (fun t ↦ t^2) (measurable_id.pow_const 2)).trans
    (integral_uniformQuantile_sq k j hj hjk)

end

/-- One Bernoulli coin, independent of the validation sample, randomizes the
index between j and j+1. The underlying measure is a genuine product law. -/
def mixedRank (μ : Measure ℝ) (k j : ℕ) (hj : 0 < j) (hjk : j+1 ≤ k)
    (p : ℝ) (z : ℝ × (Fin k → TaggedValue)) : ℝ :=
  if z.1 ≤ p then rank μ k (j+1) (by omega) hjk z.2
  else rank μ k j hj (by omega) z.2

def mixedLaw (μ : Measure ℝ) (k : ℕ) := Sample.uniformClock.prod (validationLaw μ k)

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (k j : ℕ) (hj : 0 < j)

instance mixedLaw_probability : IsProbabilityMeasure (mixedLaw μ k) := by
  unfold mixedLaw
  infer_instance

variable (hj1 : j+1 ≤ k) (p : ℝ)

theorem mixedRank_unit (x : ℝ × (Fin k → TaggedValue)) :
    mixedRank μ k j hj hj1 p x ∈ Icc (0:ℝ) 1 := by
  unfold mixedRank
  split <;> apply rank_unit

theorem measurable_mixedRank : Measurable (mixedRank μ k j hj hj1 p) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    ((measurable_rank μ k (j+1) (by omega) hj1).comp measurable_snd)
    ((measurable_rank μ k j hj (by omega)).comp measurable_snd)

theorem integrable_mixedRank_pow (r : ℕ) :
    Integrable (fun z ↦ mixedRank μ k j hj hj1 p z ^ r) (mixedLaw μ k) := by
  apply Integrable.of_bound
    ((measurable_mixedRank μ k j hj hj1 p).pow_const r).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro x
  have h := mixedRank_unit μ k j hj hj1 p x
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h.1 r)]
  exact pow_le_one₀ h.1 h.2

theorem mixedRank_moment (hp : p ∈ Icc (0:ℝ) 1) (r : ℕ) :
    (∫ z, mixedRank μ k j hj hj1 p z ^ r ∂mixedLaw μ k) =
    p * (∫ x, rank μ k (j+1) (by omega) hj1 x ^ r ∂validationLaw μ k) +
    (1-p) * (∫ x, rank μ k j hj (by omega) x ^ r ∂validationLaw μ k) := by
  rw [mixedLaw, integral_prod _ (integrable_mixedRank_pow μ k j hj hj1 p r)]
  let A := ∫ x, rank μ k (j+1) (by omega) hj1 x ^ r ∂validationLaw μ k
  let B := ∫ x, rank μ k j hj (by omega) x ^ r ∂validationLaw μ k
  have hcoin : (fun u ↦ ∫ x, mixedRank μ k j hj hj1 p (u,x) ^ r ∂validationLaw μ k) =
      fun u ↦ (Iic p).indicator (fun _ ↦ A) u + ((Iic p)ᶜ).indicator (fun _ ↦ B) u := by
    funext u
    by_cases hu : u ≤ p
    · simp [mixedRank,hu,Set.indicator, A]
    · simp [mixedRank,hu,Set.indicator, B]
  rw [hcoin, integral_add ((integrable_const A).indicator measurableSet_Iic)
    ((integrable_const B).indicator measurableSet_Iic.compl),
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iic.compl,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    probReal_compl_eq_one_sub measurableSet_Iic,uniformClock_lowerCDF,
    min_eq_left hp.2, max_eq_left hp.1]


theorem mixedRank_mean (hp : p ∈ Icc (0:ℝ) 1) :
    (∫ z, mixedRank μ k j hj hj1 p z ∂mixedLaw μ k) =
      ((j:ℝ)+p) / ((k:ℝ)+1) := by
  have h := mixedRank_moment μ k j hj hj1 p hp 1
  simp only [pow_one, expected_rank, Nat.cast_add, Nat.cast_one] at h
  rw [h]
  ring

theorem mixedRank_sq (hp : p ∈ Icc (0:ℝ) 1) :
    (∫ z, mixedRank μ k j hj hj1 p z ^ 2 ∂mixedLaw μ k) =
      (((j:ℝ)+p)*((j:ℝ)+p+1) + p*(1-p)) / (((k:ℝ)+1)*((k:ℝ)+2)) := by
  rw [mixedRank_moment μ k j hj hj1 p hp, expected_rank_sq, expected_rank_sq]
  push_cast
  ring

theorem centering_moments {C : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (hindex : (j:ℝ)+p = ((k:ℝ)+1)*C) :
    (∫ z, mixedRank μ k j hj hj1 p z ∂mixedLaw μ k) = C ∧
    (∫ z, (mixedRank μ k j hj hj1 p z - C)^2 ∂mixedLaw μ k) ≤
      1 / (4*((k:ℝ)+1)) := by
  have hk : 0 < (k:ℝ)+1 := by positivity
  have hmean := mixedRank_mean μ k j hj hj1 p hp
  rw [hindex, mul_div_cancel_left₀ _ hk.ne'] at hmean
  have hsq := mixedRank_sq μ k j hj hj1 p hp
  rw [hindex] at hsq
  have h1 : Integrable (mixedRank μ k j hj hj1 p) (mixedLaw μ k) := by
    simpa only [pow_one] using integrable_mixedRank_pow μ k j hj hj1 p 1
  have h2 := integrable_mixedRank_pow μ k j hj hj1 p 2
  refine ⟨hmean, ?_⟩
  have he (x : ℝ) : (x-C)^2 = x^2 - 2*C*x + C^2 := by ring
  simp_rw [he]
  rw [integral_add (h2.sub' (h1.const_mul (2*C))) (integrable_const _),
    integral_sub h2 (h1.const_mul (2*C)), integral_const_mul, hmean,
    hsq, integral_const, probReal_univ, one_smul]
  have hvar : ((k:ℝ)+1) * (C*(1-C)) + p*(1-p) ≤ ((k:ℝ)+2)/4 := by
    have h0 : C*(1-C) ≤ 1/4 := by nlinarith [sq_nonneg (C - 1/2)]
    have h1' : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p - 1/2)]
    linarith only [mul_le_mul_of_nonneg_left h0 hk.le,h1']
  have hk2 : 0 < (k:ℝ)+2 := by positivity
  field_simp
  linarith only [hvar]

end FreeOrder.Upper.Ranks
