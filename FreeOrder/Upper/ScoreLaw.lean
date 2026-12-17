import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Why local score atoms disappear and the validation CDF has a lower slope

The score is the largest qualifying ratio before a uniform checkpoint.
The multiplicative comparison concerns survival factors themselves, so
the number of offers need not be bounded.
-/

noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper

/-- A single ratio cannot hit a fixed positive target if an independent
inspection time has a continuous law. No atomlessness is assumed of x. -/
theorem ratio_ne_ae {v : ℝ → ℝ} (hv : Measurable v)
    (hmono : StrictAntiOn v (Icc (0:ℝ) 1))
    (ν ρ : Measure ℝ) [IsFiniteMeasure ρ] [NullSingletonClass ρ]
    (hρ : ∀ᵐ u ∂ρ, u ∈ Icc (0:ℝ) 1) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ z ∂ν.prod ρ, z.1 / v z.2 ≠ s := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 / v z.2 ≠ s} :=
    (measurableSet_eq_fun (measurable_fst.div (hv.comp measurable_snd)) measurable_const).compl
  apply (Measure.ae_prod_iff_ae_ae hm).2
  apply Filter.Eventually.of_forall
  intro x
  have hsing : {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ x / v t = s}.Subsingleton := by
    intro t ht t' ht'
    have hv0 : v t ≠ 0 := fun h ↦ by
      have he : x / v t = s := ht.2
      rw [h, div_zero] at he
      exact hs.ne he
    have hv0' : v t' ≠ 0 := fun h ↦ by
      have he : x / v t' = s := ht'.2
      rw [h, div_zero] at he
      exact hs.ne he
    have h1 : x = s * v t := (div_eq_iff hv0).mp ht.2
    have h2 : x = s * v t' := (div_eq_iff hv0').mp ht'.2
    exact hmono.injOn ht.1 ht'.1 (mul_left_cancel₀ hs.ne' (h1.symm.trans h2))
  have hh := measure_eq_zero_iff_ae_notMem.mp (hsing.measure_zero ρ)
  filter_upwards [hh,hρ] with t ht ht'
  exact fun he ↦ ht ⟨ht',he⟩

/-- Each label may have a different inspection law. The selection of the
labels before the checkpoint may depend on their clock times and values.
Only an attained maximum at positive scores in the working interval is
needed; in particular, endpoint encodings outside that interval are free. -/
theorem score_atom_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (score : Ω → ℝ) (hm : Measurable score)
    (x t : ι → Ω → ℝ) (ν ρ : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (ρ i)] [∀ i, NullSingletonClass (ρ i)]
    (hρ : ∀ i, ∀ᵐ u ∂ρ i, u ∈ Icc (0:ℝ) 1)
    (hpair : ∀ i, MeasurePreserving (fun ω ↦ (x i ω, t i ω)) P ((ν i).prod (ρ i)))
    {v : ℝ → ℝ} (hv : Measurable v) (hmono : StrictAntiOn v (Icc (0:ℝ) 1))
    {s : ℝ} (hs : 0 < s)
    (hatt : ∀ᵐ ω ∂P, score ω = s → ∃ i, x i ω / v (t i ω) = s) :
    (P.map score).real {s} = 0 := by
  have hn : ∀ᵐ ω ∂P, ∀ i, x i ω / v (t i ω) ≠ s := by
    rw [ae_all_iff]
    exact fun i ↦ (hpair i).quasiMeasurePreserving.ae
      (ratio_ne_ae hv hmono (ν i) (ρ i) (hρ i) hs)
  rw [Measure.real, Measure.map_apply hm (measurableSet_singleton s)]
  suffices P (score ⁻¹' {s}) = 0 by rw [this, ENNReal.toReal_zero]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hn,hatt] with ω hω hω'
  intro hs'
  obtain ⟨i,hi⟩ := hω' hs'
  exact hω i hi

/-- A direct finite-product bound with the whole smaller survival product
as its coefficient. It remains valid when a survival factor is zero. -/
theorem survival_product_increment {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (hle : ∀ i ∈ s, a i ≤ b i)
    (h1 : ∀ i ∈ s, a i ≤ 1) :
    (∏ i ∈ s, a i) * (∑ i ∈ s, (b i-a i)) ≤
      (∏ i ∈ s, b i) - ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h0 hle h1
    have hI := ih h0.2 hle.2 h1.2
    have ha := Finset.prod_nonneg h0.2
    have hab := Finset.prod_le_prod h0.2 hle.2
    have hcomp : a i * (∏ j ∈ s, a j) ≤ ∏ j ∈ s, b j :=
      (mul_le_of_le_one_left ha h1.1).trans hab
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    linarith only [mul_le_mul_of_nonneg_left hI h0.1,
      mul_le_mul_of_nonneg_right hcomp (sub_nonneg.mpr hle.1)]

/-- A late checkpoint window of mass ℓ sees at least m times the change
in the threshold multiplier in total acceptance probability. Integrating
the finite product gives the slope ℓ p m for the checkpoint CDF. -/
theorem checkpoint_cdf_lower_slope {ι Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (μ : Measure Ω) [IsFiniteMeasure μ]
    (a b : ι → Ω → ℝ) (J : Set Ω) (hJ : MeasurableSet J)
    (hi : Integrable (fun t ↦ ∏ i ∈ s, a i t) μ)
    (hi' : Integrable (fun t ↦ ∏ i ∈ s, b i t) μ)
    (h0 : ∀ t, ∀ i ∈ s, 0 ≤ a i t) (hle : ∀ t, ∀ i ∈ s, a i t ≤ b i t)
    (h1 : ∀ t, ∀ i ∈ s, a i t ≤ 1)
    {p m x y : ℝ} (hp : 0 ≤ p)
    (hbase : ∀ t ∈ J, p ≤ ∏ i ∈ s, a i t)
    (hmove : ∀ t ∈ J, m * (y-x) ≤ ∑ i ∈ s, (b i t-a i t)) :
    (μ.real J * p * m) * (y-x) ≤
      (∫ t, ∏ i ∈ s, b i t ∂μ) - ∫ t, ∏ i ∈ s, a i t ∂μ := by
  calc
    _ = ∫ t, J.indicator (fun _ ↦ p * (m * (y-x))) t ∂μ := by
      rw [integral_indicator_const _ hJ, smul_eq_mul]
      ring
    _ ≤ ∫ t, (∏ i ∈ s, b i t) - ∏ i ∈ s, a i t ∂μ := by
      apply integral_mono ((integrable_const _).indicator hJ) (hi'.sub' hi)
      intro t
      by_cases h : t ∈ J
      · rw [Set.indicator_of_mem h]
        have hadd := Finset.sum_nonneg (s := s) (f := fun i ↦ b i t - a i t)
          (fun i h' ↦ sub_nonneg.mpr (hle t i h'))
        exact (mul_le_mul_of_nonneg_left (hmove t h) hp).trans
          ((mul_le_mul_of_nonneg_right (hbase t h) hadd).trans
          (survival_product_increment s (fun i ↦ a i t) (fun i ↦ b i t) (h0 t) (hle t) (h1 t)))
      · rw [Set.indicator_of_notMem h]
        exact sub_nonneg.mpr (Finset.prod_le_prod (h0 t) (hle t))
    _ = _ := integral_sub hi' hi

end FreeOrder.Upper
