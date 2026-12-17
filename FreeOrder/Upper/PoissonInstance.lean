import FreeOrder.Upper.PoissonLow
import FreeOrder.Lower.ProphetAtom

/-!
# The Poisson comparison for arbitrary bounded marginal laws

All probabilities, capped means and maximum expectations in this file
are computed from the actual product of the marginal laws. The only
analytical assumption in the split comparison is the specified bound on
the low-value CDF of the Poisson maximum.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Pooling
open FreeOrder.Model
variable {n : ℕ} (P : Instance n)

def tail (x : ℝ) (i : Fin n) := (P.law i).real (Ioi x)
def moment (i : Fin n) := ∫ y, y ∂P.law i
def cappedMoment (a : ℝ) (i : Fin n) := ∫ y, min y a ∂P.law i
def poissonCDF (x : ℝ) := Real.exp (-P.tailCount x)
def poissonMaximum := ∫ x in Ioc (0:ℝ) 1, 1-poissonCDF P x
def squareMass := ∑ i, (moment P i)^2
def cappedMass (a : ℝ) := ∑ i, (cappedMoment P a i)^2

theorem tail_integrable (i : Fin n) (a : ℝ) :
    IntegrableOn (fun x ↦ tail P x i) (Ioc 0 a) := by
  have hm : Antitone (fun x ↦ tail P x i) := fun _ _ h ↦
    measureReal_mono (Ioi_subset_Ioi h)
  apply Integrable.of_bound hm.measurable.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tail P x i from measureReal_nonneg)]
    exact measureReal_le_one)

theorem capped_integrable (a : ℝ) (ha : 0 ≤ a) (i : Fin n) :
    Integrable (fun y ↦ min y a) (P.law i) := by
  apply Integrable.of_bound (measurable_id.min measurable_const).aestronglyMeasurable a
  filter_upwards [P.nonnegative i] with y hy
  change ‖min y a‖ ≤ a
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min hy ha)]
  exact min_le_right _ _

theorem cappedMoment_nonneg {a : ℝ} (ha : 0 ≤ a) (i : Fin n) :
    0 ≤ cappedMoment P a i :=
  integral_nonneg_of_ae ((P.nonnegative i).mono (fun _ hy ↦ le_min hy ha))

theorem cappedMoment_markov {a x : ℝ} (hx : x ∈ Ioc 0 a) (i : Fin n) :
    x * tail P x i ≤ cappedMoment P a i := by
  have ha := hx.1.le.trans hx.2
  have h := integral_mono_ae
    ((integrable_const x : Integrable (fun _ : ℝ ↦ x) (P.law i)).indicator measurableSet_Ioi)
    (capped_integrable P a ha i) (by
      filter_upwards [P.nonnegative i] with y hy
      by_cases h : y ∈ Ioi x
      · rw [indicator_of_mem h]
        exact le_min (le_of_lt h) hx.2
      · rw [indicator_of_notMem h]
        exact le_min hy ha)
  rw [integral_indicator_const _ measurableSet_Ioi,smul_eq_mul,mul_comm] at h
  exact h

theorem cappedMoment_layer {a : ℝ} (ha : 0 ≤ a) (i : Fin n) :
    (∫ x in Ioc 0 a, tail P x i) ≤ cappedMoment P a i := by
  have h := (capped_integrable P a ha i).integral_eq_integral_Ioc_meas_le
    ((P.nonnegative i).mono (fun _ hy ↦ le_min hy ha))
    (Filter.Eventually.of_forall (fun _ ↦ min_le_right _ _))
  have hm : Antitone (fun t : ℝ ↦ (P.law i).real {y | t ≤ min y a}) :=
    fun _ _ hst ↦ measureReal_mono (fun _ hy ↦ hst.trans hy)
  have hi : IntegrableOn (fun t : ℝ ↦ (P.law i).real {y | t ≤ min y a}) (Ioc 0 a) := by
    apply Integrable.of_bound hm.measurable.aestronglyMeasurable 1
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  unfold cappedMoment
  rw [h]
  apply setIntegral_mono_on (tail_integrable P i a) hi measurableSet_Ioc
  intro x hx
  exact measureReal_mono (fun _ hxy ↦ le_min (le_of_lt hxy) hx.2)

theorem maximum_cdf_product (x : ℝ) :
    P.valuesLaw.real {y | ∀ i, y i ≤ x} = ∏ i, (1-tail P x i) := by
  have he : {y : Fin n → ℝ | ∀ i, y i ≤ x} = univ.pi (fun _ ↦ Iic x) := by
    ext y
    simp only [mem_setOf_eq, mem_univ_pi, mem_Iic]
  rw [he, Instance.valuesLaw, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  change (P.law i).real (Iic x) = 1 - (P.law i).real (Ioi x)
  rw [← probReal_compl_eq_one_sub measurableSet_Ioi,compl_Ioi]

theorem poissonCDF_unit (x : ℝ) : poissonCDF P x ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (P.tailCount_nonnegative x))⟩

theorem poissonCDF_measurable : Measurable (poissonCDF P) :=
  Real.continuous_exp.measurable.comp P.tailCount_antitone.measurable.neg

theorem actual_integrable :
    IntegrableOn (fun x ↦ 1 - ∏ i, (1 - tail P x i)) (Ioc (0:ℝ) 1) := by
  have hmono : Antitone (fun x ↦ 1 - ∏ i, (1 - tail P x i)) := by
    intro x y hxy
    change 1 - (∏ i, (1-tail P y i)) ≤ 1 - ∏ i, (1-tail P x i)
    rw [← maximum_cdf_product, ← maximum_cdf_product]
    have hsub : {z : Fin n → ℝ | ∀ i, z i ≤ x} ⊆ {z : Fin n → ℝ | ∀ i, z i ≤ y} := by
      intro z hz i
      exact (hz i).trans hxy
    exact sub_le_sub_left (measureReal_mono (μ := P.valuesLaw) hsub) _
  apply Integrable.of_bound hmono.measurable.aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro x
  change ‖1 - ∏ i, (1 - tail P x i)‖ ≤ 1
  rw [← maximum_cdf_product, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)]
  exact sub_le_self _ measureReal_nonneg

theorem poisson_integrable :
    IntegrableOn (fun x ↦ 1 - poissonCDF P x) (Ioc (0:ℝ) 1) := by
  apply Integrable.of_bound
    (measurable_const.sub (poissonCDF_measurable P)).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro x
  change ‖1-poissonCDF P x‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (poissonCDF_unit P x).2)]
  exact sub_le_self _ (poissonCDF_unit P x).1

theorem gap_integrable :
    IntegrableOn (fun x ↦ gap Finset.univ (tail P x)) (Ioc (0:ℝ) 1) := by
  have h : (fun x ↦ gap Finset.univ (tail P x)) =
      fun x ↦ (1 - ∏ i, (1 - tail P x i)) - (1 - poissonCDF P x) := by
    funext x
    change poissonCDF P x - ∏ i, (1-tail P x i) = _
    ring
  rw [h]
  exact (actual_integrable P).sub (poisson_integrable P)

theorem prophet_difference (hB : ∀ i, ∀ᵐ y ∂P.law i, y ≤ 1) :
    P.expectedMaximum - poissonMaximum P =
      ∫ x in Ioc (0:ℝ) 1, gap Finset.univ (tail P x) := by
  have he := FreeOrder.Lower.maximum_integral_on_bounded P zero_le_one hB
  rw [← integral_Ioc_eq_integral_Ioo] at he
  simp_rw [maximum_cdf_product] at he
  rw [he,poissonMaximum,← integral_sub (actual_integrable P) (poisson_integrable P)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change 1 - (∏ i, (1 - tail P x i)) - (1 - poissonCDF P x) =
    poissonCDF P x - ∏ i, (1 - tail P x i)
  ring

theorem prophet_difference_nonneg (hB : ∀ i, ∀ᵐ y ∂P.law i, y ≤ 1) :
    poissonMaximum P ≤ P.expectedMaximum := by
  rw [← sub_nonneg,prophet_difference P hB]
  exact integral_nonneg (fun x ↦ (poisson_product _ (tail P x)
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)).1)

theorem correction_integrable {a : ℝ} :
    IntegrableOn (fun x ↦ poissonCDF P x * (∑ i, (tail P x i)^2)/2) (Icc a 1) := by
  have hm (i : Fin n) : Antitone (fun x ↦ tail P x i) :=
    fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
  have hmeas : Measurable (fun x ↦ poissonCDF P x * (∑ i, (tail P x i)^2)/2) :=
    ((poissonCDF_measurable P).mul (Finset.measurable_fun_sum _
      (fun i _ ↦ (hm i).measurable.pow_const 2))).div_const _
  apply Integrable.of_bound hmeas.aestronglyMeasurable n
  apply Filter.Eventually.of_forall
  intro x
  have h1 : (∑ i, (tail P x i)^2) ≤ (n:ℝ) := by
    calc
      _ ≤ (∑ _ : Fin n, (1:ℝ)) :=
        Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ measureReal_nonneg measureReal_le_one
      _ = _ := by simp
  have h2 : 0 ≤ (∑ i, (tail P x i)^2) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
    (mul_nonneg (poissonCDF_unit P x).1 h2) (by norm_num : (0:ℝ) ≤ 2))]
  linarith only [h1, mul_le_of_le_one_left h2 (poissonCDF_unit P x).2,h2]

/-- The high and low estimates for actual products. The correction integral
is weighted by one half of the squared marginal tails. -/
theorem prophet_difference_split (hB : ∀ i, ∀ᵐ y ∂P.law i, y ≤ 1)
    {a d K F : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hd : 0 ≤ d)
    (hdm : ∀ i, moment P i ≤ d)
    (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hG : ∀ x ∈ Ioc 0 a, poissonCDF P x ≤ K*(x+Real.sqrt F)) :
    P.expectedMaximum - poissonMaximum P ≤
      F/4 + (K+4*K^2)*cappedMass P a +
      ((∫ x in Icc a 1, poissonCDF P x * (∑ i, (tail P x i)^2)/2) +
      d/(2*a^3) * squareMass P) := by
  have hlo := low_integral Finset.univ (tail P) (cappedMoment P a) hK hF
    (fun _ _ _ _ ↦ measureReal_nonneg) (fun _ _ _ _ ↦ measureReal_le_one)
    (fun i _ ↦ cappedMoment_nonneg P ha.le i)
    (fun _ hx i _ ↦ cappedMoment_markov P hx i)
    (fun i _ ↦ tail_integrable P i a)
    (fun i _ ↦ cappedMoment_layer P ha.le i) hG
  have hmarkov (x : ℝ) (hx : x ∈ Icc a 1) (i : Fin n) (_ : i ∈ Finset.univ) :
      a * tail P x i ≤ moment P i := by
    have hcap := cappedMoment_markov P (show x ∈ Ioc 0 1 from ⟨ha.trans_le hx.1,hx.2⟩) i
    have he : cappedMoment P 1 i = moment P i := by
      apply integral_congr_ae
      filter_upwards [hB i] with y hy
      exact min_eq_left hy
    rw [he] at hcap
    exact (mul_le_mul_of_nonneg_right hx.1 measureReal_nonneg).trans hcap
  have hhi := high_integral Finset.univ (tail P) (moment P)
    ha ha1 hd (fun _ _ _ _ ↦ measureReal_nonneg) (fun _ _ _ _ ↦ measureReal_le_one)
    hmarkov (fun i _ ↦ hdm i) (correction_integrable P)
  have hsub₁ : Ioc (0:ℝ) a ⊆ Ioc 0 1 := Ioc_subset_Ioc_right ha1
  have hsub₂ : Ioc a 1 ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_left ha.le
  have hsplit := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl a)) measurableSet_Ioc
    ((gap_integrable P).mono_set hsub₁) ((gap_integrable P).mono_set hsub₂)
  rw [Ioc_union_Ioc_eq_Ioc ha.le ha1] at hsplit
  rw [integral_Icc_eq_integral_Ioc] at hhi
  rw [prophet_difference P hB,hsplit]
  exact add_le_add hlo hhi

end FreeOrder.Upper.Pooling
