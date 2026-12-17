import FreeOrder.Upper.PoissonInstance

/-!
# Pooling loss without a small-gap assumption

For a bounded product, the expected maximum of the homogeneous Poisson
model differs by at most twice the square root of the squared mean mass.
When all means are small and the sum of means stays bounded, this gives
the positive lower bound on the Poisson maximum used by the pilot.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Pooling
open FreeOrder.Model
variable {n : ℕ} (P : Instance n)

theorem cappedMoment_one (hB : ∀ i, ∀ᵐ y ∂P.law i, y ≤ 1) (i : Fin n) :
    cappedMoment P 1 i = moment P i := by
  apply integral_congr_ae
  filter_upwards [hB i] with y hy
  exact min_eq_left hy

theorem squareMass_nonneg : 0 ≤ squareMass P := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

theorem squareMass_le (hB : ∀ i, ∀ᵐ y ∂P.law i, y ≤ 1) {d : ℝ}
    (hd : ∀ i, moment P i ≤ d) :
    squareMass P ≤ d * P.totalFirstMoment := by
  change (∑ i, (moment P i)^2) ≤ d * ∑ i, moment P i
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hd i) ((cappedMoment_one P hB i) ▸
    (cappedMoment_nonneg P zero_le_one i))

/-- No regularity, common support, or probability cutoff is needed. -/
theorem prophet_difference_le_sqrt (hB : ∀ i, ∀ᵐ y ∂P.law i, y ≤ 1) :
    P.expectedMaximum - poissonMaximum P ≤ 2 * Real.sqrt (squareMass P) := by
  rw [prophet_difference P hB]
  let Q := squareMass P
  let W := weightedTail Finset.univ (tail P) (moment P)
  have ht (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) (i : Fin n) (_ : i ∈ Finset.univ) :
      x * tail P x i ≤ moment P i :=
    (cappedMoment_markov P hx i).trans_eq (cappedMoment_one P hB i)
  have hn (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ moment P i :=
    (cappedMoment_nonneg P zero_le_one i).trans_eq (cappedMoment_one P hB i)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := tail_integrable P i 1
  have hm (i : Fin n) (_ : i ∈ Finset.univ) : (∫ x in Ioc 0 1, tail P x i) ≤ moment P i :=
    (cappedMoment_layer P zero_le_one i).trans_eq (cappedMoment_one P hB i)
  have h0 : 0 ≤ Q := squareMass_nonneg P
  by_cases hz : Q = 0
  · have hzero (i : Fin n) : moment P i = 0 := by
      have hh : (moment P i)^2 ≤ Q :=
        Finset.single_le_sum (f := fun i ↦ (moment P i)^2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hh.trans hz.le) (sq_nonneg _))
    have hg : (∫ x in Ioc (0:ℝ) 1, gap Finset.univ (tail P x)) = 0 := by
      calc
        _ = ∫ _ in Ioc (0:ℝ) 1, (0:ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro x hx
          have hp (i : Fin n) : tail P x i = 0 := by
            have hb := (ht x hx i (Finset.mem_univ _)).trans_eq (hzero i)
            exact le_antisymm (nonpos_of_mul_nonpos_right hb hx.1) measureReal_nonneg
          change gap Finset.univ (tail P x) = 0
          unfold gap cdf
          simp [hp]
        _ = 0 := by simp
    rw [hg]
    positivity
  have ht0 := Real.sqrt_pos.mpr (lt_of_le_of_ne h0 (Ne.symm hz))
  let t := Real.sqrt Q
  let z := (Ioc (0:ℝ) t).indicator (fun _ ↦ (1:ℝ))
  have hw : IntegrableOn W (Ioc (0:ℝ) 1) :=
    weightedTail_integrable Finset.univ (tail P) (moment P) hi
  have hwint : (∫ x in Ioc (0:ℝ) 1, W x) ≤ Q :=
    weightedTail_integral Finset.univ (tail P) (moment P) hn hi hm
  have hzint : (∫ x in Ioc (0:ℝ) 1, z x) ≤ t := by
    unfold z
    rw [integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
      smul_eq_mul,mul_one]
    refine le_trans (measureReal_mono inter_subset_left
      (by rw [Real.volume_Ioc]; finiteness)) ?_
    rw [Real.volume_real_Ioc_of_le ht0.le, sub_zero]
  have hiz : IntegrableOn z (Ioc (0:ℝ) 1) :=
    (integrable_const (1:ℝ)).indicator measurableSet_Ioc
  have hh : t⁻¹ * Q = t := by
    change (Real.sqrt Q)⁻¹ * Q = Real.sqrt Q
    calc
      _ = (Real.sqrt Q)⁻¹ * (Real.sqrt Q * Real.sqrt Q) := by rw [Real.mul_self_sqrt h0]
      _ = _ := inv_mul_cancel_left₀ ht0.ne' _
  calc
    _ ≤ ∫ x in Ioc (0:ℝ) 1, z x + t⁻¹ * W x := by
      apply setIntegral_mono_on (gap_integrable P) (hiz.add (hw.const_mul _)) measurableSet_Ioc
      intro x hx
      obtain ⟨_,hl,_⟩ := poisson_product Finset.univ (tail P x)
        (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)
      have hww : x * (∑ i, (tail P x i)^2) ≤ W x :=
        weightedTail_lower Finset.univ (tail P) (moment P) x
          (fun _ _ ↦ measureReal_nonneg) (ht x hx)
      have hs : 0 ≤ (∑ i, (tail P x i)^2) := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
      have hw0 : 0 ≤ W x := (mul_nonneg hx.1.le hs).trans hww
      have hprod : cdf Finset.univ (tail P x) ≤ 1 := (poissonCDF_unit P x).2
      refine hl.trans ((mul_le_of_le_one_left (le_min zero_le_one hs) hprod).trans ?_)
      change min 1 (∑ i, (tail P x i)^2) ≤ z x + t⁻¹ * W x
      by_cases hxt : x ≤ t
      · have he : z x = 1 := indicator_of_mem
          (show x ∈ Ioc (0:ℝ) t from ⟨hx.1,hxt⟩) _
        rw [he]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right
          (mul_nonneg (inv_nonneg.mpr ht0.le) hw0))
      · have he : z x = 0 :=
          indicator_of_notMem (show x ∉ Ioc (0:ℝ) t from fun e ↦ hxt e.2) _
        rw [he,zero_add]
        apply (min_le_right _ _).trans
        exact (le_inv_mul_iff₀ ht0).mpr
          ((mul_le_mul_of_nonneg_right (le_of_not_ge hxt) hs).trans hww)
    _ ≤ t+t := by
      rw [integral_add hiz (hw.const_mul _),integral_const_mul]
      exact add_le_add hzint
        ((mul_le_mul_of_nonneg_left hwint (inv_nonneg.mpr ht0.le)).trans_eq hh)
    _ = _ := by rw [two_mul]

theorem poissonMaximum_lower (hB : ∀ i, ∀ᵐ y ∂P.law i, y ≤ 1)
    {m d B : ℝ} (hm : 0 ≤ m) (hM : m ≤ P.expectedMaximum)
    (hd : 0 ≤ d) (hdm : ∀ i, moment P i ≤ d) (hS : P.totalFirstMoment ≤ B)
    (hsmall : 16*d*B ≤ m^2) :
    m/2 ≤ poissonMaximum P := by
  have hq := (squareMass_le P hB hdm).trans (mul_le_mul_of_nonneg_left hS hd)
  have hroot : Real.sqrt (squareMass P) ≤ m/4 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by linarith only [hq,hsmall]⟩
  linarith only [prophet_difference_le_sqrt P hB,hM,hroot]

end FreeOrder.Upper.Pooling
