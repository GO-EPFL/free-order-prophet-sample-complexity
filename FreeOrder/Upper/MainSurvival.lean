import FreeOrder.Upper.MainPotential
import FreeOrder.Upper.PoissonProduct
import FreeOrder.Lower.TailShift

/-! Uniform comparison of the finite search with the pooled survival
curve. All estimates include times at which a factor vanishes. -/
open MeasureTheory Finset Set
noncomputable section
namespace FreeOrder.Upper.Main
open FreeOrder.Upper.Pooling
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem product_error (p a : I → ℝ) (hp : ∀ i, p i ∈ Icc (0:ℝ) 1)
    (ha : ∀ i, 0 ≤ a i) :
    |(∏ i, (1-p i)) - Real.exp (-(∑ i, a i))| ≤
      ∑ i, (p i ^ 2 + |p i - a i|) := by
  have h0 := sum_nonneg (s:=univ) (fun i _ => (hp i).1)
  have h1 := sum_nonneg (s:=univ) (fun i _ => ha i)
  have hg := poisson_product univ p (fun i _ => (hp i).1) (fun i _ => (hp i).2)
  have hG : cdf univ p ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)
  have hq : 0 ≤ ∑ i, p i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [Finset.sum_add_distrib]
  refine (abs_sub_le _ (cdf univ p) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm,← show gap univ p = cdf univ p - ∏ i, (1-p i) from rfl,
      abs_of_nonneg hg.1]
    exact hg.2.1.trans ((mul_le_of_le_one_left (le_min zero_le_one hq) hG).trans (min_le_right _ _))
  · refine (FreeOrder.Lower.exp_neg_lipschitz h0 h1).trans ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _

omit [DecidableEq I] in
theorem survival_error (c : I → ℝ) (d a : I → ℝ → ℝ) (t : ℝ)
    (μ : I → ℝ) (B K : ℝ)
    (hp : ∀ i, c i + cumulative d i t ∈ Icc (0:ℝ) 1)
    (ha : ∀ i, 0 ≤ cumulative a i t)
    (hb : ∀ i, c i + cumulative d i t ≤ B * μ i)
    (hk : ∀ i, |c i + cumulative d i t - cumulative a i t| ≤ K * μ i ^ 2) :
    |alive c d t - Real.exp (-(∑ i, cumulative a i t))| ≤
      (B^2 + K) * ∑ i, μ i ^ 2 := by
  have he : alive c d t = ∏ i, (1-(c i + cumulative d i t)) := by
    simp only [alive,survival,sub_add_eq_sub_sub]
  rw [he,Finset.mul_sum]
  apply (product_error (fun i => c i + cumulative d i t) (fun i => cumulative a i t) hp ha).trans
  apply Finset.sum_le_sum
  intro i _
  rw [add_mul,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (hp i).1 (hb i) 2) (hk i)

theorem omitted_error (c : I → ℝ) (d : I → ℝ → ℝ) (t : ℝ)
    (hp : ∀ i, c i + cumulative d i t ∈ Icc (0:ℝ) 1) (i : I) :
    alive c d t ≤ omitOne c d i t ∧
      omitOne c d i t - alive c d t ≤ c i + cumulative d i t := by
  have hq : omitOne c d i t ∈ Icc (0:ℝ) 1 := by
    have hn (j : I) : 0 ≤ 1-c j-cumulative d j t := by linarith only [(hp j).2]
    exact ⟨Finset.prod_nonneg fun j _ => hn j,
      Finset.prod_le_one (fun j _ => hn j) (fun j _ => by linarith only [(hp j).1])⟩
  have he : omitOne c d i t - alive c d t = omitOne c d i t * (c i + cumulative d i t) := by
    unfold alive omitOne
    rw [survival_erase (mem_univ i)]
    ring
  exact ⟨sub_nonneg.mp (he.symm ▸ mul_nonneg hq.1 (hp i).1),
    he.trans_le (mul_le_of_le_one_left (hp i).1 hq.2)⟩

/-- The integrated cost of the density tilt is quadratic in the mean,
including the thinning by the reserve coin. -/
theorem density_error (a ρ : ℝ → ℝ) {r K B m t : ℝ} (ht : 0 ≤ t)
    (ha : IntegrableOn a (Ioc 0 t)) (hn : ∀ u ∈ Ioc 0 t, 0 ≤ a u)
    (hd : IntegrableOn (fun u => (1-r)*ρ u*a u) (Ioc 0 t))
    (hr : r ∈ Icc (0:ℝ) 1) (hrm : r ≤ K*m)
    (hρ : ∀ u ∈ Ioc 0 t, |ρ u - 1| ≤ K*m)
    (hm : (∫ u in (0:ℝ)..t, a u) ≤ B*m) :
    |(∫ u in (0:ℝ)..t, (1-r)*ρ u*a u) - (∫ u in (0:ℝ)..t, a u)| ≤
      2*K*B*m^2 := by
  rw [intervalIntegral.integral_of_le ht] at hm
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht,← integral_sub hd ha]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ u in Ioc 0 t, (2*K*m)*a u := by
      apply integral_mono_ae (hd.sub' ha).abs (ha.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [← sub_one_mul,abs_mul,abs_of_nonneg (hn u hu)]
      apply mul_le_mul_of_nonneg_right _ (hn u hu)
      rw [show (1-r)*ρ u-1 = (1-r)*(ρ u-1)-r by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg hr.1]
      have h := (mul_le_of_le_one_left (abs_nonneg (ρ u-1)) (sub_le_self 1 hr.1)).trans (hρ u hu)
      linarith only [h,hrm]
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hm (by linarith only [hr.1,hrm] : 0 ≤ 2*K*m)).trans_eq
        (by ring)
end FreeOrder.Upper.Main
end
