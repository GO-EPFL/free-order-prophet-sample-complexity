import FreeOrder.Lower.SecantLikelihood
import FreeOrder.Lower.DensityFloor

/-! Finite ordinary laws obtained by a local perturbation of their
logarithmic maximum tail. Relative secant bounds hold at all sample sizes. -/

open Set MeasureTheory
noncomputable section
namespace FreeOrder.Lower

theorem exp_neg_lipschitz {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u-v| := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      Real.exp (-x) - Real.exp (-y) ≤ y - x := by
    have hlow := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, show -x+(x-y) = -y by ring] at hlow
    have hmul := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
      (sub_nonneg.mpr hxy)
    linarith only [hlow,hmul]
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg huv))),
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
    exact h _ _ hu huv
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hvu))),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact h _ _ hv hvu

/-- A nonnegative log-tail displacement with controlled variation in the
maximum quantile coordinate. -/
structure TailShift {V : ℝ} (A : MaximumCurve V) (δ : ℝ) where
  s : ℝ → ℝ
  cont : Continuous s
  range : ∀ x, s x ∈ Icc 0 δ
  variation : ∀ x y, x ≤ y → |s y-s x| ≤ δ*(A.G y-A.G x)
  top : s V = 0
  small : δ ≤ 1/4

namespace TailShift
variable {V δ : ℝ} {A : MaximumCurve V} (B : TailShift A δ)

include B in
theorem nonneg : 0 ≤ δ := (B.range 0).1.trans (B.range 0).2

theorem root_secant (n : ℕ) [NeZero n] (x y : ℝ) (hxy : x ≤ y) :
    |(A.rootCDF n y * Real.exp (-(B.s y / n)) -
       A.rootCDF n x * Real.exp (-(B.s x / n))) -
       (A.rootCDF n y - A.rootCDF n x)| ≤ 2*δ*(A.rootCDF n y - A.rootCDF n x) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hδ := B.nonneg
  have hf := (A.rootCDF n).mono hxy
  have hp := power_step (A.root_nonneg n x) hf (A.root_le_one n y) n
  have heq (t : ℝ) : A.rootCDF n t ^ n = A.G t :=
    Real.rpow_inv_natCast_pow (A.range t).1 (NeZero.ne n)
  rw [heq,heq] at hp
  have hy := div_nonneg (B.range y).1 hn.le
  have hx := div_nonneg (B.range x).1 hn.le
  have he : |Real.exp (-(B.s y / n)) - 1| ≤ δ := by
    have ht := exp_neg_lipschitz hy (le_refl (0:ℝ))
    rw [neg_zero, Real.exp_zero, sub_zero, abs_of_nonneg hy] at ht
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    exact ht.trans ((div_le_self (B.range y).1 hn1).trans (B.range y).2)
  have hd : |Real.exp (-(B.s y / n)) - Real.exp (-(B.s x / n))| ≤
      δ*(A.rootCDF n y - A.rootCDF n x) := by
    apply (exp_neg_lipschitz hy hx).trans
    rw [← sub_div, abs_div, abs_of_pos hn]
    apply (div_le_iff₀ hn).mpr
    exact (B.variation x y hxy).trans ((mul_le_mul_of_nonneg_left hp hδ).trans_eq (by ring))
  rw [show A.rootCDF n y * Real.exp (-(B.s y / n)) -
       A.rootCDF n x * Real.exp (-(B.s x / n)) -
       (A.rootCDF n y - A.rootCDF n x) =
       (Real.exp (-(B.s y / n)) - 1) * (A.rootCDF n y - A.rootCDF n x) +
       A.rootCDF n x * (Real.exp (-(B.s y / n)) - Real.exp (-(B.s x / n))) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hf), abs_of_nonneg (A.root_nonneg n x)]
  have hleft := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hf)
  have hright := mul_le_mul (A.root_le_one n x) hd (abs_nonneg _) zero_le_one
  linarith only [hleft,hright]

theorem secant (x y : ℝ) (hxy : x ≤ y) :
    |(A.G y * Real.exp (-B.s y) - A.G x * Real.exp (-B.s x)) -
     (A.G y - A.G x)| ≤ 2*δ*(A.G y - A.G x) := by
  have he (t : ℝ) : A.rootCDF 1 t = A.G t := by
    change A.G t ^ ((1:ℕ)⁻¹:ℝ) = A.G t
    simp
  simpa only [he,Nat.cast_one,div_one] using B.root_secant 1 x y hxy

theorem lower_secant (x y : ℝ) (hxy : x ≤ y) :
    (1/2:ℝ)*(A.G y - A.G x) ≤
      A.G y * Real.exp (-B.s y) - A.G x * Real.exp (-B.s x) := by
  have h := mul_le_mul_of_nonneg_right B.small (sub_nonneg.mpr (A.mono hxy))
  linarith only [h,(abs_le.mp (B.secant x y hxy)).1]

def shifted : MaximumCurve V where
  G x := A.G x * Real.exp (-B.s x)
  continuous := A.continuous.mul (Real.continuous_exp.comp B.cont.neg)
  mono := fun x y hxy => sub_nonneg.mp ((mul_nonneg (by norm_num)
    (sub_nonneg.mpr (A.mono hxy))).trans (B.lower_secant x y hxy))
  range x := ⟨mul_nonneg (A.range x).1 (Real.exp_pos _).le,
    (mul_le_of_le_one_right (A.range x).1
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (B.range x).1))).trans (A.range x).2⟩
  zero := by rw [A.zero,zero_mul]
  top := by rw [A.top,B.top,neg_zero,Real.exp_zero,one_mul]

theorem root_formula (n : ℕ) (x : ℝ) :
    B.shifted.rootCDF n x = A.rootCDF n x * Real.exp (-(B.s x / n)) := by
  change (A.G x * Real.exp (-B.s x)) ^ (n⁻¹:ℝ) = A.G x ^ (n⁻¹:ℝ) * _
  rw [Real.mul_rpow (A.range _).1 (Real.exp_pos _).le, ← Real.exp_mul, neg_mul, div_eq_mul_inv]

theorem agree {x : ℝ} (hx : B.s x = 0) : B.shifted.G x = A.G x := by
  change A.G x * Real.exp (-B.s x) = A.G x
  rw [hx,neg_zero,Real.exp_zero,mul_one]

/-- The likelihood is oriented from the base world to the shifted world,
as in the ordered experiment test. -/
def likelihood (n : ℕ) [NeZero n] {a b : ℝ} (hab : a ≤ b)
    (ha : 0 < A.G a) (hl : ∀ x ≤ a, B.s x = 0) (hr : ∀ x ≥ b, B.s x = 0) :
    Likelihood (A.ordinary n) (B.shifted.ordinary n) ((-Real.log (A.G a)/n)*(4*δ)^2) := by
  have hδ := B.nonneg
  refine A.likelihoodOfSecants B.shifted n hab ⟨by positivity,by linarith [B.small]⟩
    (fun _ hx => (B.agree (hl _ hx)).symm) (fun _ hx => (B.agree (hr _ hx)).symm) ?_ ?_
  · intro x y hxy
    rw [B.root_formula, B.root_formula, abs_sub_comm]
    have h := B.root_secant n x y hxy
    have hl' := mul_le_mul_of_nonneg_right B.small (sub_nonneg.mpr ((A.rootCDF n).mono hxy))
    have hd := mul_le_mul_of_nonneg_left (abs_le.mp h).1 hδ
    have he := mul_le_mul_of_nonneg_left hl' hδ
    linarith only [h,hd,he]
  · have hg := B.agree (hl _ le_rfl)
    have hh := B.shifted.band_bound n (hg.symm ▸ ha : 0 < B.shifted.G a) b
    rwa [hg] at hh

theorem shifted_density (n : ℕ) [NeZero n] {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d)
    (hinc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → d*(y-x) ≤ A.G y-A.G x) :
    ENNReal.ofReal ((d/2)/n) • volume.restrict (Ioc a b) ≤ B.shifted.ordinary n := by
  refine B.shifted.density_floor n hab (by positivity) ?_
  intro x hx y hy hxy
  exact (B.lower_secant x y hxy).trans' (by linarith only [hinc x hx y hy hxy])

end TailShift
end FreeOrder.Lower
