import FreeOrder.Upper.Reach
import FreeOrder.Upper.DurationValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Product survival and the integral Bellman identity for the main block.
No derivative of an individual tail is needed. A label can have arbitrary
atoms, and survival may vanish. -/
noncomputable section
open Finset MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Main

variable {I : Type*} [Fintype I] [DecidableEq I]

def cumulative (d : I → ℝ → ℝ) (i : I) (u : ℝ) := ∫ t in (0:ℝ)..u, d i t
def alive (c : I → ℝ) (d : I → ℝ → ℝ) := survival univ c (cumulative d)
def omitOne (c : I → ℝ) (d : I → ℝ → ℝ) (i : I) :=
  survival (univ.erase i) c (cumulative d)

lemma ac_const (b : ℝ) : AbsolutelyContinuousOnInterval (fun _ => b) 0 1 :=
  (LipschitzWith.const b).lipschitzOnWith.absolutelyContinuousOnInterval

omit [Fintype I] in
lemma ac_survival (c : I → ℝ) (d : I → ℝ → ℝ)
    (hd : ∀ i, IntervalIntegrable (d i) volume 0 1) (s : Finset I) :
    AbsolutelyContinuousOnInterval (survival s c (cumulative d)) 0 1 := by
  induction s using Finset.induction_on with
  | empty => unfold survival; simpa using ac_const 1
  | @insert i s hi ih =>
    have hf : AbsolutelyContinuousOnInterval (fun t => 1-c i-cumulative d i t) 0 1 :=
      (ac_const (1-c i)).sub
        ((hd i).absolutelyContinuousOnInterval_intervalIntegral (by simp))
    have h := hf.fun_mul ih
    unfold survival
    simpa only [survival,prod_insert hi] using h

lemma alive_derivative (c : I → ℝ) (d : I → ℝ → ℝ)
    (hd : ∀ i, IntervalIntegrable (d i) volume 0 1) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0:ℝ) 1 →
      deriv (alive c d) t = -(∑ i, omitOne c d i t * d i t) := by
  have h : ∀ᵐ t ∂(volume : Measure ℝ), ∀ i, t ∈ uIcc (0:ℝ) 1 →
      HasDerivAt (cumulative d i) (d i t) t :=
    ae_all_iff.mpr fun i => ((hd i).ae_hasDerivAt_integral).mono
      fun _ h ht => h ht 0 (by simp)
  filter_upwards [h] with t ht hmem
  have hder (i : I) (_ : i ∈ (univ : Finset I)) :
      HasDerivAt (fun u => 1-c i-cumulative d i u) (-(d i t)) t :=
    (ht i (uIoc_subset_uIcc hmem)).const_sub (1-c i)
  have hp := (HasDerivAt.fun_finsetProd hder).deriv
  unfold alive omitOne survival
  simpa only [smul_eq_mul,mul_neg,Finset.sum_neg_distrib] using hp

theorem potential_identity (c : I → ℝ) (d : I → ℝ → ℝ)
    (hd : ∀ i, IntervalIntegrable (d i) volume 0 1)
    {v g : ℝ → ℝ} (hv : AbsolutelyContinuousOnInterval v 0 1)
    (hv' : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt v (-g u) u) (hend : v 1 = 0) :
    (∫ t in (0:ℝ)..1, (∑ i, omitOne c d i t * d i t)*v t + alive c d t * g t) =
      (∏ i, (1-c i)) * v 0 := by
  have hq : AbsolutelyContinuousOnInterval (alive c d) 0 1 := ac_survival c d hd univ
  have hp := hq.integral_deriv_mul_eq_sub hv
  have hstart : alive c d 0 = ∏ i, (1-c i) := by simp [alive,survival,cumulative]
  rw [hend,mul_zero, hstart,zero_sub] at hp
  rw [← neg_inj,← intervalIntegral.integral_neg,← hp]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [alive_derivative c d hd,Measure.ae_ne volume (1:ℝ)] with t ht ht' hmem
  have hi : t ∈ Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using hmem
  rw [ht hmem,(hv' t ⟨hi.1,lt_of_le_of_ne hi.2 ht'⟩).deriv]
  ring

end FreeOrder.Upper.Main
end
