import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite multiplicative weights for the order and score algorithms.
No independence or regularity is imposed on the successive score vectors. -/
noncomputable section
open Finset Set
namespace FreeOrder.Upper.MW

lemma log_lower {x : ℝ} (hx : |x| ≤ 1/2) :
    -x-x^2 ≤ Real.log (1-x) := by
  let f := fun t => Real.log (1-t) + t + t^2
  let d := fun t : ℝ => -1/(1-t) + 1 + 2*t
  have hd (t : ℝ) (ht : t ≤ 1/2) : HasDerivAt f (d t) t := by
    have h := hasDerivAt_id' t
    have hh := ((((h.const_sub 1).log (by linarith : 1-t ≠ 0)).add h).add (h.pow 2))
    convert hh using 1 <;> first | rfl | norm_num [d]
  have hu := (abs_le.mp hx).2
  have hz : f 0 = 0 := by simp [f]
  have hsign (t : ℝ) (ht : t ≤ 1/2) : d t = t * ((1-2*t)/(1-t)) := by
    unfold d
    have hh : 0 < 1-t := by linarith
    field_simp
    ring
  have hs (t : ℝ) (ht : t ≤ 1/2) : 0 ≤ (1-2*t)/(1-t) :=
    div_nonneg (by linarith) (by linarith)
  have hmono (a b : ℝ) (hab : a < b) (hb : b ≤ 1/2) :
      ∃ t ∈ Ioo a b, d t * (b-a) = f b - f a := by
    have hc : ContinuousOn f (Icc a b) :=
      fun t ht => (hd t (ht.2.trans hb)).continuousAt.continuousWithinAt
    obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f d hab hc
      (fun t ht => hd t (ht.2.le.trans hb))
    exact ⟨t,ht,(eq_div_iff (sub_ne_zero.mpr hab.ne')).mp h⟩
  have hp : 0 ≤ f x := by
    rcases lt_trichotomy x 0 with h|h|h
    · obtain ⟨t,ht,he⟩ := hmono x 0 h (by norm_num)
      have hu' : t ≤ 1/2 := by linarith [ht.2]
      rw [hsign t hu'] at he
      linarith only [he,hz,mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg ht.2.le (hs t hu')) (sub_nonneg.mpr h.le)]
    · rw [h,hz]
    obtain ⟨t,ht,he⟩ := hmono 0 x h hu
    have hu' := ht.2.le.trans hu
    rw [hsign t hu'] at he
    linarith only [he,hz,mul_nonneg (mul_nonneg ht.1.le (hs t hu')) (sub_nonneg.mpr h.le)]
  unfold f at hp
  linarith

variable {J : Type*} [Fintype J] [Nonempty J] (s : ℕ → J → ℝ) (η : ℝ)

def weight (t : ℕ) (j : J) := ∏ u ∈ range t, (1-η*s u j)
def total (t : ℕ) := ∑ j, weight s η t j
def normalized (t : ℕ) (j : J) := weight s η t j / total s η t
def average (t : ℕ) := ∑ j, normalized s η t j * s t j

variable {s η} (hη : 0 < η) (hsmall : η ≤ 1/2) (hs : ∀ t j, |s t j| ≤ 1)
include hη hsmall hs

omit hsmall [Fintype J] [Nonempty J] in
lemma step_bound (t : ℕ) (j : J) : |η*s t j| ≤ η := by
  rw [abs_mul,abs_of_pos hη]
  exact mul_le_of_le_one_right hη.le (hs t j)

omit [Fintype J] [Nonempty J] in
lemma factor_pos (t : ℕ) (j : J) : 0 < 1-η*s t j := by
  have h := (le_abs_self _).trans (step_bound hη hs t j)
  linarith

omit [Fintype J] [Nonempty J] in
lemma weight_pos (t : ℕ) (j : J) : 0 < weight s η t j :=
  Finset.prod_pos fun u _ => factor_pos hη hsmall hs u j

lemma total_pos (t : ℕ) : 0 < total s η t :=
  Finset.sum_pos (fun j _ => weight_pos hη hsmall hs t j) univ_nonempty

theorem potential_upper (T : ℕ) :
    Real.log (total s η T) ≤ Real.log (Fintype.card J) - η * ∑ t ∈ range T, average s η t := by
  induction T with
  | zero => simp [total,weight]
  | succ t ih =>
    have h := total_pos hη hsmall hs t
    have he : total s η (t+1) / total s η t = 1-η*average s η t := by
      rw [div_eq_iff h.ne',sub_mul,one_mul]
      have hstep : total s η (t+1) = total s η t - ∑ j, weight s η t j * (η*s t j) := by
        unfold total weight
        simp only [prod_range_succ,mul_sub,mul_one,sum_sub_distrib]
      rw [hstep]
      congr 1
      rw [average,Finset.mul_sum,Finset.sum_mul]
      exact sum_congr rfl fun j _ => by rw [normalized]; field_simp
    have h' := total_pos hη hsmall hs (t+1)
    have ht := Real.log_le_sub_one_of_pos (div_pos h' h)
    rw [Real.log_div h'.ne' h.ne',he] at ht
    rw [sum_range_succ]
    linarith only [ih,ht]

omit [Nonempty J] in
theorem potential_lower (T : ℕ) (j : J) :
    -η*(∑ t ∈ range T, s t j) - T*η^2 ≤ Real.log (total s η T) := by
  refine le_trans ?_ (Real.log_le_log (weight_pos hη hsmall hs T j)
    (show weight s η T j ≤ total s η T from single_le_sum
      (fun i _ => (weight_pos hη hsmall hs T i).le) (mem_univ j)))
  induction T with
  | zero => simp [weight]
  | succ t ih =>
    have he : weight s η (t+1) j = weight s η t j*(1-η*s t j) := prod_range_succ _ _
    rw [he,Real.log_mul (weight_pos hη hsmall hs _ _).ne' (factor_pos hη hsmall hs _ _).ne',
      sum_range_succ,Nat.cast_succ]
    have hh := step_bound hη hs t j
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hsq
    linarith only [ih,hsq,log_lower (hh.trans hsmall)]

theorem regret {T : ℕ} (ht : 0 < (T:ℝ)) (ht' : Real.log (Fintype.card J) ≤ T*η^2) (j : J) :
    (∑ t ∈ range T, average s η t)/T - 2*η ≤ (∑ t ∈ range T, s t j)/T := by
  rw [sub_le_iff_le_add,div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne']
  apply le_of_mul_le_mul_left _ hη
  linarith only [potential_upper hη hsmall hs T,potential_lower hη hsmall hs T j,ht']

end FreeOrder.Upper.MW
end
