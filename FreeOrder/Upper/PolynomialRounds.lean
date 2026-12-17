import FreeOrder.Upper.Weights

/-! An explicit bound on the number of calls to the weighted order
algorithm. The result controls each coordinate, with a separate
allowance for replacing true scores in the updates. -/
open Finset
noncomputable section
namespace FreeOrder.Upper.MW

variable {J : Type*} [Fintype J] [Nonempty J]

theorem empirical_rounds (s : ℕ → J → ℝ) (a : ℕ → J → ℝ)
    (m : ℕ) (hm : 2 ≤ m) {δ β : ℝ}
    (hs : ∀ t j, |s t j| ≤ 1) (hδ : ∀ t j, |a t j-s t j| ≤ δ)
    (hgood : ∀ t, β ≤ ∑ j, normalized s (1/(m:ℝ)^2) t j * a t j) :
    let T := 2*Fintype.card J*m^4
    ∀ j, β - 2*δ - 2/(m:ℝ)^2 ≤ (∑ t ∈ range T, a t j)/T := by
  let η := 1/(m:ℝ)^2
  let T := 2*Fintype.card J*m^4
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hη : 0 < η := by unfold η; positivity
  have hsmall : η ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hcard : (0:ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hT : 0 < (T:ℝ) := by unfold T; push_cast; positivity
  have hn (t : ℕ) : ∑ j, normalized s η t j = 1 := by
    unfold normalized
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self (total_pos hη hsmall hs t).ne'
  have ha (t : ℕ) : β - δ ≤ average s η t := by
    have he := sum_le_sum (s:=univ) (fun j _ =>
      mul_le_mul_of_nonneg_left ((abs_le.mp (hδ t j)).2)
        (show 0 ≤ normalized s η t j from div_nonneg
          (weight_pos hη hsmall hs t j).le (total_pos hη hsmall hs t).le))
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul] at he
    unfold average
    have hw : β ≤ ∑ j, normalized s η t j * a t j := hgood t
    linarith only [hw,he]
  have hlog : Real.log (Fintype.card J) ≤ T*η^2 := by
    have he : (T:ℝ)*η^2 = 2*Fintype.card J := by
      unfold T η
      push_cast
      field_simp
    rw [he]
    linarith only [Real.log_le_sub_one_of_pos hcard,hcard]
  have hl : β-δ ≤ (∑ t ∈ range T, average s η t)/T := by
    rw [le_div_iff₀ hT,mul_comm]
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      (sum_le_sum (s:=range T) fun t _ => ha t)
  intro _ j
  have hcomp : (∑ t ∈ range T, s t j)/T - δ ≤ (∑ t ∈ range T, a t j)/T := by
    have he := sum_le_sum (s:=range T) (fun t _ => (abs_le.mp (hδ t j)).1)
    rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib] at he
    rw [sub_le_iff_le_add,div_le_iff₀ hT,add_mul,div_mul_cancel₀ _ hT.ne']
    linarith
  have hr := regret hη hsmall hs hT hlog j
  change β - 2*δ - 2/(m:ℝ)^2 ≤ (∑ t ∈ range T, a t j)/T
  rw [show 2/(m:ℝ)^2 = 2*η by unfold η; ring]
  linarith only [hr,hcomp,hl]

end FreeOrder.Upper.MW
end
