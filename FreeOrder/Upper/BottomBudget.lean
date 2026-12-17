import FreeOrder.Upper.BottomUnbounded
import FreeOrder.Statistics.Completion

/-! A bounded reward-and-reach guarantee yields the two sample budgets.
At the exact endpoint, an integer multiple of the horizon suffices. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open scoped Classical
namespace FreeOrder.Upper.Bottom

def BoundedRate (C : ℝ) : Prop :=
  ∃ ρ K D : ℝ, 0 < ρ ∧ 0 < K ∧ 0 < D ∧ C+ρ ≤ 997/1000 ∧
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
    ∃ k : ℕ, (k:ℝ) ≤ D*m ∧ ∃ L : Learner n k,
      boundedGuarantee L C (ρ * min (1/(n:ℝ)) (1/(1+Real.log (m:ℝ)))) (K/m)
        (2*(1+Real.log (m:ℝ)))

def OuterRate (C ρ A E : ℝ) : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
  ∃ k : ℕ, (k:ℝ) ≤ A * m ∧ ∃ L : Learner n k,
    L.Guarantees (C + ρ * min (1/(n:ℝ)) (1/(1+Real.log (m:ℝ))) - E/m)

variable {C ρ A E : ℝ}

theorem outer_of_bounded (hC : 0 ≤ C) (h : BoundedRate C) :
    ∃ ρ A E : ℝ, 0 < ρ ∧ 1 ≤ A ∧ 1 ≤ E ∧ C ≤ 1 ∧ OuterRate C ρ A E := by
  obtain ⟨ρ,K,D,hρ,hK,hD,hsmall,hlearn⟩ := h
  refine ⟨ρ,D+2,1000002*K+2000002,hρ,by linarith,by linarith,by linarith,?_⟩
  intro n m hn hm
  obtain ⟨k,hk,L,hL⟩ := hlearn n m hn hm
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hlog := Real.log_nonneg hm'
  let s := min (1/(n:ℝ)) (1/(1+Real.log (m:ℝ)))
  have hs : 0 ≤ s := by unfold s; positivity
  have hu : s ≤ 1 := (min_le_left _ _).trans ((div_le_one (by linarith : 0 < (n:ℝ))).mpr hn')
  have hle : C+ρ*s ≤ 997/1000 :=
    (add_le_add le_rfl (mul_le_of_le_one_right hρ.le hu)).trans hsmall
  refine ⟨m+(m+k),?_,bottomLearner (scaleLearner L hm) hm,?_⟩
  · push_cast
    linarith
  have hh := unbounded_of_bounded L hm hC (mul_nonneg hρ.le hs) (by positivity : 0 ≤ K/m) hle hL
  exact transfer_guarantee hh (le_of_eq (by unfold s; ring))

def trivialLearner (n k : ℕ) : Learner n k where
  Seed := Unit
  seedLaw := Measure.dirac ()
  policy := (firstAbove 0).changeSeed (fun _ => ()) measurable_const

lemma trivial_guarantee (n k : ℕ) {r : ℝ} (hr : r ≤ 0) :
    (trivialLearner n k).Guarantees r := fun P _ =>
  (mul_nonpos_of_nonpos_of_nonneg hr P.expectedMaximum_nonnegative).trans
    (payoff_nonneg (trivialLearner n k).policy P ((P.reservoirLaw k).prod (trivialLearner n k).seedLaw))

theorem approximate_budget (hρ : 0 < ρ) (hA : 1 ≤ A) (hE : 1 ≤ E)
    (hC : C ≤ 1) (h : OuterRate C ρ A E) (n k : ℕ) (hk : 1 ≤ k) :
    ∃ L : Learner n k, L.Guarantees (C-2*A*E/k) := by
  have hA' := zero_lt_one.trans_le hA
  have hE' := zero_lt_one.trans_le hE
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  by_cases hn : 1 ≤ n
  · rcases lt_or_ge (k:ℝ) A with hsmall|hbig
    · refine ⟨trivialLearner n k,trivial_guarantee _ _ (sub_nonpos.mpr (hC.trans ?_))⟩
      rw [le_div_iff₀ hk']
      nlinarith only [hsmall,hA,mul_le_mul_of_nonneg_left hE hA'.le]
    let m := ⌊(k:ℝ)/A⌋₊
    have hm : 1 ≤ m := (Nat.one_le_floor_iff _).mpr ((one_le_div hA').mpr hbig)
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hm0 := zero_lt_one.trans_le hm'
    have hlow : A*m ≤ k := by
      rw [mul_comm]
      exact (le_div_iff₀ hA').mp (Nat.floor_le (by positivity))
    have hhigh : (k:ℝ) ≤ 2*A*m := by
      have hi : (k:ℝ)/A < m+1 := Nat.lt_floor_add_one _
      have ht := (div_lt_iff₀ hA').mp hi
      linarith only [ht,mul_le_mul_of_nonneg_left hm' hA'.le]
    obtain ⟨j,hj,L,hL⟩ := h n m hn hm
    have hjk : j ≤ k := by exact_mod_cast hj.trans hlow
    have herr : E/m ≤ 2*A*E/k := (div_le_div_iff₀ hm0 hk').mpr (by
      linarith only [mul_le_mul_of_nonneg_left hhigh hE'.le])
    have hlog := Real.log_nonneg hm'
    have hs : 0 ≤ ρ * min (1/(n:ℝ)) (1/(1+Real.log (m:ℝ))) := by positivity
    refine ⟨L.pad hjk,fun P hp => ?_⟩
    rw [Learner.pad_payoff]
    exact transfer_guarantee hL (by linarith only [hs,herr]) P hp
  · have he : n = 0 := by omega
    subst n
    refine ⟨trivialLearner 0 k,fun P hp => ?_⟩
    have hzero (x : Values 0) : Instance.maximum x = 0 :=
      le_antisymm (Instance.maximum_le _ le_rfl fun i => Fin.elim0 i) (Instance.maximum_nonnegative _)
    have hpos := hp.2
    simp [Instance.expectedMaximum,hzero] at hpos

theorem exact_budget (hρ : 0 < ρ) (hA : 1 ≤ A) (hE : 1 ≤ E)
    (h : OuterRate C ρ A E) :
    ∃ K : ℝ, ∃ n₀ : ℕ, 0 < K ∧ ∀ n ≥ n₀, ∃ k : ℕ, (k:ℝ) ≤ K*n ∧ ∃ L : Learner n k,
      L.Guarantees C := by
  have hE' := zero_lt_one.trans_le hE
  have hA' := zero_lt_one.trans_le hA
  let D := ⌈2*E/ρ⌉₊
  have hd : 0 < D := Nat.ceil_pos.mpr (by positivity)
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  have hdE : 2*E ≤ D*ρ := (div_le_iff₀ hρ).mp (Nat.le_ceil _)
  refine ⟨A*D,max 1 ⌈Real.log (D:ℝ)⌉₊,by positivity,?_⟩
  intro n hn
  have hn' := (le_max_left _ _).trans hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hlogD : Real.log (D:ℝ) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  let m := D*n
  have hm : 1 ≤ m := Nat.mul_pos hd hn'
  have hm' : (m:ℝ) = D*n := Nat.cast_mul _ _
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hlog : 1 + Real.log (m:ℝ) ≤ 2*n := by
    rw [hm',Real.log_mul hd'.ne' hn0.ne']
    linarith only [Real.log_le_sub_one_of_pos hn0,hlogD]
  have hlog' := Real.log_nonneg hm1
  have hs : 1/(2*(n:ℝ)) ≤ min (1/(n:ℝ)) (1/(1+Real.log (m:ℝ))) :=
    le_min (one_div_le_one_div_of_le hn0 (by linarith))
      (one_div_le_one_div_of_le (by positivity) hlog)
  have herr : E/m ≤ ρ*(1/(2*(n:ℝ))) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hm0 (by positivity),hm']
    linarith only [mul_le_mul_of_nonneg_right hdE hn0.le]
  obtain ⟨k,hk,L,hL⟩ := h n m hn' hm
  refine ⟨k,hk.trans_eq (by rw [hm',mul_assoc]),L,transfer_guarantee hL ?_⟩
  exact le_sub_iff_add_le.mpr (add_le_add le_rfl (herr.trans (mul_le_mul_of_nonneg_left hs hρ.le)))

theorem prescribed_of_bounded (hC : 0 ≤ C) (h : BoundedRate C) :
    ∃ K : ℝ, ∃ n₀ : ℕ, 0 < K ∧ PrescribedBudget C K n₀ := by
  obtain ⟨ρ,A,E,hρ,hA,hE,hC',hout⟩ := outer_of_bounded hC h
  obtain ⟨K,n₀,hK,he⟩ := exact_budget hρ hA hE hout
  refine ⟨max (2*A*E) K,n₀,hK.trans_le (le_max_right _ _),?_,?_⟩
  · intro n k hk
    obtain ⟨L,hL⟩ := approximate_budget hρ hA hE hC' hout n k hk
    exact ⟨L,transfer_guarantee hL (sub_le_sub le_rfl
      (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))⟩
  intro n hn
  obtain ⟨k,hk,hL⟩ := he n hn
  exact ⟨k,hk.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)),hL⟩

end FreeOrder.Upper.Bottom
end
