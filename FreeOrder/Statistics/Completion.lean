import FreeOrder.Statistics.Transfer

/-! Converting reward comparisons into least hard budgets. All rounding,
the zero-budget case, and the exact endpoint use the same learner model. -/

namespace FreeOrder.Statistics
open FreeOrder.Model
open scoped Classical
noncomputable section

def PrescribedBudget (C K : ℝ) (n₀ : ℕ) : Prop :=
  (∀ n k : ℕ, 1 ≤ k → ∃ L : Learner n k, L.Guarantees (C - K / k)) ∧
  ∀ n ≥ n₀, ∃ k : ℕ, (k:ℝ) ≤ K * n ∧ ∃ L : Learner n k, L.Guarantees C

def IdenticalPair (C a B : ℝ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → B * (k+1) ≤ n →
  ∃ P Q : Instance n, P.HasPositiveFiniteMaximum ∧ Q.HasPositiveFiniteMaximum ∧
    (∀ i j, P.law i = P.law j) ∧ (∀ i j, Q.law i = Q.law j) ∧
    (∀ i, ∀ᵐ x ∂P.law i, x ≤ B * (k+1)) ∧ (∀ i, ∀ᵐ x ∂Q.law i, x ≤ B * (k+1)) ∧
    ∀ L : Learner n k, L.expectedReward P ≤ (C - a / (k+1)) * P.expectedMaximum ∨
      L.expectedReward Q ≤ (C - a / (k+1)) * Q.expectedMaximum

variable {C K B a ε : ℝ} {n₀ n k : ℕ}

theorem transfer_guarantee {r s : ℝ} {L : Learner n k} (h : L.Guarantees r)
    (hs : s ≤ r) : L.Guarantees s :=
  fun P hp => (mul_le_mul_of_nonneg_right hs hp.2.le).trans (h P hp)

theorem prescribed_min (h : PrescribedBudget C K n₀)
    (hC : optimalCompetitiveRatio ≤ C) (hK : 0 < K)
    (hn : n₀ ≤ n) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    ∃ k : ℕ, FeasibleAt ε n k ∧ (k:ℝ) ≤ (K+1) * horizonScale ε n := by
  obtain ⟨k,hk,L,hL⟩ := h.2 n hn
  have hm : FeasibleAt ε n k := ⟨L,transfer_guarantee hL ((sub_le_self _ hε).trans hC)⟩
  have hu : (k:ℝ) ≤ (K+1) * n := hk.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
  rcases hε.eq_or_lt with he|he
  · exact ⟨k,hm,by simpa [horizonScale,← he] using hu⟩
  rw [horizonScale,if_neg he.ne']
  rcases le_total (n:ℝ) (1/ε) with hmin|hmin
  · rw [min_eq_left hmin]; exact ⟨k,hm,hu⟩
  rw [min_eq_right hmin]
  let m := ⌈K/ε⌉₊
  have hme : K/ε ≤ (m:ℝ) := Nat.le_ceil _
  have hmp : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hme
  have hm1 : 1 ≤ m := by exact_mod_cast hmp
  obtain ⟨A,hA⟩ := h.1 n m hm1
  have herr : K/m ≤ ε := (div_le_iff₀ hmp).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ he).mp hme)
  refine ⟨m,⟨A,transfer_guarantee hA (sub_le_sub hC herr)⟩,?_⟩
  have hround : (m:ℝ) < K/ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hεinv : 1 ≤ 1/ε := (one_le_div he).mpr hε'
  rw [add_mul,one_mul,← mul_div_assoc,mul_one]
  exact hround.le.trans (add_le_add le_rfl hεinv)

theorem pair_constraint (h : IdenticalPair C a B)
    (hC : C ≤ optimalCompetitiveRatio) (hk : 1 ≤ k)
    (hF : FeasibleAt ε n k) :
    (n:ℝ) < B * (k+1) ∨ a/(k+1) ≤ ε := by
  rcases lt_or_ge (n:ℝ) (B * (k+1)) with hsmall|hbig
  · exact Or.inl hsmall
  right
  obtain ⟨P,Q,hP,hQ,_,_,_,_,hbad⟩ := h n k hk hbig
  obtain ⟨L,hL⟩ := hF
  have H : optimalCompetitiveRatio - ε ≤ C - a/(k+1) := by
    rcases hbad L with h'|h'
    · exact le_of_mul_le_mul_right ((hL P hP).trans h') hP.2
    · exact le_of_mul_le_mul_right ((hL Q hQ).trans h') hQ.2
  linarith

theorem matching_from_rewards (h : PrescribedBudget C K n₀) (h' : IdenticalPair C a B)
    (heq : optimalCompetitiveRatio = C) (hK : 0 < K) (ha : 0 < a) (hB : 0 < B) :
    ∃ c U ε₀ : ℝ, ∃ n₁ : ℕ, 0 < c ∧ 0 < U ∧ 0 < ε₀ ∧
      ∀ n ≥ n₁, ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        sampleComplexityAt ε n < ⊤ ∧
        c * horizonScale ε n ≤ ((sampleComplexityAt ε n).toNat : ℝ) ∧
        ((sampleComplexityAt ε n).toNat : ℝ) ≤ U * horizonScale ε n := by
  refine ⟨min (1/(2*B)) (a/2),K+1,min 1 (a/4),max n₀ ⌈2*B⌉₊,
    by positivity,by positivity,by positivity,?_⟩
  intro n hn ε hε hε'
  obtain ⟨k,hk,hku⟩ := prescribed_min h heq.le hK ((le_max_left _ _).trans hn)
    hε (hε'.trans (min_le_left _ _))
  obtain ⟨ht,hm,hmin⟩ := finite_minimum ⟨k,hk⟩
  let m := (sampleComplexityAt ε n).toNat
  have hm1 : 1 ≤ m := by
    by_contra! h0
    have hF : FeasibleAt ε n 1 := feasible_mono h0.le hm
    have hn' : 2*B ≤ (n:ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast (show ⌈2*B⌉₊ ≤ n from (le_max_right _ _).trans hn))
    have hcontra := pair_constraint h' heq.ge le_rfl hF
    have hεa := hε'.trans (min_le_right _ _)
    norm_num at hcontra
    rcases hcontra with hh|hh <;> linarith
  refine ⟨ht,lower_budget_arithmetic ha hB hε hm1 (pair_constraint h' heq.ge hm1 hm),?_⟩
  exact le_trans (by exact_mod_cast hmin k hk) hku

end
end FreeOrder.Statistics
