import FreeOrder.Lower.HKUniform
import FreeOrder.Lower.HardPair

/-! A pair of actual bounded i.i.d. products, uniform in the learner.
Only the defining integral of the Hill--Kertz constant is used here. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo
namespace FreeOrder.Lower

theorem iid_hard_pair :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ IdenticalPair Cert.IID.Scalar.fraction a B := by
  obtain ⟨hlo,hhi⟩ := Cert.IID.Scalar.fractionBounds
  have hc : 0 < Cert.IID.Scalar.fraction := by linarith
  have h1 : Cert.IID.Scalar.fraction < 1 := by linarith
  exact HillKertz.hard_pair_of_second hc h1 iid_root_integral
    (HillKertz.second_world_uniform hc h1 iid_root_integral)

/-- Explicit quantifier order, including all private randomness and
arbitrary precommitted permutations chosen by the training algorithm. -/
theorem iid_linear_lower :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
      ∀ n k : ℕ, 1 ≤ k → B * (k+1) ≤ n →
      ∃ P Q : Instance n, P.HasPositiveFiniteMaximum ∧ Q.HasPositiveFiniteMaximum ∧
        (∀ i j, P.law i = P.law j) ∧ (∀ i j, Q.law i = Q.law j) ∧
        (∀ i, ∀ᵐ x ∂P.law i, x ≤ B * (k+1)) ∧ (∀ i, ∀ᵐ x ∂Q.law i, x ≤ B * (k+1)) ∧
        ∀ L : Learner n k,
          L.expectedReward P ≤ (Cert.IID.Scalar.fraction - a / (k+1)) * P.expectedMaximum ∨
          L.expectedReward Q ≤ (Cert.IID.Scalar.fraction - a / (k+1)) * Q.expectedMaximum :=
  iid_hard_pair

theorem finite_lower_at_iid_root :
    ∃ c ε₀ : ℝ, ∃ n₀ : ℕ, 0 < c ∧ 0 < ε₀ ∧
      ∀ n ≥ n₀, ∀ k : ℕ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        (∃ L : Learner n k, L.Guarantees (Cert.IID.Scalar.fraction - ε)) →
        c * horizonScale ε n ≤ k := by
  obtain ⟨a,B,ha,hB,hpair⟩ := iid_hard_pair
  refine ⟨min (1/(2*B)) (a/2),a/4,⌈2*B⌉₊,by positivity,by positivity,?_⟩
  intro n hn k ε he he' hf
  have hconstraint (m : ℕ) (hm : 1 ≤ m)
      (h : ∃ L : Learner n m, L.Guarantees (Cert.IID.Scalar.fraction - ε)) :
      (n:ℝ) < B*(m+1) ∨ a/(m+1) ≤ ε := by
    rcases lt_or_ge (n:ℝ) (B*(m+1)) with hsmall|hbig
    · exact Or.inl hsmall
    right
    obtain ⟨P,Q,hP,hQ,_,_,_,_,hbad⟩ := hpair n m hm hbig
    obtain ⟨L,hL⟩ := h
    have H : Cert.IID.Scalar.fraction - ε ≤ Cert.IID.Scalar.fraction - a/(m+1) := by
      rcases hbad L with h'|h'
      · exact le_of_mul_le_mul_right ((hL P hP).trans h') hP.2
      · exact le_of_mul_le_mul_right ((hL Q hQ).trans h') hQ.2
    linarith
  have hk : 1 ≤ k := by
    by_contra! h
    obtain ⟨L,hL⟩ := hf
    have hh := hconstraint 1 le_rfl ⟨L.pad h.le,fun P hp => by
      rw [Learner.pad_payoff]; exact hL P hp⟩
    have hn' : 2*B ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    norm_num at hh
    rcases hh with hh|hh <;> linarith
  exact lower_budget_arithmetic ha hB he hk (hconstraint k hk hf)

end FreeOrder.Lower
end
