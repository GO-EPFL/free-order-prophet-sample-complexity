import FreeOrder.Lower.LinearLower

open FreeOrder.Model MeasureTheory
open scoped Classical

/-- The threshold in this test is the i.i.d. root. Both laws must be fixed
before the learner, and both have the same support bound. -/
theorem check_pair :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ n k : ℕ, 1 ≤ k → B * (k+1) ≤ n →
      ∃ P Q : Instance n, P.HasPositiveFiniteMaximum ∧ Q.HasPositiveFiniteMaximum ∧
        (∀ i j, P.law i = P.law j) ∧ (∀ i j, Q.law i = Q.law j) ∧
        (∀ i, ∀ᵐ x ∂P.law i, x ≤ B * (k+1)) ∧ (∀ i, ∀ᵐ x ∂Q.law i, x ≤ B * (k+1)) ∧
        ∀ L : Learner n k,
          L.expectedReward P ≤ (Cert.IID.Scalar.fraction - a / (k+1)) * P.expectedMaximum ∨
          L.expectedReward Q ≤ (Cert.IID.Scalar.fraction - a / (k+1)) * Q.expectedMaximum :=
  FreeOrder.Lower.iid_linear_lower

#print axioms check_pair
#print axioms FreeOrder.Lower.finite_lower_at_iid_root
