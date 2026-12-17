import FreeOrder.Lower.LinearLower
import FreeOrder.FullInfo.RootAgreement
import FreeOrder.FullInfo.Purification

/-! It suffices to construct learners at the i.i.d. root, including exact
attainment for all large horizons. Their fixed-seed versions identify the
actual universal constant. The lower bound is already unconditional at
the root. This reduction has no computational premises. -/
noncomputable section
open FreeOrder.Model FreeOrder.FullInfo FreeOrder.Statistics
namespace FreeOrder

theorem root_converse : optimalCompetitiveRatio ≤ Cert.IID.Scalar.fraction :=
  optimalCompetitiveRatio_le.trans_eq fraction_eq.symm

theorem ratio_of_large_horizons {n₀ : ℕ}
    (h : ∀ n ≥ n₀, ∃ k : ℕ, ∃ L : Learner n k, L.Guarantees Cert.IID.Scalar.fraction) :
    optimalCompetitiveRatio = Cert.IID.Scalar.fraction := by
  apply le_antisymm root_converse
  have hknown : KnownGuarantee Cert.IID.Scalar.fraction := by
    intro n P hp
    obtain ⟨k,L,hL⟩ := h (max n n₀) (le_max_right _ _)
    have hfit : FeasibleAt (optimalCompetitiveRatio - Cert.IID.Scalar.fraction) (max n n₀) k :=
      ⟨L,by rwa [sub_sub_cancel]⟩
    obtain ⟨A,hA⟩ := feasible_shorter (le_max_left _ _) hfit
    obtain ⟨π,hπ⟩ := learner_purification A P hp.1
    rw [sub_sub_cancel] at hA
    exact ⟨π,(hA P hp).trans hπ⟩
  have hb : BddAbove {r | KnownGuarantee r} :=
    ⟨Cert.Scalar.fraction,fun _ h' => Cert.Order.noLarger (known_to_iid h')⟩
  exact le_csSup hb hknown

theorem finite_of_prescribed {K : ℝ} {n₀ : ℕ} (hK : 0 < K)
    (h : PrescribedBudget Cert.IID.Scalar.fraction K n₀) :
    ∃ c U ε₀ : ℝ, ∃ n₁ : ℕ, 0 < c ∧ 0 < U ∧ 0 < ε₀ ∧
      ∀ n ≥ n₁, ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        sampleComplexityAt ε n < ⊤ ∧
        c * horizonScale ε n ≤ ((sampleComplexityAt ε n).toNat : ℝ) ∧
        ((sampleComplexityAt ε n).toNat : ℝ) ≤ U * horizonScale ε n := by
  obtain ⟨a,B,ha,hB,hpair⟩ := Lower.iid_hard_pair
  have he := ratio_of_large_horizons (n₀ := n₀) (fun n hn => by
    obtain ⟨k,_,L,hL⟩ := h.2 n hn
    exact ⟨k,L,hL⟩)
  exact matching_from_rewards h hpair he hK ha hB

theorem uniform_of_prescribed {K : ℝ} {n₀ : ℕ} (hK : 0 < K)
    (h : PrescribedBudget Cert.IID.Scalar.fraction K n₀) :
    ∃ c U ε₀ : ℝ, 0 < c ∧ 0 < U ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        sampleComplexity ε < ⊤ ∧
        c / ε ≤ ((sampleComplexity ε).toNat : ℝ) ∧
        ((sampleComplexity ε).toNat : ℝ) ≤ U / ε :=
  uniform_of_finite (finite_of_prescribed hK h)

end FreeOrder
end
