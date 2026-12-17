import FreeOrder.Statistics.MatchingSampleBounds
import Mathlib.Algebra.Order.Floor.Semiring

/-! The two elementary changes of budget in Sections 8 and 10, with
the convention that zero error targets the universal constant. -/
open FreeOrder.Model
open scoped Classical
noncomputable section
namespace FreeOrder.Statistics

def horizonScale (ε : ℝ) (n : ℕ) : ℝ :=
  if ε = 0 then (n : ℝ) else min (n : ℝ) (1/ε)

theorem finite_minimum {ε : ℝ} {n : ℕ} (h : ∃ k, FeasibleAt ε n k) :
    sampleComplexityAt ε n < ⊤ ∧
    FeasibleAt ε n (sampleComplexityAt ε n).toNat ∧
    ∀ k, FeasibleAt ε n k → (sampleComplexityAt ε n).toNat ≤ k := by
  let a := sInf {k | FeasibleAt ε n k}
  have ha : FeasibleAt ε n a := Nat.sInf_mem h
  have low : ∀ k, FeasibleAt ε n k → a ≤ k := fun _ h' =>
    Nat.sInf_le (s := {k | FeasibleAt ε n k}) h'
  have he : sampleComplexityAt ε n = a := by
    apply le_antisymm
    · exact sInf_le ⟨a, ha, rfl⟩
    · apply le_sInf
      rintro _ ⟨k,hk,rfl⟩
      exact_mod_cast low k hk
  rw [he, ENat.toNat_coe]
  exact ⟨ENat.coe_lt_top _, ha, low⟩

theorem uniform_eq_sup (ε : ℝ)
    (mon : ∀ n i j, i ≤ j → FeasibleAt ε n i → FeasibleAt ε n j) :
    sampleComplexity ε = ⨆ n, sampleComplexityAt ε n := by
  apply le_antisymm
  · by_cases h : (⨆ n, sampleComplexityAt ε n) = ⊤
    · rw [h]; exact le_top
    let b := ⨆ n, sampleComplexityAt ε n
    have hb : (b.toNat : ℕ∞) = b := ENat.coe_toNat h
    have hf : FeasibleBudget ε b.toNat := by
      intro n
      have hn : sampleComplexityAt ε n ≤ b :=
        le_iSup (fun t => sampleComplexityAt ε t) n
      have he : ∃ k, FeasibleAt ε n k := by
        by_contra hne
        have hem : {x : ℕ∞ | ∃ k : ℕ, FeasibleAt ε n k ∧ (k : ℕ∞) = x} = ∅ := by
          ext x
          exact ⟨fun ⟨k,hk,_⟩ => (hne ⟨k,hk⟩).elim, fun hx => hx.elim⟩
        unfold sampleComplexityAt at hn
        rw [hem,sInf_empty] at hn
        exact h (top_unique hn)
      obtain ⟨ht,hmin,_⟩ := finite_minimum he
      apply mon _ _ _ _ hmin
      exact ENat.toNat_le_toNat hn h
    exact sInf_le ⟨_,hf,hb⟩
  · apply iSup_le
    intro n
    apply le_sInf
    rintro _ ⟨k,hk,rfl⟩
    exact sInf_le ⟨k,hk n,rfl⟩

theorem lower_budget_arithmetic {a b ε : ℝ} {n k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (he : 0 ≤ ε) (hk : 1 ≤ k)
    (h : (n : ℝ) < b * (k+1) ∨ a/(k+1) ≤ ε) :
    min (1/(2*b)) (a/2) * horizonScale ε n ≤ k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 0 ≤ horizonScale ε n := by
    unfold horizonScale
    split
    · exact Nat.cast_nonneg _
    · exact le_min (Nat.cast_nonneg _) (by positivity)
  rcases h with h|h
  · have hn : horizonScale ε n ≤ n := by
      unfold horizonScale
      split
      · exact le_rfl
      · exact min_le_left _ _
    refine (mul_le_mul (min_le_left _ _) hn hs (by positivity : 0 ≤ 1/(2*b))).trans ?_
    rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 2*b)]
    nlinarith
  · have hε : 0 < ε := lt_of_lt_of_le (by positivity) h
    rw [horizonScale, if_neg hε.ne'] at hs ⊢
    refine (mul_le_mul (min_le_right _ _) (min_le_right _ _) hs (by positivity : 0 ≤ a/2)).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hε]
    have := (div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mp h
    nlinarith

end FreeOrder.Statistics
