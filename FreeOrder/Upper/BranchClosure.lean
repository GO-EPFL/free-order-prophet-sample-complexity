import FreeOrder.Upper.BottomSecond
import FreeOrder.Statistics.BoundedReduction
import FreeOrder.FullInfo.StrongMean

/-! The two algorithms use different accuracy constants and budgets.
Taking their maxima preserves the two strict improvements. -/
open FreeOrder.Model FreeOrder.FullInfo FreeOrder.Statistics
noncomputable section
namespace FreeOrder.Upper.Bottom

def FirstRate (C : ℝ) : Prop :=
  ∃ a κ K D : ℝ, 0 < a ∧ 0 < κ ∧ 0 < K ∧ 0 < D ∧
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      ∃ j : ℕ, (j:ℝ) ≤ D*m ∧ ∃ L : Learner n j, firstTask C a κ K m L

theorem branches_of_load (small : FirstRate Cert.IID.Scalar.fraction)
    (hload : loadEstimate Cert.Scalar.root) : BranchRates Cert.IID.Scalar.fraction := by
  obtain ⟨a,κ,K,D,ha,hκ,hK,hD,hfirst⟩ := small
  obtain ⟨ρ,J,hρ,_,hsecond⟩ := Slots.second_rate Cert.Scalar.calibrated hload ha
  have he : Cert.Path.γ Cert.Scalar.root = Cert.IID.Scalar.fraction := fraction_eq.symm
  rw [he] at hsecond
  refine ⟨a,κ,ρ,max K J,max D 2,ha,hκ,hρ,hK.trans_le (le_max_left _ _),
    hD.trans_le (le_max_left _ _),?_⟩
  intro n m hn hm
  obtain ⟨j,hj,L,hL⟩ := hfirst n m hn hm
  obtain ⟨R,hR⟩ := hsecond n m hn hm
  have hm0 := Nat.cast_nonneg (α:=ℝ) m
  constructor
  · refine ⟨j,hj.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm0),L,hL.1,?_⟩
    intro P hP ht hb
    obtain ⟨hp,hr⟩ := hL.2 P hP ht hb
    have hx := div_le_div_of_nonneg_right (le_max_left K J) hm0
    exact ⟨(sub_le_sub_left hx _).trans hp,fun i => (sub_le_sub_left hx _).trans (hr i)⟩
  · refine ⟨m+m,?_,R,hR.1,?_⟩
    · rw [Nat.cast_add,← two_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hm0
    intro P hP hb
    obtain ⟨hp,hr⟩ := hR.2 P hP hb
    have hx := div_le_div_of_nonneg_right (le_max_right K J) hm0
    exact ⟨(sub_le_sub_left hx _).trans hp,fun i => (sub_le_sub_left hx _).trans (hr i)⟩

theorem branches_of_search (first : FirstRate Cert.IID.Scalar.fraction)
    (small : Cert.firstFailure Cert.makeTable Cert.initial 85 = none)
    (large : Cert.Large.verify Cert.Large.make Cert.panels = true) :
    BranchRates Cert.IID.Scalar.fraction :=
  branches_of_load first (load_of_search small (large_check_iff_search.mp large))

end FreeOrder.Upper.Bottom
end
