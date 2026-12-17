import FreeOrder.FullInfo.Extremal
import FreeOrder.FullInfo.Purification

/-!
# Finite identical-distribution obstructions above the Hill--Kertz ratio

Every ratio strictly larger than the root fails for one finite-support
i.i.d. instance at each sufficiently large horizon. The instance works
simultaneously for every hard training budget and every learner.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical
noncomputable section
namespace FreeOrder.FullInfo
open FreeOrder.Model

theorem finite_obstruction_of_hard {n : ℕ} [NeZero n] {r : ℝ}
    (hard : Cert.IID.Sharp.Hard r n) :
    ∃ P : Instance n, P.HasPositiveFiniteMaximum ∧
      (∀ i j, P.law i = P.law j) ∧
      (∀ i, ∃ s : Set ℝ, s.Finite ∧ ∀ᵐ x ∂P.law i, x ∈ s) ∧
      ∀ k, ∀ L : Learner n k, L.expectedReward P < r * P.expectedMaximum := by
  obtain ⟨X,hx,hs,hX,hp,hf⟩ := hard
  let μ := Cert.IID.Sharp.samples n
  let hm := fun i => (hx i).1
  let hn := fun i => (hx i).2.2.1
  let P := observedInstance (μ := μ) X hm hn
  have hmP := realization_integrable X hm hn (fun i => (hx i).2.1)
  have hcriterion : P.expectedMaximum =
      ∫ ω, Cert.IID.Order.prophet X ω ∂μ := by
    rw [realization_maximum X hm hn hX]
    exact congrArg (fun f => ∫ ω, f ω ∂μ) (iid_maximum_eq_prophet X hn)
  refine ⟨P, ⟨hmP, ?_⟩, hs, ?_, ?_⟩
  · rw [hcriterion]
    exact hp
  · intro i
    have hfinite := (hx i).2.2.2
    refine ⟨Set.range (X i), hfinite, ?_⟩
    exact (ae_map_iff (hm i).aemeasurable hfinite.measurableSet).mpr
      (ae_of_all _ fun ω => Set.mem_range_self ω)
  intro k L
  obtain ⟨π,hπ⟩ := learner_purification L P hmP
  apply lt_of_le_of_lt hπ
  rw [hcriterion, realization_payoff X hm hn hX]
  exact (hf _ (iid_plan_is_play X π)).2

theorem eventually_finite_obstruction {r : ℝ} (hr : Cert.IID.Scalar.fraction < r) :
    ∀ᶠ n : ℕ in atTop,
      ∃ P : Instance (n+1), P.HasPositiveFiniteMaximum ∧
        (∀ i j, P.law i = P.law j) ∧
        (∀ i, ∃ s : Set ℝ, s.Finite ∧ ∀ᵐ x ∂P.law i, x ∈ s) ∧
        ∀ k, ∀ L : Learner (n+1) k, L.expectedReward P < r * P.expectedMaximum :=
  (Cert.IID.Sharp.sharp hr).mono fun _ h => finite_obstruction_of_hard h

end FreeOrder.FullInfo
end
