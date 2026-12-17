import FreeOrder.Upper.BottomEmpirical

/-! All empirical scores, even after optimizing with these same two
training blocks, transfer simultaneously to the true auxiliary laws. -/
open MeasureTheory Set Filter FreeOrder.Model FreeOrder.Upper.Grouping
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots
variable {n k : ℕ} {L C : ℝ}

def ValidComparison (P : Instance n) (J : Finset (Fin n)) (N : ℕ) [NeZero N]
    (y : Reservoir n k) [NeZero k] (L C : ℝ) : Prop :=
  ∃ hy : ∀ i j, 0 ≤ y i j,
    ∃ hp : groupMass P Jᶜ (Ioi 0) ≤ N,
    ∃ hq : groupMass (empirical y hy) Jᶜ (Ioi 0) ≤ N,
    let Q := grouped P J N hp
    let W := grouped (empirical y hy) J N hq
    (∀ s, ∀ᵐ x ∂W.law s, x ≤ 1) ∧
    CutError W Q (1/L^2) ∧
    ∀ R : Rule (J.card+N), (∀ i, IsUpperSet (R.take i)) →
      ∀ i, |score W C (baseSchedule R).plan i - score Q C (baseSchedule R).plan i| ≤ 3/L^2

theorem valid_of_array (P : Instance n) (J : Finset (Fin n)) (N : ℕ) [NeZero N]
    (y : Reservoir n k) [NeZero k] (hL : 2 ≤ L) (hN : L^8 ≤ N)
    (hC : C ∈ Icc (0:ℝ) 1) (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (hp : P.positiveCount ≤ L) (hy : ∀ i j, y i j ∈ Icc (0:ℝ) 1)
    (h : ArrayError P y J (1/L^2)) : ValidComparison P J N y L C := by
  have hm := groupMass_le_total P Jᶜ hp
  have hL' : 1 ≤ L := by linarith
  have hsmall : 1/L^2 ≤ 1 :=
    (div_le_one (by positivity : 0 < L^2)).mpr (one_le_pow₀ hL')
  have hb : groupMass P Jᶜ (Ioi 0) + 1/L^2 ≤ N := by
    have he := pow_le_pow_right₀ hL' (by decide : 2 ≤ 8)
    nlinarith only [he,hm,hN,hsmall,hL,sq_nonneg (L-2)]
  have hx : groupMass P Jᶜ (Ioi 0) ≤ N := le_trans (le_add_of_nonneg_right (by positivity)) hb
  have hy0 := fun i j => (hy i j).1
  have hq := empirical_valid P y J N hy0 h hb
  have hD := grouped_cut_error P y J N hy0 h hx hq
  have hB := empirical_bounded y hy0 (fun i j => (hy i j).2)
  have hv := auxiliary_bounded (empirical y hy0) _ (slots_feasible (empirical y hy0) J N hq) hB
  refine ⟨hy0,hx,hq,hv,hD,?_⟩
  intro R hu i
  rw [show 3/L^2 = 3*(1/L^2) by ring]
  exact all_score_errors _ _ R hD hu hv (auxiliary_bounded P _ (slots_feasible P J N hx) hP) hC i

theorem actual_score_transfer {K : ℝ} (hK : 0 < K) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k], ∀ {n : ℕ} (P : Instance n) (L C : ℝ) (N : ℕ)
      [NeZero N], P.positiveCount ≤ L → 2 ≤ L → L ≤ K*Real.log k → L^8 ≤ N →
      C ∈ Icc (0:ℝ) 1 → (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) →
      ∃ F : Set (Reservoir n k × Reservoir n k), MeasurableSet F ∧
        ((P.reservoirLaw k).prod (P.reservoirLaw k)).real F ≤ 2/k ∧
        ∀ z ∉ F, let J := chosen L z.1;
          (J.card:ℝ) ≤ 2*L^5 ∧ (∀ i ∉ J, (P.law i).real (Ioi 0) ≤ 2/L^4) ∧
            ValidComparison P J N z.2 L C := by
  filter_upwards [grouping_two_blocks hK] with k hk
  intro inst n P L C N instN hp hL hLK hN hC hb
  obtain ⟨F,hF,hprob,hgood⟩ := hk P L hp (by linarith) hLK
  let Ω := Reservoir n k × Reservoir n k
  let μ := (P.reservoirLaw k).prod (P.reservoirLaw k)
  let G : Set Ω := {z | ∀ i j, z.2 i j ∈ Icc (0:ℝ) 1}
  have hG : MeasurableSet G := by
    simp only [G,setOf_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_Icc.preimage ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd))
  have hg : ∀ᵐ z ∂μ, z ∈ G := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    exact ((P.reservoir_coordinate k i j).comp measurePreserving_snd).quasiMeasurePreserving.ae
      ((P.nonnegative i).and (hb i))
  have hz : μ.real Gᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (ae_iff.mp hg)
  refine ⟨F ∪ Gᶜ,hF.union hG.compl,?_,?_⟩
  · exact (measureReal_union_le _ _).trans ((add_le_add hprob hz.le).trans_eq (add_zero _))
  intro z hz' J
  obtain ⟨hj,hrare,he⟩ := hgood z (fun h => hz' (Or.inl h))
  have hval : z ∈ G := Classical.byContradiction fun h => hz' (Or.inr h)
  exact ⟨hj,hrare,valid_of_array P J N z.2 hL hN hC hb hp hval he⟩

end FreeOrder.Upper.Slots
end
