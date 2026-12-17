import FreeOrder.FullInfo.PolicyTransport

/-!
# A fixed plan as an observable sequential decision tree

This is a recursion principle restricted to the two constructors
needed by a deterministic fixed-order plan.  The event on which
the search continues has a Borel description in exactly the values
already observed. No measurability assumption on the sample space is
needed for this statement.
-/

open Set
open scoped Classical
noncomputable section
namespace FreeOrder.FullInfo
open FreeOrder.Model

variable {n : ℕ} {Ω : Type} (X : Fin n → Ω → ℝ) (π : Plan n Unit)

def past (k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => (π.rank () i).val < k

def running (k : ℕ) : Set Ω :=
  {ω | ∀ i, (π.rank () i).val < k → ¬ π.accept () (realization X ω) i}

theorem mem_past {k : ℕ} {i : Fin n} :
    i ∈ past π k ↔ (π.rank () i).val < k := by simp [past]

theorem past_step {k : ℕ} {i : Fin n} (hi : (π.rank () i).val = k) :
    past π (k+1) = insert i (past π k) := by
  ext j
  rw [Finset.mem_insert, mem_past, mem_past]
  constructor
  · intro hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|h
    · exact Or.inr h
    · exact Or.inl ((π.rank ()).injective (Fin.ext (h.trans hi.symm)))
  · rintro (rfl|h)
    · exact hi ▸ Nat.lt_succ_self _
    · omega

/-- The actual continuing event is the pullback of a Borel subset
of the coordinates revealed by the given prefix. -/
theorem running_observable (k : ℕ) :
    ∃ B : Set (past π k → ℝ), MeasurableSet B ∧
      running X π k = (fun ω (i : past π k) => X i.val ω) ⁻¹' B := by
  let extend : (past π k → ℝ) → Values n := fun z i =>
    if hi : i ∈ past π k then z ⟨i,hi⟩ else 0
  have hm : Measurable extend := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i ∈ past π k
    · simpa only [extend, dif_pos h] using (measurable_pi_apply (⟨i,h⟩ : past π k)
        (X := fun _ => ℝ))
    · simp only [extend, dif_neg h]
      exact measurable_const
  let B : Set (past π k → ℝ) :=
    ⋂ i : past π k, {z | π.accept () (extend z) i.val}ᶜ
  refine ⟨B, ?_, ?_⟩
  · apply MeasurableSet.iInter
    intro i
    exact ((π.measurable i.val).preimage (hm.prodMk measurable_const)).compl
  ext ω
  simp only [B, running, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_iInter,
    Set.mem_compl_iff]
  have he (i : Fin n) (hi : (π.rank () i).val < k) :
      π.accept () (extend (fun i : past π k => X i.val ω)) i ↔
      π.accept () (realization X ω) i := by
    apply π.observable
    intro j hj
    have hj' : j ∈ past π k := (mem_past π).mpr (lt_of_le_of_lt hj hi)
    simp [extend, hj', realization]
  constructor
  · intro h i a
    have hi := (mem_past π).mp i.property
    exact h i.val hi ((he i.val hi).mp a)
  · intro h i hi a
    exact h ⟨i,(mem_past π).mpr hi⟩ ((he i hi).mpr a)

theorem terminal_reward :
    (running X π n).indicator (realizationPayoff X π) = fun _ => 0 := by
  funext ω
  by_cases h : ω ∈ running X π n
  · rw [Set.indicator_of_mem h]
    unfold realizationPayoff Plan.reward
    apply Finset.sum_eq_zero
    intro i _
    exact Set.indicator_of_notMem (fun ha => h i (π.rank () i).isLt ha.2) _
  · exact Set.indicator_of_notMem h _

theorem reward_step {k : ℕ} {i : Fin n} (hi : (π.rank () i).val = k) :
    (running X π k).indicator (realizationPayoff X π) =
      (fun ω => (running X π k \ running X π (k+1)).indicator (X i) ω +
        (running X π (k+1)).indicator (realizationPayoff X π) ω) := by
  have ht : running X π (k+1) ⊆ running X π k :=
    fun _ ha j hj => ha j (Nat.lt_succ_of_lt hj)
  funext ω
  by_cases ha : ω ∈ running X π (k+1)
  · simp [ha, ht ha]
  by_cases hb : ω ∈ running X π k
  · have hwin : π.wins () (realization X ω) i := by
      refine ⟨fun j hj => hb j (by rw [← hi]; exact hj), ?_⟩
      by_contra hi'
      apply ha
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|h
      · exact hb j h
      · have he := (π.rank ()).injective (Fin.ext (h.trans hi.symm))
        exact he.symm ▸ hi'
    have hw : realizationPayoff X π ω = X i ω :=
      π.reward_of_wins (realization X ω, ()) i hwin
    simp [ha, hb, hw]
  · simp [ha, hb]

theorem plan_induction (P : Finset (Fin n) → Set Ω → (Ω → ℝ) → Prop)
    (leave : ∀ S R, P S R (fun _ => 0))
    (look : ∀ {S : Finset (Fin n)} {R A : Set Ω} {i : Fin n} {f : Ω → ℝ},
      i ∉ S → A ⊆ R →
      (∃ B : Set (↥(insert i S : Finset (Fin n)) → ℝ), MeasurableSet B ∧
        A = (fun ω (j : ↥(insert i S : Finset (Fin n))) => X j.val ω) ⁻¹' B) →
      P (insert i S) A f →
      P S R (fun ω => (R \ A).indicator (X i) ω + f ω)) :
    P ∅ Set.univ (realizationPayoff X π) := by
  have H (k : ℕ) (hk : k ≤ n) : P (past π k) (running X π k)
      ((running X π k).indicator (realizationPayoff X π)) := by
    induction hk using Nat.decreasingInduction with
    | self =>
      rw [terminal_reward]
      exact leave _ _
    | of_succ k hk ih =>
      let i := (π.rank ()).symm ⟨k,hk⟩
      have hi : (π.rank () i).val = k := by simp [i]
      have hp := past_step π hi
      have known := running_observable X π (k+1)
      rw [hp] at known ih
      rw [reward_step X π hi]
      exact look (fun hi' => (Nat.ne_of_lt ((mem_past π).mp hi')) hi)
        (fun _ ha j hj => ha j (Nat.lt_succ_of_lt hj)) known ih
  have h0 : running X π 0 = Set.univ := by ext; simp [running]
  have p0 : past π 0 = ∅ := by ext; simp [past]
  simpa only [p0, h0, Set.indicator_univ] using H 0 (Nat.zero_le _)

end FreeOrder.FullInfo
