import FreeOrder.Model.Policy
import Mathlib.Order.WellFounded
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Bellman regret for a precommitted, possibly training-dependent order.
The value schedule is indexed by position, so it applies to an arbitrary
order in an i.i.d. instance. No distributional condition is needed for
the pathwise identity. -/
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Model.Plan
noncomputable section
variable {n : ℕ} {S : Type} [MeasurableSpace S] (π : Plan n S)

def alive (z : Values n × S) (m : ℕ) : Prop :=
  ∀ j, (π.rank z.2 j).val < m → ¬ π.accept z.2 z.1 j

def potential (v : ℕ → ℝ) (z : Values n × S) (m : ℕ) : ℝ :=
  if π.alive z m then v m else 0

lemma alive_rank (z : Values n × S) (i : Fin n) :
    π.alive z (π.rank z.2 i).val ↔ π.reaches z.2 z.1 i := Iff.rfl

lemma alive_next (z : Values n × S) (i : Fin n) :
    π.alive z ((π.rank z.2 i).val+1) ↔
      π.reaches z.2 z.1 i ∧ ¬ π.accept z.2 z.1 i := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h i (Nat.lt_succ_self _)⟩
  · rintro ⟨h,hi⟩ j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|he
    · exact h j hlt
    · have : j = i := (π.rank z.2).injective (Fin.ext he)
      exact this ▸ hi

def actionRegret (v : ℕ → ℝ) (z : Values n × S) (i : Fin n) : ℝ :=
  let t := v ((π.rank z.2 i).val+1)
  if π.reaches z.2 z.1 i then
    max (z.1 i) t - if π.accept z.2 z.1 i then z.1 i else t
  else 0

def surprise (v : ℕ → ℝ) (z : Values n × S) (i : Fin n) : ℝ :=
  let t := (π.rank z.2 i).val
  if π.reaches z.2 z.1 i then max (z.1 i) (v (t+1)) - v t else 0

lemma actionRegret_nonneg (v : ℕ → ℝ) (z : Values n × S) (i : Fin n) :
    0 ≤ π.actionRegret v z i := by
  unfold actionRegret
  dsimp only
  split_ifs
  · exact sub_nonneg.mpr (le_max_left _ _)
  · exact sub_nonneg.mpr (le_max_right _ _)
  · exact le_rfl

lemma bellman_increment (v : ℕ → ℝ) (z : Values n × S) (i : Fin n) :
    (π.selected i).indicator (fun a => a.1 i) z + π.actionRegret v z i =
      π.potential v z (π.rank z.2 i).val -
      π.potential v z ((π.rank z.2 i).val+1) + π.surprise v z i := by
  by_cases hr : π.reaches z.2 z.1 i <;> by_cases ha : π.accept z.2 z.1 i <;>
    simp [Set.indicator, selected, wins, actionRegret, potential, surprise,
      π.alive_rank, π.alive_next, hr, ha]

theorem telescoping (v : ℕ → ℝ) (hv : v n = 0) (z : Values n × S) :
    π.reward z + ∑ i, π.actionRegret v z i = v 0 + ∑ i, π.surprise v z i := by
  unfold reward
  rw [← Finset.sum_add_distrib]
  simp_rw [π.bellman_increment]
  rw [Finset.sum_add_distrib]
  congr 1
  let f := π.potential v z
  let g := fun m : ℕ => f m - f (m+1)
  change ∑ i, g (π.rank z.2 i).val = _
  rw [Equiv.sum_comp (π.rank z.2) (fun j : Fin n => g j.val),
    Fin.sum_univ_eq_sum_range g]
  have ht : ∑ i ∈ Finset.range n, g i = f 0 - f n := by
    unfold g
    rw [← neg_sub (f n) (f 0), ← Finset.sum_range_sub f, ← Finset.sum_neg_distrib]
    simp only [neg_sub]
  rw [ht]
  simp [f, potential, alive, hv]

/-- Reaching label i at a given position is independent of its online value.
This includes the case where the position is chosen from all training samples. -/
def atRank (i j : Fin n) : Set (Values n × S) :=
  π.reached i ∩ {z | π.rank z.2 i = j}

lemma measurable_atRank (i j : Fin n) : MeasurableSet (π.atRank i j) := by
  have he : {s | π.rank s i = j} =
      ⋃ p : Equiv.Perm (Fin n), ⋃ (_ : p i = j),
       ⋂ a, ⋂ b, if p a < p b then {s | π.rank s a < π.rank s b}
                           else {s | π.rank s a < π.rank s b}ᶜ := by
    ext s
    simp only [mem_iUnion, mem_iInter, mem_setOf_eq]
    constructor
    · intro h
      refine ⟨π.rank s, h, ?_⟩
      intro a b
      split <;> simp_all
    · rintro ⟨p,hp,hs⟩
      have hrel (a b : Fin n) : π.rank s a < π.rank s b ↔ p a < p b := by
        specialize hs a b
        by_cases h : p a < p b
        · rw [if_pos h] at hs
          exact iff_of_true hs h
        · rw [if_neg h] at hs
          exact iff_of_false hs h
      have hmono : StrictMono (π.rank s ∘ p.symm) := by
        intro a b hab
        exact (hrel _ _).mpr (by simpa using hab)
      have hid : π.rank s ∘ p.symm = id := by
        exact le_antisymm hmono.le_id hmono.id_le
      have hi := congrFun hid (p i)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, id_eq] using hi.trans hp
  apply (π.reached_measurable i).inter
  change MeasurableSet (Prod.snd ⁻¹' {s | π.rank s i = j})
  rw [he]
  apply MeasurableSet.preimage _ measurable_snd
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  split
  · exact π.earlier _ _
  · exact (π.earlier _ _).compl
end
end FreeOrder.Model.Plan
