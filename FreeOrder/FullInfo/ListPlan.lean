import FreeOrder.Model.Policy
import Mathlib.Data.List.Basic

/-!
# Realizing a deterministic threshold list as a precommitted plan

The threshold at label i is computed using the suffix strictly after i.
The list can use arbitrary continuation prices, independent of live values.
-/

noncomputable section
namespace FreeOrder.FullInfo
open MeasureTheory Set FreeOrder.Model
open scoped Classical

variable {n : ℕ}

def listRank (o : List (Fin n)) (h : o.Nodup ∧ ∀ i, i ∈ o) : Equiv.Perm (Fin n) :=
  let hlen : o.length = n := by
    have he : o.toFinset = Finset.univ := by ext i; simp [h.2 i]
    rw [← List.toFinset_card_of_nodup h.1, he, Finset.card_univ, Fintype.card_fin]
  let f : Fin n → Fin n := fun i =>
    ⟨o.idxOf i, (List.idxOf_lt_length_of_mem (h.2 i)).trans_eq hlen⟩
  have inj : Function.Injective f := fun i _ e =>
    (List.idxOf_inj (h.2 i)).mp (congrArg Fin.val e)
  Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩

def listPlan (o : List (Fin n)) (h : o.Nodup ∧ ∀ i, i ∈ o)
    (t : List (Fin n) → ℝ) : Plan n Unit where
  rank _ := listRank o h
  earlier i j := by
    by_cases hij : listRank o h i < listRank o h j <;> simp [hij]
  accept _ x i := ¬ x i < t (o.drop (o.idxOf i + 1))
  observable _ i _ _ he := by rw [he i le_rfl]
  measurable i := (measurableSet_lt
      ((measurable_pi_apply i).comp measurable_fst) measurable_const).compl

def scan (t : List (Fin n) → ℝ) : List (Fin n) → Values n → ℝ
  | [], _ => 0
  | i::l, x => if x i < t l then scan t l x else x i

private theorem scan_result (t : List (Fin n) → ℝ) (x : Values n)
    (o : List (Fin n)) (hn : o.Nodup) :
    (scan t o x = 0 ∧ ∀ j ∈ o, x j < t (o.drop (o.idxOf j + 1))) ∨
    (∃ i ∈ o, scan t o x = x i ∧ ¬ x i < t (o.drop (o.idxOf i + 1)) ∧
      ∀ j ∈ o, o.idxOf j < o.idxOf i → x j < t (o.drop (o.idxOf j + 1))) := by
  induction o with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨hif,hn'⟩ := List.nodup_cons.mp hn
    have drop_tail (j : Fin n) (hj : j ∈ l) :
        (i::l).drop ((i::l).idxOf j+1) = l.drop (l.idxOf j+1) := by
      have hne : i ≠ j := fun e => hif (e ▸ hj)
      rw [List.idxOf_cons_ne _ hne]
      rfl
    rw [scan]
    by_cases hit : x i < t l
    · rw [if_pos hit]
      rcases ih hn' with ⟨hr,ha⟩ | ⟨j,hj,hr,hj',ha⟩
      · left
        refine ⟨hr,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | h
        · simpa using hit
        · rw [drop_tail _ h]
          exact ha _ h
      · right
        refine ⟨j,List.mem_cons_of_mem i hj,hr,by rwa [drop_tail _ hj],?_⟩
        intro k hk hlt
        rcases List.mem_cons.mp hk with rfl | h
        · simpa using hit
        · have hne₁ : i ≠ j := fun e => hif (e ▸ hj)
          have hne₂ : i ≠ k := fun e => hif (e ▸ h)
          rw [List.idxOf_cons_ne _ hne₁,List.idxOf_cons_ne _ hne₂] at hlt
          rw [drop_tail _ h]
          exact ha k h (Nat.succ_lt_succ_iff.mp hlt)
    · right
      rw [if_neg hit]
      exact ⟨i,List.mem_cons_self ..,rfl,by simpa using hit, by simp⟩

theorem listPlan_reward (o : List (Fin n)) (h : o.Nodup ∧ ∀ i, i ∈ o)
    (t : List (Fin n) → ℝ) (x : Values n) :
    (listPlan o h t).reward (x, ()) = scan t o x := by
  rcases scan_result t x o h.1 with ⟨hr,ha⟩ | ⟨i,_,hr,hacc,ha⟩
  · rw [hr, Plan.reward]
    apply Finset.sum_eq_zero
    intro j _
    exact Set.indicator_of_notMem (fun hj => hj.2 (ha j (h.2 j))) _
  · rw [hr]
    exact (listPlan o h t).reward_of_wins (x, ()) i
      ⟨fun j hj => not_not.mpr (ha j (h.2 j) hj), hacc⟩

end FreeOrder.FullInfo
