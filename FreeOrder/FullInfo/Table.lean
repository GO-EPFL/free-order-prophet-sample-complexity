import FreeOrder.Certificate.SmallSearch

/-!
# The small-weight table is valid by construction

The proof reasons about the two passes of the proposed array at arbitrary
length. No reduction of the 98,304 successive updates is needed.
-/

namespace FreeOrder.FullInfo
open Cert Cert.B

namespace TableConstruction

def forwardStep (t : Table) (i : Nat) := t.push ⟨updateV (item t i).v,0⟩
def fwd (N : Nat) : Table := (List.range N).foldl forwardStep #[⟨C 1,0⟩]
def endStep (N : Nat) (t : Table) : Table :=
  let v := (item t N).v
  t.set! N ⟨v,(price N v).lo⟩
def backwardStep (N : Nat) (t : Table) (j : Nat) : Table :=
  let i := N - 1 - j
  let v := (item t i).v
  let b := updateU i v (item t (i+1)).u
  t.set! i ⟨v,b⟩
def backwards (N k : Nat) : Table :=
  (List.range k).foldl (backwardStep N) (endStep N (fwd N))

theorem make_eq : makeTable = backwards stop stop := by
  unfold makeTable
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Id.run_bind, Id.run_pure]
  have h : ([:stop] : Std.Legacy.Range).size = stop := by decide +kernel
  simp only [h, ← List.range_eq_range']
  rfl

theorem forward_step (n : Nat) : fwd (n+1) = forwardStep (fwd n) n := by
  unfold fwd
  rw [List.range_succ, List.foldl_append]
  rfl

theorem forward_size (n : Nat) : (fwd n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forward_step, forwardStep, Array.size_push, ih]

theorem forward_lt {n j : Nat} (hj : j ≤ n) :
    item (fwd (n+1)) j = item (fwd n) j := by
  rw [forward_step, forwardStep]
  simp only [item, Array.getElem?_push, forward_size, if_neg (Nat.ne_of_lt (Nat.lt_succ_iff.mpr hj))]

theorem forward_next (n : Nat) :
    (item (fwd (n+1)) (n+1)).v = updateV (item (fwd n) n).v := by
  rw [forward_step, forwardStep]
  simp only [item, Array.getElem?_push, forward_size, if_true]
  rfl

theorem forward_zero (n : Nat) : (item (fwd n) 0).v = C 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forward_lt (Nat.zero_le n), ih]

theorem forward_link {n i : Nat} (h : i < n) :
    (item (fwd n) (i+1)).v = updateV (item (fwd n) i).v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [forward_lt (Nat.le_of_lt_succ h)]
    by_cases he : i = n
    · subst i
      exact forward_next n
    · rw [forward_lt (by omega : i+1 ≤ n), ih (by omega)]

theorem updated_item (t : Table) (i j : Nat) (v : Entry) (hi : i < t.size) :
    item (t.set! i v) j = if i = j then v else item t j := by
  by_cases hij : i = j
  · subst j
    simp only [item, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_true, if_pos hi]
    rfl
  · simp only [item, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg hij]

theorem backward_step (N k : Nat) :
    backwards N (k+1) = backwardStep N (backwards N k) k := by
  unfold backwards
  rw [List.range_succ, List.foldl_append]
  rfl

theorem backward_size (N k : Nat) : (backwards N k).size = N+1 := by
  induction k with
  | zero =>
    change (endStep N (fwd N)).size = N+1
    rw [endStep, Array.size_set!, forward_size]
  | succ k ih =>
    rw [backward_step,backwardStep, Array.size_set!, ih]

theorem backward_v (N k j : Nat) :
    (item (backwards N k) j).v = (item (fwd N) j).v := by
  induction k with
  | zero =>
    change (item (endStep N (fwd N)) j).v = _
    simp only [endStep, updated_item _ _ _ _ (show N < (fwd N).size by rw [forward_size]; omega)]
    split <;> simp_all
  | succ k ih =>
    rw [backward_step]
    simp only [backwardStep, updated_item _ _ _ _
      (show N-1-k < (backwards N k).size by rw [backward_size]; omega)]
    split
    · rename_i h
      rw [h, ih]
    · exact ih

theorem backward_end {N k : Nat} (hk : k ≤ N) :
    (item (backwards N k) N).u = (price N (item (backwards N k) N).v).lo := by
  rw [backward_v]
  induction k with
  | zero =>
    change (item (endStep N (fwd N)) N).u = _
    simp only [endStep, updated_item _ _ _ _ (show N < (fwd N).size by rw [forward_size]; omega),
      if_true]
  | succ k ih =>
    rw [backward_step]
    simp only [backwardStep, updated_item _ _ _ _
      (show N-1-k < (backwards N k).size by rw [backward_size]; omega),
      if_neg (by omega : N-1-k ≠ N)]
    exact ih (by omega)

theorem backward_link {N k i : Nat} (hk : k ≤ N) (hi : N-k ≤ i) (hi' : i < N) :
    (item (backwards N k) i).u =
      updateU i (item (backwards N k) i).v (item (backwards N k) (i+1)).u := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [backward_step]
    simp only [backwardStep, updated_item _ _ _ _
      (show N-1-k < (backwards N k).size by rw [backward_size]; omega),
      if_neg (by omega : N-1-k ≠ i+1)]
    by_cases he : N-1-k = i
    · simp only [he, if_true]
    · rw [if_neg he]
      exact ih (by omega) (by omega)

theorem self_enclosed (b : B) : b.enclosed b = true := by
  simp [B.enclosed]

end TableConstruction

open TableConstruction

/-- First Boolean conjunct of the small-weight sign test, proved in the kernel. -/
theorem table_valid : Cert.tableOK Cert.makeTable = true := by
  rw [make_eq]
  simp only [tableOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨?_, by rw [backward_end (Nat.le_refl _)]; exact Int.le_refl _⟩, ?_⟩
  · rw [backward_v, forward_zero, self_enclosed]
  intro i hi
  have hU := backward_link (N:=stop) (k:=stop) (Nat.le_refl _) (by omega : stop-stop ≤ i) hi
  unfold link
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, by rw [hU]; exact Int.le_refl _⟩
  rw [backward_v, backward_v, forward_link hi, self_enclosed]

theorem small_check_reduced : Cert.accepted Cert.makeTable = true ↔
    Cert.slopesOK Cert.makeTable = true ∧ Cert.firstFailure Cert.makeTable Cert.initial 85 = none := by
  simp only [Cert.accepted, table_valid, Bool.true_and, Bool.and_eq_true,
    Option.isNone_iff_eq_none]

end FreeOrder.FullInfo
