import FreeOrder.Certificate.ScalarI

/-!
# The large-weight cache satisfies its consistency predicate

The proof never evaluates the 128-term logarithmic series at the grid
points. Each cached row is definitionally a cook of its exponential,
apart from its subsequently overwritten U field. The proof also
checks the two strictly positive denominators required by the validator.
-/

namespace FreeOrder.FullInfo
namespace CacheConstruction
open Cert Cert.B Cert.Large

def forwardStep (t : Cache) (i : Nat) :=
  t.push (cook (i+1) ((row t i).exp*pulse.flip) (C 0))
def fwd (N : Nat) : Cache := (List.range N).foldl forwardStep #[cook 0 (C 1) (C 0)]
def endStep (N : Nat) (t : Cache) : Cache :=
  let a := row t N
  t.set! N {a with U := lastU a}
def backwardStep (N : Nat) (t : Cache) (j : Nat) : Cache :=
  let i := N-1-j
  let a := row t i
  t.set! i {a with U := neighbor a (row t (i+1)) i}
def backwards (N k : Nat) : Cache :=
  (List.range k).foldl (backwardStep N) (endStep N (fwd N))

theorem make_eq : make = backwards emax emax := by
  unfold make
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Id.run_bind, Id.run_pure]
  have h : ([:emax] : Std.Legacy.Range).size = emax := by decide +kernel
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

theorem forward_lt {n j : Nat} (hj : j ≤ n) : row (fwd (n+1)) j = row (fwd n) j := by
  rw [forward_step, forwardStep]
  simp only [row, Array.getElem?_push, forward_size, if_neg (Nat.ne_of_lt (Nat.lt_succ_iff.mpr hj))]

theorem forward_next (n : Nat) :
    row (fwd (n+1)) (n+1) = cook (n+1) ((row (fwd n) n).exp*pulse.flip) (C 0) := by
  rw [forward_step, forwardStep]
  simp only [row, Array.getElem?_push, forward_size, if_true]
  rfl

theorem forward_zero (n : Nat) : row (fwd n) 0 = cook 0 (C 1) (C 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forward_lt (Nat.zero_le n), ih]

theorem forward_link {n i : Nat} (h : i < n) :
    row (fwd n) (i+1) = cook (i+1) ((row (fwd n) i).exp*pulse.flip) (C 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [forward_lt (Nat.le_of_lt_succ h)]
    by_cases he : i = n
    · subst i
      exact forward_next n
    · rw [forward_lt (by omega : i+1 ≤ n), ih (by omega)]

theorem updated_row (t : Cache) (i j : Nat) (v : Sample) (hi : i < t.size) :
    row (t.set! i v) j = if i = j then v else row t j := by
  by_cases hij : i = j
  · subst j
    simp only [row, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_true, if_pos hi]
    rfl
  · simp only [row, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg hij]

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

theorem backward_row (N k j : Nat) :
    row (backwards N k) j = {(row (fwd N) j) with U := (row (backwards N k) j).U} := by
  induction k with
  | zero =>
    change row (endStep N (fwd N)) j = {(row (fwd N) j) with U := (row (endStep N (fwd N)) j).U}
    simp only [endStep, updated_row _ _ _ _ (show N < (fwd N).size by rw [forward_size]; omega)]
    split <;> first | rfl | subst j; rfl
  | succ k ih =>
    rw [backward_step]
    simp only [backwardStep, updated_row _ _ _ _
      (show N-1-k < (backwards N k).size by rw [backward_size]; omega)]
    split
    · rename_i he
      subst j
      rw [ih]
    · exact ih

theorem backward_end {N k : Nat} (hk : k ≤ N) :
    (row (backwards N k) N).U = lastU (row (backwards N k) N) := by
  induction k with
  | zero =>
    change (row (endStep N (fwd N)) N).U = lastU (row (endStep N (fwd N)) N)
    simp only [endStep, updated_row _ _ _ _ (show N < (fwd N).size by rw [forward_size]; omega),
      if_true]
    rfl
  | succ k ih =>
    rw [backward_step]
    simp only [backwardStep, updated_row _ _ _ _
      (show N-1-k < (backwards N k).size by rw [backward_size]; omega),
      if_neg (by omega : N-1-k ≠ N)]
    exact ih (by omega)

theorem backward_link {N k i : Nat} (hk : k ≤ N) (hi : N-k ≤ i) (hi' : i < N) :
    (row (backwards N k) i).U =
      neighbor (row (backwards N k) i) (row (backwards N k) (i+1)) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [backward_step]
    simp only [backwardStep, updated_row _ _ _ _
      (show N-1-k < (backwards N k).size by rw [backward_size]; omega),
      if_neg (by omega : N-1-k ≠ i+1)]
    by_cases he : N-1-k = i
    · simp only [he, if_true]
      rfl
    · rw [if_neg he]
      exact ih (by omega) (by omega)


theorem exp_start (N : Nat) : (row (fwd N) 0).exp = C 1 := by
  rw [forward_zero]
  rfl

theorem exp_link {n i : Nat} (hi : i < n) :
    (row (fwd n) (i+1)).exp = (row (fwd n) i).exp*pulse.flip := by
  rw [forward_link hi]
  simp only [cook, Nat.succ_ne_zero, if_false]

theorem vexp_lo {x y : B} {z : Int} (hx : z ≤ x.lo) (hx' : z ≤ x.hi)
    (hy : unit ≤ y.lo) (hy' : unit ≤ y.hi) (hz : 0 ≤ z) :
    z ≤ (x*y).lo ∧ z ≤ (x*y).hi := by
  have hu : 0 < unit := by decide +kernel
  have h0 : z*unit ≤ min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi)) :=
    Int.le_min.mpr ⟨Int.le_min.mpr ⟨Int.mul_le_mul hx hy (by omega) (by omega),
      Int.mul_le_mul hx hy' (by omega) (by omega)⟩, Int.le_min.mpr
      ⟨Int.mul_le_mul hx' hy (by omega) (by omega),
      Int.mul_le_mul hx' hy' (by omega) (by omega)⟩⟩
  have h1 := (Int.le_ediv_iff_mul_le hu).mpr h0
  have h2 : z*unit ≤ max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi)) :=
    Int.le_trans h0 (Int.le_trans (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
      (Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _)))
  refine ⟨h1,?_⟩
  change z ≤ -(- (max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))) / unit)
  unfold unit at *
  omega

theorem exp_positive {N i : Nat} (hi : i < N) :
    unit+268435456 ≤ (row (fwd N) (i+1)).exp.lo ∧
      unit+268435456 ≤ (row (fwd N) (i+1)).exp.hi := by
  induction i with
  | zero =>
    rw [exp_link hi, exp_start]
    decide +kernel
  | succ i ih =>
    rw [exp_link hi]
    obtain ⟨hl,hu⟩ := ih (by omega)
    exact vexp_lo hl hu (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem field_bounds {v : B} (hl : unit+268435456 ≤ v.lo)
    (hu : unit+268435456 ≤ v.hi) :
    v.flip.pct.lo ≤ unit-64 ∧ v.flip.pct.hi ≤ unit-64 := by
  have un : 0 < unit := by decide +kernel
  have up : 64 < unit := by decide +kernel
  have lv : 0 < v.lo := by omega
  have hv : 0 < v.hi := by omega
  have upper_lo : unit*unit / v.hi ≤ unit-64 := by
    apply (Int.ediv_le_iff_le_mul hv).mpr
    unfold unit at *
    omega
  have upper_hi : -( -(unit*unit) / v.lo) ≤ unit-64 := by
    have hr : -(unit-64) ≤ -(unit*unit)/v.lo := by
      apply (Int.le_ediv_iff_mul_le lv).mpr
      unfold unit at *
      omega
    omega
  simp only [B.flip, B.pct, B.meet]
  omega

theorem sinc_positive {v : B} {i : Nat} (hi : i < emax) (hl : unit+268435456 ≤ v.lo)
    (hu : unit+268435456 ≤ v.hi) :
    0 < (cook (i+1) v (C 0)).sinc.lo := by
  obtain ⟨hlo,hhi⟩ := field_bounds hl hu
  have hmul : (0:Int) < knot (i+1) ∧ knot (i+1) ≤ 32*unit := by
    unfold knot emax steps unit at *
    omega
  have h1 : unit / 32 ≤ (pt (knot (i+1))).flip.lo := by
    apply (Int.le_ediv_iff_mul_le hmul.1).mpr
    unfold unit at *
    omega
  have h2 : unit / 32 ≤ (pt (knot (i+1))).flip.hi := by
    have he : -(unit*unit)/knot (i+1) ≤ -(unit / 32) := by
      apply (Int.ediv_le_iff_le_mul hmul.1).mpr
      have hk := Int.mul_le_mul_of_nonpos_left (by decide +kernel : -(unit/32) ≤ 0) hmul.2
      have hk' : -(unit * unit) ≤ -(unit/32) * (32*unit) := by decide +kernel
      exact Int.lt_of_le_of_lt (Int.le_trans hk' hk) (Int.lt_add_of_pos_right _ hmul.1)
    have h := Int.neg_le_neg he
    rw [Int.neg_neg] at h
    exact h
  let a := C 1-v.flip.pct
  let b := (pt (knot (i+1))).flip
  have ha : 64 ≤ a.lo := by change 64 ≤ 1*unit-v.flip.pct.hi; omega
  have ha' : 64 ≤ a.hi := by change 64 ≤ 1*unit-v.flip.pct.lo; omega
  have b0 : 0 ≤ unit / 32 := by decide +kernel
  have hh : 64*(unit / 32) ≤ min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)) :=
    Int.le_min.mpr ⟨Int.le_min.mpr ⟨Int.mul_le_mul ha h1 b0 (by omega),
      Int.mul_le_mul ha h2 b0 (by omega)⟩, Int.le_min.mpr
      ⟨Int.mul_le_mul ha' h1 b0 (by omega),Int.mul_le_mul ha' h2 b0 (by omega)⟩⟩
  have hp : (0:Int) < (a*b).lo := by
    have h := Int.ediv_le_ediv (by decide +kernel : 0 < unit) hh
    exact Int.lt_of_lt_of_le (by decide +kernel) h
  change (0:Int) < max 0 (a*b).lo
  exact Int.lt_of_lt_of_le hp (Int.le_max_right _ _)


theorem cook_relabel (i : Nat) (e a b : B) :
    { (cook i e a) with U := b } = cook i e b := by
  by_cases hi : i = 0 <;> simp only [cook, hi, if_false, if_true]

theorem cook_exp (i : Nat) (e u : B) : (cook i e u).exp = e := by
  by_cases hi : i = 0 <;> simp only [cook, hi, if_false, if_true]

theorem cook_U (i : Nat) (e u : B) : (cook i e u).U = u := by
  by_cases hi : i = 0 <;> simp only [cook, hi, if_false, if_true]

theorem self_enclosed (b : B) : b.enclosed b = true := by
  simp [B.enclosed]

theorem cooked_ok {c : Cache} {i : Nat} {e u : B} (hr : row c i = cook i e u)
    (he : 0 < e.lo) (hs : 0 < (cook i e (C 0)).sinc.lo) : cellOK c i = true := by
  have hS : (cook i e u).sinc = (cook i e (C 0)).sinc := by
    by_cases hi : i = 0 <;> simp only [cook, hi, if_false, if_true]
  simp only [cellOK, hr, cook_exp, cook_U, self_enclosed, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨he,trivial⟩,trivial⟩,trivial⟩,trivial⟩,trivial⟩,trivial⟩,by rw [hS]; exact hs⟩

theorem backward_exp (N k i : Nat) :
    (row (backwards N k) i).exp = (row (fwd N) i).exp := by
  have h := congrArg Sample.exp (backward_row N k i)
  exact h

theorem cooked_back {N k i : Nat} (hi : i ≤ N) (hN : N ≤ emax) :
    cellOK (backwards N k) i = true := by
  have hb := backward_row N k i
  cases i with
  | zero =>
    rw [forward_zero, cook_relabel] at hb
    exact cooked_ok hb (by decide +kernel) (by decide +kernel)
  | succ i =>
    have he := exp_positive hi
    rw [exp_link hi] at he
    rw [forward_link hi, cook_relabel] at hb
    apply cooked_ok hb
    · exact Int.lt_of_lt_of_le (by decide +kernel) he.1
    · exact sinc_positive (Nat.lt_of_lt_of_le hi hN) he.1 he.2

end CacheConstruction

open CacheConstruction Cert Cert.Large

/-- The cache of the large-weight search satisfies all consistency and
    positivity conditions, for all 131,073 grid points. -/
theorem large_cache_valid : Cert.Large.valid Cert.Large.make = true := by
  rw [make_eq]
  simp only [Cert.Large.valid, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [backward_exp, exp_start, self_enclosed]
  · rw [backward_end (Nat.le_refl _), self_enclosed]
  · intro i hi
    have hu := backward_link (N:=emax) (k:=emax) (Nat.le_refl _) (by omega : emax-emax ≤ i) hi
    simp only [Cert.Large.link, Bool.and_eq_true]
    refine ⟨?_,by rw [hu, self_enclosed]⟩
    rw [backward_exp, backward_exp, exp_link hi, self_enclosed]
  · intro i hi
    exact cooked_back (Nat.le_of_lt_succ hi) (Nat.le_refl _)

end FreeOrder.FullInfo
