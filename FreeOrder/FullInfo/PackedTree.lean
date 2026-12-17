import FreeOrder.FullInfo.PackedSplit

/-! Batch induction for the subdivision tree. The children of a node
need not be in adjacent lanes. A proof of both child batches gives a
proof for the parent batch, using the checked width comparisons. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

def Solved (p : Panel) (j : Kind) (depth n : Nat) (u : Cubes) :=
  ∀ i < n, Done p j (u.get i) depth

variable {n depth : Nat} {u : Cubes} {p : Panel} {j : Kind}

theorem Solved.of_pass (h : ∀ i < n, evalpass table p j (evalregion table j (u.get i)) = true) :
    Solved p j (depth+1) n u := by
  intro i hi
  apply discharge
  rw [evalsearch,if_pos (Bool.or_eq_true_iff.mpr (.inr (h i hi)))]

def inverted (n : Nat) (b : Interval) :=
  Number.test n (Number.add n b.u (Number.lit n 1)) b.l

theorem inverted_sound {b : Interval} {f : Nat → B} (h : Interval.Represents n b f)
    (hv : inverted n b = true) : ∀ i < n, (f i).empty = true :=
  fun i hi => decide_eq_true ((h.2.add (Number.literal n 1)).test h.1 hv i hi)

def Region.empty (n : Nat) (q : Region) :=
  inverted n q.box.k || inverted n q.h || inverted n q.box.b || inverted n q.more.W ||
    inverted n q.e || inverted n q.more.d

theorem Region.Valid.rejected {q : Region} {s : Nat → Local} (h : q.Valid n s)
    (he : q.empty n = true) : ∀ i < n, Cert.Large.rejected (s i) = true := by
  intro i hi
  simp only [empty,Bool.or_eq_true] at he
  simp only [Cert.Large.rejected,Bool.or_eq_true]
  rcases he with ((((he|he)|he)|he)|he)|he
  · exact .inl (.inl (.inl (.inl (.inl (inverted_sound h.box.k he i hi)))))
  · exact .inl (.inl (.inl (.inl (.inr (inverted_sound h.h he i hi)))))
  · exact .inl (.inl (.inl (.inr (inverted_sound h.box.b he i hi))))
  · exact .inl (.inl (.inr (inverted_sound h.more.W he i hi)))
  · exact .inl (.inr (inverted_sound h.e he i hi))
  · exact .inr (inverted_sound h.more.d he i hi)

theorem Solved.of_empty {q : Region}
    (h : q.Valid n (fun i => evalregion table j (u.get i))) (he : q.empty n = true) :
    Solved p j (depth+1) n u := by
  intro i hi
  apply discharge
  rw [evalsearch,if_pos (Bool.or_eq_true_iff.mpr (.inl (h.rejected he i hi)))]

def compareWidths (n : Nat) (w : Widths) : Coord → Bool
  | .r => Number.test n w.da w.dr && Number.test n w.dh w.dr && Number.test n w.dw w.dr
  | .a => Number.test n (Number.add n w.dr (Number.lit n 1)) w.da &&
    Number.test n w.dh w.da && Number.test n w.dw w.da
  | .k => Number.test n (Number.add n w.dr (Number.lit n 1)) w.dh &&
    Number.test n (Number.add n w.da (Number.lit n 1)) w.dh && Number.test n w.dw w.dh
  | .b => Number.test n (Number.add n w.dr (Number.lit n 1)) w.dw &&
    Number.test n (Number.add n w.da (Number.lit n 1)) w.dw &&
    Number.test n (Number.add n w.dh (Number.lit n 1)) w.dw

theorem compareWidths_correct {w : Widths} {d : Coord} (h : compareWidths n w d = true) :
    ∀ i < n, w.idx i = d := by
  intro i hi
  have hr := Number.self n w.dr
  have ha := Number.self n w.da
  have hk := Number.self n w.dh
  have hb := Number.self n w.dw
  have one := Number.literal n 1
  simp only [Widths.idx,Bool.and_eq_true,decide_eq_true_eq]
  cases d with
  | r =>
    simp only [compareWidths,Bool.and_eq_true] at h
    rw [if_pos ⟨⟨ha.test hr h.1.1 i hi,hk.test hr h.1.2 i hi⟩,hb.test hr h.2 i hi⟩]
  | a =>
    simp only [compareWidths,Bool.and_eq_true] at h
    have h1 : w.dr.get i < w.da.get i := (hr.add one).test ha h.1.1 i hi
    rw [if_neg (by omega),if_pos ⟨hk.test ha h.1.2 i hi,hb.test ha h.2 i hi⟩]
  | k =>
    simp only [compareWidths,Bool.and_eq_true] at h
    have h1 : w.dr.get i < w.dh.get i := (hr.add one).test hk h.1.1 i hi
    have h2 : w.da.get i < w.dh.get i := (ha.add one).test hk h.1.2 i hi
    rw [if_neg (by omega),if_neg (by omega),if_pos (hb.test hk h.2 i hi)]
  | b =>
    simp only [compareWidths,Bool.and_eq_true] at h
    have h1 : w.dr.get i < w.dw.get i := (hr.add one).test hb h.1.1 i hi
    have h2 : w.da.get i < w.dw.get i := (ha.add one).test hb h.1.2 i hi
    have h3 : w.dh.get i < w.dw.get i := (hk.add one).test hb h.2 i hi
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

def branchesOK (n : Nat) (u : Cubes) (j : Kind) (d : Coord) (x y : Number) :=
  let w := widths n j u x y
  w.ok && compareWidths n w d && (halves n u d).1.ok && (halves n u d).2.ok

theorem Solved.pair {b : Cubes} {d : Coord} {x y : Number}
    (h : b.Valid n (fun i => (evalregion table j (u.get i)).box))
    (hw : branchesOK n b j d x y = true)
    (hl : Solved p j depth n (halves n b d).1)
    (hr : Solved p j depth n (halves n b d).2) :
    Solved p j (depth+1) n u := by
  simp only [branchesOK,Bool.and_eq_true] at hw
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hw
  intro i hi
  have idx := (widths_correct h h1 i hi).symm.trans (compareWidths_correct h2 i hi)
  have hL := hl i hi
  have hR := hr i hi
  rw [(halves_correct h d).1.get h3 i hi] at hL
  rw [(halves_correct h d).2.get h4 i hi] at hR
  apply Oracle.pair rfl <;> rw [idx]
  · exact hL
  · exact hR

theorem Solved.root {depth : Nat} (h : Solved p j depth n u) {i : Nat} (hi : i < n)
    (he : EqualBox (u.get i) (start p j) = true) :
    search make p j (start p j) depth = none := by
  rw [← equalBox_sound he]
  exact h i hi

end FreeOrder.FullInfo.Packed
