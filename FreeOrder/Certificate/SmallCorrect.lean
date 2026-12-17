import FreeOrder.Certificate.ResidualSound

namespace Cert

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {s : Point K} {a : Box} {t : Table}

omit [IsStrictOrderedRing K] in
theorem divide (ha : a.Holds s) (k : Axis) :
    (splitAt a k).1.Holds s ∨ (splitAt a k).2.Holds s := by
  cases k with
  | rank =>
    have hn := ha.r.ordered
    rcases ha.r.cut (m:=(a.b.first+a.b.last)/2) (by omega) (by omega) with h|h
    · exact Or.inl ⟨h,ha.y,ha.w⟩
    · exact Or.inr ⟨h,ha.y,ha.w⟩
  | y =>
    rcases ha.y.split with h|h
    · exact Or.inl ⟨ha.r,h,ha.w⟩
    · exact Or.inr ⟨ha.r,h,ha.w⟩
  | w =>
    rcases ha.w.split with h|h
    · exact Or.inl ⟨ha.r,ha.y,h⟩
    · exact Or.inr ⟨ha.r,ha.y,h⟩

theorem exhaustive (hp : Regular p) (ht : tableOK t = true) (hs : Valid p s)
    (n : Nat) (ha : a.Holds s) (ok : firstFailure t a n = none) : signs p s := by
  induction n generalizing a with
  | zero => simp [firstFailure] at ok
  | succ n ih =>
    rw [firstFailure] at ok
    by_cases h : passed t a = true
    · exact passSound hp ht hs ha h
    rw [if_neg h] at ok
    dsimp only at ok
    cases e : firstFailure t (splitAt a (axis a)).1 n with
    | some z => simp only [e] at ok; contradiction
    | none =>
      simp only [e] at ok
      rcases divide ha (axis a) with hl|hu
      · exact ih hl e
      · exact ih hu ok

/-- Kernel-checked implication. Evaluating the antecedent is a separate step. -/
theorem smallCorrect (ok : accepted t = true) (hp : Regular p) :
    (∀ r, 0 ≤ r →
      let H := 1/(p.a+(1+r)*p.v r)
      p.v r*(H^2-3/8)+2*(r*p.v r)^2*H^3 ≤ 64/100) ∧
    (∀ s, Valid p s → signs p s) := by
  simp only [accepted,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  exact ⟨fun _ hr => slopesSound hp ok.1.1 ok.1.2 hr, fun _ hs =>
    exhaustive hp ok.1.1 hs 85 hs.begin ok.2⟩

/-- The finite program may propose *any* table. -/
theorem proposedSmall (ok : accepted makeTable = true) (hp : Regular p) :
    ∀ s, Valid p s → signs p s :=
  (smallCorrect ok hp).2

theorem net : (1:K)/1000 < (1570/1000)/4-(825+545+2+447+177+323+350)/(1000*7) :=
  by norm_num
end Cert
