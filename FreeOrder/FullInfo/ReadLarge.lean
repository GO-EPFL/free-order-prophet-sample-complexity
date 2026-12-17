import FreeOrder.FullInfo.LargeSegments

/-! Access a row by its two enclosing certified checkpoints. Only the
local part of the forward and backward scans is recomputed. -/

namespace FreeOrder.FullInfo.LargeSegments
set_option maxRecDepth 4000
open Cert Cert.B Cert.Large Slope Sparse

def lookup (d : Directory) (i : Nat) : Option Entry :=
  if i ≤ emax then
    let j := i / 256 * 256
    match d.find j with
    | none => none
    | some a =>
      if j = i then some a else
      match d.find (j+256) with
      | none => none
      | some b =>
        match walk (i-j) a.a a.b with
        | none => none
        | some (l,h) => go (j+256-i) i l h b
  else none

theorem lookup_sound {d : Directory} (hd : d.Valid) {i : Nat} {e : Entry}
    (h : lookup d i = some e) : i ≤ emax ∧ i = e.i ∧ Good e := by
  rw [lookup] at h
  split at h
  · rename_i hi
    refine ⟨hi,?_⟩
    dsimp only at h
    split at h
    · contradiction
    · rename_i a ha
      obtain ⟨hai,hacc,_⟩ := hd _ _ ha
      split at h
      · rename_i he
        cases h
        exact he ▸ hd _ _ ha
      · rename_i he
        split at h
        · contradiction
        · rename_i b hb
          obtain ⟨hbi,hb'⟩ := hd _ _ hb
          split at h
          · contradiction
          · rename_i l u hw
            have hl : i / 256 * 256 ≤ i := Nat.div_mul_le_self _ _
            have hr : i < i / 256 * 256 + 256 := by omega
            have hn : b.i ≤ emax := by unfold emax steps at *; omega
            rw [← hai] at hacc
            have hde : i / 256 * 256 + (i - i / 256 * 256) = i := by omega
            have hwalk := walk_sound (by omega : i / 256 * 256 + (i - i / 256 * 256) ≤ emax)
              hacc hw
            rw [hde] at hwalk
            have hand := go_sound (by omega) hn h
            exact ⟨hand.1.symm,(hand.2 hwalk).2 hb'⟩
  · contradiction

def sample (d : Directory) (i : Nat) : Option Sample :=
  match lookup d i with
  | none => none
  | some e => some (cook i (interval e.a e.b) (interval e.l e.u))

theorem sample_sound {d : Directory} (hd : d.Valid) {i : Nat} {s : Sample}
    (h : sample d i = some s) : row make i = s := by
  rw [sample] at h
  split at h
  · contradiction
  · rename_i e he
    cases h
    obtain ⟨hi,hidx,hg,_⟩ := lookup_sound hd he
    unfold Accurate at hg
    rw [← hidx] at hg
    have hu := (lookup_sound hd he).2.2.2.1
    rw [← hidx] at hu
    exact (sample_at hi).trans (by rw [hg,hu])

end FreeOrder.FullInfo.LargeSegments
