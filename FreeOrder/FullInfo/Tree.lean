import FreeOrder.FullInfo.LeafBound
/-! A packed preorder witness for a binary subdivision. A zero bit opens a
fork. A one bit carries a 15-bit witness minus one from the previous lemma.
A proof for any two child boxes can be combined at their parent. -/
namespace FreeOrder.FullInfo.Leaf
open Cert

def run : Nat → Box → Nat → Option Nat
  | 0, _, _ => none
  | n+1, a, code =>
    if code % 2 == 1 then
      if check a ((code / 2 % 32768 + 1 : Nat) : Int)
      then some (code / 65536) else none
    else
      let c := Cert.splitAt a (axis a)
      match run n c.1 (code / 2) with
      | none => none
      | some rest => run n c.2 rest

theorem run_sound {a : Box} {n code rest : Nat}
    (h : run n a code = some rest) : firstFailure makeTable a n = none := by
  induction n generalizing a code rest with
  | zero => contradiction
  | succ n ih =>
    rw [run] at h
    split at h
    · split at h
      · rename_i hp
        exact check_leaf hp
      · contradiction
    · dsimp only at h
      split at h
      · contradiction
      · rename_i l hl
        exact both_children (ih hl) (ih h)

def cell (l r yl yh wl wh : Nat) : Box := ⟨⟨l,r⟩,⟨yl,yh⟩,⟨wl,wh⟩⟩

def Closed (a : Box) (n : Nat) : Prop := firstFailure makeTable a n = none
theorem leaf {a : Box} {n : Nat} (code : Nat) (h : run n a code = some 0) : Closed a n :=
  run_sound h

theorem merge {a : Box} {n : Nat} (h₁ : Closed (Cert.splitAt a (axis a)).1 n)
    (h₂ : Closed (Cert.splitAt a (axis a)).2 n) : Closed a (n+1) :=
  both_children h₁ h₂
end FreeOrder.FullInfo.Leaf
