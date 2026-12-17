import FreeOrder.FullInfo.SourceRoute

/-! Sparse lookup with a nine-bit local address. Every address is
checked against the source page's certified size. -/
namespace FreeOrder.FullInfo.Packed.Source
open Cert Cert.Large
variable {f : Sample → B} {s v : Source} {n m code : Nat}

def pullWord (x : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,r => ((x >>> (128*(r % 512))) % base) + (pullWord x k (r / 512) <<< 128)

def atAddress : Nat → Nat → Nat
  | 0,r => r % 512
  | k+1,r => atAddress k (r / 512)

def addresses (n : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | k+1,r => (r % 512 < n) && addresses n k (r/512)

theorem addresses_lt {i : Nat} (h : addresses n m code = true) (hi : i < m) :
    atAddress i code < n := by
  induction m generalizing i code with
  | zero => omega
  | succ k ih =>
    rw [addresses,Bool.and_eq_true,decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => rw [atAddress]; exact ih h.2 (by omega)

theorem pull_get (x : Nat) {i : Nat} (hi : i < m) :
    lane (pullWord x m code) i = lane x (atAddress i code) := by
  induction m generalizing code i with
  | zero => omega
  | succ k ih =>
    rw [pullWord,Nat.shiftLeft_eq,Nat.mul_comm _ (2^128)]
    change lane (cons _ _) i = _
    cases i with
    | zero =>
      rw [cons_head (Nat.mod_lt _ base_pos)]
      rw [← lane_zero,lane_right, Nat.zero_add, atAddress]
    | succ i =>
      rw [cons_tail (Nat.mod_lt _ base_pos),atAddress]
      exact ih (by omega)

def pull (s : Source) (m code : Nat) : Source :=
  ⟨pullWord s.keys m code,pullWord s.lo m code,pullWord s.hi m code⟩

theorem Valid.pull (hs : s.Valid n f) (h : addresses n m code = true) :
    (s.pull m code).Valid m f := by
  constructor
  · intro i hi
    simp only [Source.pull,signed,pull_get _ hi]
    exact hs.1 _ (addresses_lt h hi)
  · intro i hi
    simp only [Source.pull,signed,pull_get _ hi]
    exact hs.2 _ (addresses_lt h hi)

theorem Valid.pullFull (hs : s.Valid 512 f) (m code : Nat) :
    (s.pull m code).Valid m f := by
  apply hs.pull
  induction m generalizing code with
  | zero => rfl
  | succ k ih =>
    rw [addresses,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨Nat.mod_lt _ (by decide),ih _⟩

theorem Valid.short (hs : s.Valid n f) (m code : Nat)
    (h : addresses n m code = true) : (s.pull m code).Valid m f :=
  hs.pull h

end FreeOrder.FullInfo.Packed.Source
