import FreeOrder.FullInfo.PackedAssemble

/-! Transport a batch proof to an arbitrary sequence of requested lanes.
The stage is allowed to copy or drop records. Each local address is
checked, so the output need not itself be a permutation. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.Large

namespace Routing
def address : Nat → Nat → Nat
  | 0,code => code % 65536
  | k+1,code => address k (code >>> 16)

def fit (n : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | k+1,code => (code % 65536 < n) && fit n k (code >>> 16)

def read (x : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,code => ((x >>> (128*(code % 65536))) % base) + (read x k (code >>> 16) <<< 128)

variable {n m i code : Nat}
theorem address_lt (h : fit n m code = true) (hi : i < m) : address i code < n := by
  induction m generalizing i code with
  | zero => omega
  | succ k ih =>
    rw [fit,Bool.and_eq_true,decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => rw [address];exact ih h.2 (by omega)

theorem read_get (hi : i < m) (code x : Nat) :
    lane (read x m code) i = lane x (address i code) := by
  induction m generalizing i code with
  | zero => omega
  | succ k ih =>
    rw [read,Nat.shiftLeft_eq,Nat.mul_comm _ (2^128)]
    change lane (cons _ _) i = _
    cases i with
    | zero =>
      rw [cons_head (Nat.mod_lt _ base_pos)]
      rw [← lane_zero,lane_right,Nat.zero_add,address]
    | succ i =>
      rw [cons_tail (Nat.mod_lt _ base_pos),address]
      exact ih (by omega) _

end Routing

def Cubes.route (u : Cubes) (m code : Nat) :=
  u.mapWords (fun x => Routing.read x m code)

theorem Solved.route {p : Panel} {j : Kind} {d n m code : Nat} {u : Cubes}
    (h : Solved p j d n u) (hc : Routing.fit n m code = true) :
    Solved p j d m (u.route m code) := by
  intro i hi
  rw [Cubes.route,Cubes.mapWords_get (Routing.read_get hi code)]
  exact h _ (Routing.address_lt hc hi)

theorem Solved.routeTo {p : Panel} {j : Kind} {d n m code : Nat} {u v : Cubes}
    (h : Solved p j d n u) (hc : Routing.fit n m code = true)
    (he : (u.route m code).equal m v = true) : Solved p j d m v :=
  (h.route hc).replace he

end FreeOrder.FullInfo.Packed
