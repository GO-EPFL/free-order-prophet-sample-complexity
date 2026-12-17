import Init

/-!
An exact integer bracket for the scalar constant. This small calculation
runs in the Lean kernel. The separate storage estimates use two explicit
Boolean hypotheses with stand-alone executable tests.
-/
namespace Cert.Scalar

def num (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => n^(k+1) + (k+1)*num n k

def den : Nat → Nat
  | 0 => 1
  | k+1 => den k*(k+1)^(k+1)

def mom (D : Nat) : Nat → Nat → Nat
  | 0, j => (D/((j+1)^(j+1)))*num (j+1) j
  | k+1, j => mom D k j - mom D k (j+1)

def part (D U V : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => V*part D U V n + U^(n+1)*mom D n 0

def U : Nat := 74544033211423
def V : Nat := 100000000000000
def N : Nat := 126

def Bracket (U V n : Nat) : Prop :=
  let D := den n
  part D U V n + 3*D*U^n < D*V^n ∧ D*V^n < part D (U+1) V n

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem checked : Bracket U V N := by
  unfold Bracket
  decide +kernel

end Cert.Scalar
