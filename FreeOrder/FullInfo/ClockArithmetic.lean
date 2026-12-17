import Init.Data.Rat.Basic

/-!
The finite rational comparisons for the order correction (Section 5)
and the full-information price range (Appendix A). All comparisons are
reduced in Lean's kernel. In particular, this file does not depend on
a call to a compiled evaluator.
-/

namespace FreeOrder.FullInfo

def initialSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => initialSum f n + f n

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def binomial (n k : Nat) : Nat :=
  factorial n / (factorial k * factorial (n - k))

/-- Exact binomial expansion of the moment in Section 5. -/
def moment (m : Nat) : Rat :=
  initialSum (fun h =>
    (-1 : Rat) ^ h * (binomial m h : Rat) *
      initialSum (fun j =>
        ((binomial h j * factorial j : Nat) : Rat) /
        (((h + 1) ^ (j + 1) : Nat) : Rat)) (h + 1)) (m + 1)

def harmonic (m : Nat) : Rat :=
  initialSum (fun j => 1 / ((j + 1 : Nat) : Rat)) m

/-- Truncation through index m, starting at the first positive index. -/
def gainSum (l β : Rat) (m : Nat) : Rat :=
  initialSum (fun j =>
    l ^ (j + 2) * moment (j + 1) *
      ((1 + β * l) * harmonic (j + 1) - (1 + β) / ((j + 1 : Nat) : Rat))) m

def lossBound (h : Rat) (m : Nat) : Rat :=
  (initialSum (fun j => h ^ (j + 1) / ((j + 1 : Nat) : Rat)) m +
    h ^ (m + 1) / (((m + 1 : Nat) : Rat) * (1 - h)) - 1) / 2

def priceSum (c : Rat) (m : Nat) : Rat :=
  initialSum (fun j => c ^ (j + 1) * moment j) (m + 1)

def priceBound (c : Rat) (m : Nat) : Rat :=
  priceSum c m + c ^ (m + 2) / (1 - c)

set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem moment_one : moment 1 = 1 / 4 := by decide +kernel

theorem loss_bound : lossBound (3/4) 60 < 1932/10000 := by decide +kernel

theorem gain_bound : 1939/10000 < gainSum (37/50) (2/5) 20 := by decide +kernel

theorem price_bound_low : priceBound (37/50) 30 < 1 := by decide +kernel

theorem price_bound_high : 1 < priceSum (3/4) 7 := by decide +kernel

theorem price_bound_low_tight : priceBound (744/1000) 30 < 1 := by decide +kernel

theorem price_bound_high_tight : 1 < priceSum (746/1000) 12 := by decide +kernel

end FreeOrder.FullInfo
