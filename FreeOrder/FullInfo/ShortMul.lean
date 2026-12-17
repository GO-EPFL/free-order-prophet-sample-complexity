import FreeOrder.FullInfo.UniformProduct

/-! Only the low sixty bits of each multiplier lane are significant
for these products. Restricting each selection mask to those bits
allows multiplication by one small scalar. -/
namespace FreeOrder.FullInfo.Packed
open Ternary

def smallSelect (n x y k : Nat) := bitsAt n x k * 1152921504606846975 &&& y

theorem smallSelect_eq {n x y k : Nat} (hk : k < 60) (hy : bounded n 60 y = true) :
    smallSelect n x y k = select n x y k := by
  have hb : y < base^n :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by decide +kernel : 0 < 2^60)) (compact_size hy)
  apply lane_complete (n:=n) (x:=smallSelect n x y k) (y:=select n x y k) (Nat.lt_of_le_of_lt Nat.and_le_right hb)
    (Nat.lt_of_le_of_lt Nat.and_le_right hb)
  intro i hi
  have hk' : k < width := Nat.lt_of_lt_of_le hk (by decide +kernel)
  rw [smallSelect,lane_and,lane_scalar,lane_bitsAt hi hk',lane_select hi hk']
  · have h := bit_bound (lane x i) k
    rcases (show bit (lane x i) k = 0 ∨ bit (lane x i) k = 1 by omega) with he|he
    · rw [he,Nat.zero_mul,Nat.zero_and,Nat.zero_mul]
    rw [he,Nat.one_mul,Nat.one_mul,Nat.and_comm]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (lane_bounded hi (by decide +kernel) hy)
  · intro j hj
    rw [lane_bitsAt (Nat.lt_of_le_of_lt hj hi) hk']
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (bit_bound _ _)) (by decide +kernel)

def scan (n x y : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => scan n x y k + (smallSelect n x y k <<< k)

theorem scan_eq {n x y k : Nat} (hk : k ≤ 60) (hy : bounded n 60 y = true) :
    scan n x y k = mul n x y k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [scan,mul,smallSelect_eq hk hy,ih (by omega)]

def expanded (n x y : Nat) :=
  let m := ones n
  0 +
  ((((x >>> 0) &&& m) * 1152921504606846975 &&& y) <<< 0) +
  ((((x >>> 1) &&& m) * 1152921504606846975 &&& y) <<< 1) +
  ((((x >>> 2) &&& m) * 1152921504606846975 &&& y) <<< 2) +
  ((((x >>> 3) &&& m) * 1152921504606846975 &&& y) <<< 3) +
  ((((x >>> 4) &&& m) * 1152921504606846975 &&& y) <<< 4) +
  ((((x >>> 5) &&& m) * 1152921504606846975 &&& y) <<< 5) +
  ((((x >>> 6) &&& m) * 1152921504606846975 &&& y) <<< 6) +
  ((((x >>> 7) &&& m) * 1152921504606846975 &&& y) <<< 7) +
  ((((x >>> 8) &&& m) * 1152921504606846975 &&& y) <<< 8) +
  ((((x >>> 9) &&& m) * 1152921504606846975 &&& y) <<< 9) +
  ((((x >>> 10) &&& m) * 1152921504606846975 &&& y) <<< 10) +
  ((((x >>> 11) &&& m) * 1152921504606846975 &&& y) <<< 11) +
  ((((x >>> 12) &&& m) * 1152921504606846975 &&& y) <<< 12) +
  ((((x >>> 13) &&& m) * 1152921504606846975 &&& y) <<< 13) +
  ((((x >>> 14) &&& m) * 1152921504606846975 &&& y) <<< 14) +
  ((((x >>> 15) &&& m) * 1152921504606846975 &&& y) <<< 15) +
  ((((x >>> 16) &&& m) * 1152921504606846975 &&& y) <<< 16) +
  ((((x >>> 17) &&& m) * 1152921504606846975 &&& y) <<< 17) +
  ((((x >>> 18) &&& m) * 1152921504606846975 &&& y) <<< 18) +
  ((((x >>> 19) &&& m) * 1152921504606846975 &&& y) <<< 19) +
  ((((x >>> 20) &&& m) * 1152921504606846975 &&& y) <<< 20) +
  ((((x >>> 21) &&& m) * 1152921504606846975 &&& y) <<< 21) +
  ((((x >>> 22) &&& m) * 1152921504606846975 &&& y) <<< 22) +
  ((((x >>> 23) &&& m) * 1152921504606846975 &&& y) <<< 23) +
  ((((x >>> 24) &&& m) * 1152921504606846975 &&& y) <<< 24) +
  ((((x >>> 25) &&& m) * 1152921504606846975 &&& y) <<< 25) +
  ((((x >>> 26) &&& m) * 1152921504606846975 &&& y) <<< 26) +
  ((((x >>> 27) &&& m) * 1152921504606846975 &&& y) <<< 27) +
  ((((x >>> 28) &&& m) * 1152921504606846975 &&& y) <<< 28) +
  ((((x >>> 29) &&& m) * 1152921504606846975 &&& y) <<< 29) +
  ((((x >>> 30) &&& m) * 1152921504606846975 &&& y) <<< 30) +
  ((((x >>> 31) &&& m) * 1152921504606846975 &&& y) <<< 31) +
  ((((x >>> 32) &&& m) * 1152921504606846975 &&& y) <<< 32) +
  ((((x >>> 33) &&& m) * 1152921504606846975 &&& y) <<< 33) +
  ((((x >>> 34) &&& m) * 1152921504606846975 &&& y) <<< 34) +
  ((((x >>> 35) &&& m) * 1152921504606846975 &&& y) <<< 35) +
  ((((x >>> 36) &&& m) * 1152921504606846975 &&& y) <<< 36) +
  ((((x >>> 37) &&& m) * 1152921504606846975 &&& y) <<< 37) +
  ((((x >>> 38) &&& m) * 1152921504606846975 &&& y) <<< 38) +
  ((((x >>> 39) &&& m) * 1152921504606846975 &&& y) <<< 39) +
  ((((x >>> 40) &&& m) * 1152921504606846975 &&& y) <<< 40) +
  ((((x >>> 41) &&& m) * 1152921504606846975 &&& y) <<< 41) +
  ((((x >>> 42) &&& m) * 1152921504606846975 &&& y) <<< 42) +
  ((((x >>> 43) &&& m) * 1152921504606846975 &&& y) <<< 43) +
  ((((x >>> 44) &&& m) * 1152921504606846975 &&& y) <<< 44) +
  ((((x >>> 45) &&& m) * 1152921504606846975 &&& y) <<< 45) +
  ((((x >>> 46) &&& m) * 1152921504606846975 &&& y) <<< 46) +
  ((((x >>> 47) &&& m) * 1152921504606846975 &&& y) <<< 47) +
  ((((x >>> 48) &&& m) * 1152921504606846975 &&& y) <<< 48) +
  ((((x >>> 49) &&& m) * 1152921504606846975 &&& y) <<< 49) +
  ((((x >>> 50) &&& m) * 1152921504606846975 &&& y) <<< 50) +
  ((((x >>> 51) &&& m) * 1152921504606846975 &&& y) <<< 51) +
  ((((x >>> 52) &&& m) * 1152921504606846975 &&& y) <<< 52) +
  ((((x >>> 53) &&& m) * 1152921504606846975 &&& y) <<< 53) +
  ((((x >>> 54) &&& m) * 1152921504606846975 &&& y) <<< 54) +
  ((((x >>> 55) &&& m) * 1152921504606846975 &&& y) <<< 55) +
  ((((x >>> 56) &&& m) * 1152921504606846975 &&& y) <<< 56) +
  ((((x >>> 57) &&& m) * 1152921504606846975 &&& y) <<< 57) +
  ((((x >>> 58) &&& m) * 1152921504606846975 &&& y) <<< 58) +
  ((((x >>> 59) &&& m) * 1152921504606846975 &&& y) <<< 59)

set_option maxRecDepth 6000 in
theorem expanded_eq (n x y : Nat) : expanded n x y = scan n x y 60 := by rfl

def narrowProduct (n x y : Nat) :=
  if bounded n 60 y then expanded n x y else multiply n x y

theorem narrowProduct_eq : narrowProduct = multiply := by
  funext n x y
  rw [narrowProduct]
  split
  · rename_i hy
    rw [expanded_eq,scan_eq (Nat.le_refl _) hy];rfl
  · rfl

def mixedProduct (n x y : Nat) :=
  if n ≤ 64 || x == ones n*(x%base) || y == ones n*(y%base) then uniformProduct n x y
  else narrowProduct n x y

theorem mixedProduct_eq : mixedProduct = multiply := by
  funext n x y
  rw [mixedProduct,uniformProduct_eq,narrowProduct_eq,ite_self]

end FreeOrder.FullInfo.Packed
