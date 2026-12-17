import FreeOrder.FullInfo.TernaryExact

/-! Many columns of an affine polynomial have a common coefficient
in every lane. A single scalar product then gives all lane products. -/
namespace FreeOrder.FullInfo.Packed
open Ternary

def uniformProduct (n x y : Nat) : Nat :=
  if bounded n 60 x && bounded n 60 y then
    if x == ones n * (x % base) then y * (x % base)
    else if y == ones n * (y % base) then x * (y % base)
    else Ternary.fast n x y
  else multiply n x y

theorem constant_lane {n i x : Nat} (hi : i < n) (h : (x == ones n * (x % base)) = true) :
    lane x i = x % base := by
  have hh := congrArg (fun t => lane t i) (beq_iff_eq.mp h)
  rw [lane_scalar,lane_ones hi,Nat.one_mul] at hh
  · exact hh
  intro j hj
  rw [lane_ones (Nat.lt_of_le_of_lt hj hi),Nat.one_mul]
  exact Nat.mod_lt _ base_pos

theorem scalar_lanes {n x y : Nat} (hx : bounded n 60 x = true) (hy : bounded n 60 y = true)
    (h : (x == ones n * (x % base)) = true) :
    y * (x % base) = multiply n x y := by
  have hl : x % base < 2^60 := by
    by_cases hn : 0 < n
    · rw [← lane_zero];exact lane_bounded hn (by decide +kernel) hx
    have he := beq_iff_eq.mp h
    rw [show n = 0 from by omega,show ones 0 = 0 by decide +kernel,Nat.zero_mul] at he
    rw [he];decide +kernel
  apply lane_complete (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left y (Nat.le_of_lt hl)) (compact_size hy))
    (product_size hy)
  intro i hi
  rw [lane_multiply hi hx hy,constant_lane hi h,lane_scalar,Nat.mul_comm]
  intro j hj
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.le_of_lt (lane_bounded (Nat.lt_of_le_of_lt hj hi) (by decide +kernel) hy)) (Nat.le_of_lt hl))
    (by decide +kernel)

theorem uniformProduct_eq : uniformProduct = multiply := by
  funext n x y
  rw [uniformProduct]
  split
  · rename_i h
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    split
    · exact scalar_lanes hx hy (by assumption)
    split
    · rw [scalar_lanes hy hx (by assumption)]
      apply lane_complete (product_size hx) (product_size hy)
      intro i hi
      rw [lane_multiply hi hx hy,lane_multiply hi hy hx,Nat.mul_comm]
    have he := congrFun (congrFun (congrFun quickProduct_eq n) x) y
    simpa only [quickProduct,hx,hy,Bool.and_self,if_true] using he
  · rfl

end FreeOrder.FullInfo.Packed
