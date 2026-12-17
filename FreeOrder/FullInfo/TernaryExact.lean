import FreeOrder.FullInfo.TernaryGrid

namespace FreeOrder.FullInfo.Packed.Ternary
variable {x y n k : Nat}

theorem total_size (k : Nat) : mul n x y k ≤ (2^k-1)*y := by
  induction k with
  | zero => simp [mul]
  | succ k ih =>
    rw [mul,Nat.shiftLeft_eq,Nat.mul_comm (select _ _ _ _)]
    have hv : select n x y k ≤ y := Nat.and_le_right
    have hr := Nat.add_le_add ih (Nat.mul_le_mul_left (2^k) hv)
    rw [← Nat.add_mul,show 2^k-1+2^k = 2^(k+1)-1 by
      rw [Nat.pow_succ];have := Nat.pow_pos (n:=k) (by decide : 0 < 2);omega] at hr
    exact hr

theorem compact_size (hy : bounded n 60 y = true) :
    y * 2^60 < base^n := by
  have hh : y ≤ ones n * (2^60-1) := by
    rw [← beq_iff_eq.mp hy]
    exact Nat.and_le_right
  have hs : ones n * (base-1) < base^n := by
    have h := (geometric base_gt n).1
    rw [Nat.mul_comm]
    unfold ones
    omega
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hh) (Nat.lt_of_le_of_lt ?_ hs)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by decide +kernel)

theorem product_size (hy : bounded n 60 y = true) : multiply n x y < base^n := by
  have hz := compact_size hy
  refine Nat.lt_of_le_of_lt (total_size 60) (Nat.lt_of_le_of_lt ?_ hz)
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

def quickProduct (n x y : Nat) :=
  if bounded n 60 x && bounded n 60 y then fast n x y else multiply n x y

theorem quickProduct_eq : quickProduct = multiply := by
  funext n x y
  rw [quickProduct]
  split
  · rename_i h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    apply lane_complete _ (product_size hb)
    · intro i hi;rw [fast_correct hi ha hb,lane_multiply hi ha hb]
    · rw [fast]
      split <;> first | exact Nat.mod_lt _ (Nat.pow_pos base_pos) | skip
      split <;> first | exact Nat.mod_lt _ (Nat.pow_pos base_pos) | skip
      split <;> first | exact Nat.mod_lt _ (Nat.pow_pos base_pos) | skip
      split <;> first | exact Nat.mod_lt _ (Nat.pow_pos base_pos) | skip
      split
      · exact Nat.mod_lt _ (Nat.pow_pos base_pos)
      · exact product_size hb
  · rfl

end FreeOrder.FullInfo.Packed.Ternary
