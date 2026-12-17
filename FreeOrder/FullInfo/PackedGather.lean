import FreeOrder.FullInfo.PackedShuffle
namespace FreeOrder.FullInfo.Packed

/-- Equal flags select the records that are inherited from the preceding
row. Every other row must be supplied by the certified source vector. -/
def inheritOK (n mask : Nat) : Bool := bounded n 1 mask && (mask % base == 0)

theorem same_source {n flags i : Nat} (h : inheritOK n flags = true) (hi : i < n) :
    ∃ j < n, ∀ x y, (maskSelect n flags (x <<< 128) y == x) = true → lane x i = lane y j := by
  obtain ⟨hbit,h₀⟩ := Bool.and_eq_true_iff.mp h
  have hb (t : Nat) (ht : t < n) : lane flags t = if decide (lane flags t = 1) then 1 else 0 := by
    have hh := lane_bounded ht (by decide +kernel : 1 ≤ width) hbit
    simp only [decide_eq_true_eq]
    split <;> omega
  have he (k : Nat) (hk : k < n) (x y : Nat) (hxy : (maskSelect n flags (x <<< 128) y == x) = true) :
      lane x k = if lane flags k = 1 then lane (x <<< 128) k else lane y k := by
    have hl := mask_get (f:=fun t => decide (lane flags t = 1)) hk hb (x <<< 128) y
    rw [beq_iff_eq.mp hxy] at hl
    simpa only [decide_eq_true_eq] using hl
  induction i with
  | zero =>
    refine ⟨0,hi,fun x y hxy => ?_⟩
    have hh := he _ hi x y hxy
    rw [lane_zero flags,beq_iff_eq.mp h₀] at hh
    exact hh
  | succ i ih =>
    by_cases ht : lane flags (i+1) = 1
    · obtain ⟨j,hj,hj'⟩ := ih (Nat.lt_of_succ_lt hi)
      refine ⟨j,hj,fun x y hxy => ?_⟩
      rw [he _ hi x y hxy,if_pos ht]
      exact (lane_left (x:=x) (i:=i+1) (d:=1) (by omega)).trans (hj' x y hxy)
    refine ⟨i+1,hi,fun x y hxy => ?_⟩
    rw [he _ hi x y hxy,if_neg ht]


def copy (n flags x y : Nat) : Bool := maskSelect n flags (x <<< 128) y == x

theorem copies {n mask x y a b : Nat} (h : inheritOK n mask = true)
    (ha : copy n mask a x = true) (hb : copy n mask b y = true)
    {P : Nat → Nat → Prop} (hp : ∀ i < n, P (lane x i) (lane y i)) :
    ∀ i < n, P (lane a i) (lane b i) := by
  intro i hi
  obtain ⟨j,hj,he⟩ := same_source h hi
  rw [he a x ha,he b y hb]
  exact hp j hj

def gather (n mask : Nat) (steps : List Stage) (original expanded requested : Nat) : Bool :=
  inheritOK n mask && steps.all (Stage.ok n) && copy n mask expanded original &&
    (shuffle steps expanded == requested)

theorem gather_sound {n mask x y a b x' y' : Nat} {steps : List Stage}
    (h₁ : gather n mask steps x a x' = true) (h₂ : gather n mask steps y b y' = true)
    {P : Nat → Nat → Prop} (hp : ∀ i < n, P (lane x i) (lane y i)) :
    ∀ i < n, P (lane x' i) (lane y' i) := by
  simp only [gather,Bool.and_eq_true,beq_iff_eq] at h₁ h₂
  obtain ⟨⟨⟨hm,hs⟩,ha⟩,rfl⟩ := h₁
  obtain ⟨⟨_,hb⟩,rfl⟩ := h₂
  exact transport hs P (copies hm ha hb hp)

end FreeOrder.FullInfo.Packed
