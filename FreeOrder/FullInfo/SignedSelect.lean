import FreeOrder.FullInfo.ExactAffine
/-! Lane-wise comparisons and selection, including sign changes and the
magnitude function in the affine multiplication error. -/
namespace FreeOrder.FullInfo.Packed
open Cert

def choose (n x y : Nat) := select n x y 127
def flag (n x y : Nat) := limit n+y-x
def cmpOK (n x y : Nat) : Bool :=
  bounded n 60 x && bounded n 60 y && decide (x ≤ limit n+y)

theorem flag_lane {n x y i : Nat} (hi : i < n) (h : cmpOK n x y = true) :
    lane (flag n x y) i = largeBit + lane y i - lane x i := by
  simp only [cmpOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hx,hy⟩,hxy⟩ := h
  have hbase : 2^60 < largeBit := by decide +kernel
  have hadd {j : Nat} (hj : j < n) : lane (limit n + y) j = largeBit + lane y j := by
    rw [lane_add,lane_limit hj]
    intro k hk
    have hk' := Nat.lt_of_le_of_lt hk hj
    rw [lane_limit hk',← bit_limit]
    exact Nat.add_lt_add_left (Nat.lt_trans (lane_bounded hk' (by decide +kernel) hy) hbase) _
  rw [flag,lane_sub _ hxy,hadd hi]
  intro j hj
  have hj' := Nat.lt_of_le_of_lt hj hi
  rw [hadd hj']
  exact Nat.le_trans (Nat.le_trans (Nat.le_of_lt (lane_bounded hj' (by decide +kernel) hx))
    (Nat.le_of_lt hbase)) (Nat.le_add_right _ _)

theorem flag_bit {n x y i : Nat} (hi : i < n) (h : cmpOK n x y = true) :
    bit (lane (flag n x y) i) 127 = if lane x i ≤ lane y i then 1 else 0 := by
  have hu := lane_lt (flag n x y) i
  rw [flag_lane hi h,← bit_limit] at hu
  rw [bit,flag_lane hi h]
  have hx : lane x i < largeBit := Nat.lt_trans
    (lane_bounded hi (by decide +kernel : 60 ≤ width)
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1) (by decide +kernel)
  change (largeBit + lane y i - lane x i) / largeBit % 2 = _
  split
  · rw [show (largeBit+lane y i-lane x i)/largeBit = 1 by
          apply Nat.div_eq_of_lt_le <;> omega]
  · rw [Nat.div_eq_of_lt (by omega : largeBit+lane y i-lane x i < largeBit)]

def masked (n x y t : Nat) := choose n (flag n x y) t

theorem masked_lane {n x y t i : Nat} (hi : i < n) (h : cmpOK n x y = true) :
    lane (masked n x y t) i = if lane x i ≤ lane y i then lane t i else 0 := by
  rw [masked,choose,lane_select hi (by decide +kernel),flag_bit hi h]
  split <;> simp

def pick (n x y a b : Nat) := masked n x y a + (b - masked n x y b)
def pickOK (n x y b : Nat) : Bool := cmpOK n x y && decide (masked n x y b ≤ b)

theorem pick_lane {n x y a b i : Nat} (hi : i < n) (h : pickOK n x y b = true) :
    lane (pick n x y a b) i = if lane x i ≤ lane y i then lane a i else lane b i := by
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp h
  have hs {j : Nat} (hj : j < n) :
      lane (b - masked n x y b) j = if lane x j ≤ lane y j then 0 else lane b j := by
    rw [lane_sub _ (of_decide_eq_true hh),masked_lane hj hc]
    · split <;> simp
    intro k hk
    rw [masked_lane (Nat.lt_of_le_of_lt hk hj) hc]
    split <;> omega
  rw [pick,lane_add,masked_lane hi hc,hs hi]
  · split <;> simp
  intro j hj
  have hj' := Nat.lt_of_le_of_lt hj hi
  rw [masked_lane hj' hc,hs hj']
  split <;> simp [lane_lt]

def zeroVec (n : Nat) := shift n offset
def flip (n x : Nat) := shift n (offset+offset) - x
def flipOK (n x : Nat) : Bool := compact n x && decide (x ≤ shift n (offset+offset))

theorem signed_flip {n x i : Nat} (hi : i < n) (h : flipOK n x = true) :
    signed (flip n x) i = -signed x i := by
  obtain ⟨hx,hs⟩ := Bool.and_eq_true_iff.mp h
  have ht {j : Nat} (hj : j < n) : lane x j ≤ lane (shift n (offset+offset)) j := by
    rw [lane_shift hj (by decide +kernel)]
    exact Nat.le_of_lt (lane_bounded hj (by decide +kernel : 59 ≤ width) hx)
  rw [signed,flip,lane_sub (fun _ hj => ht (Nat.lt_of_le_of_lt hj hi)) (of_decide_eq_true hs),
    Int.natCast_sub (ht hi),lane_shift hi (by decide +kernel),signed]
  omega

def absolute (n x : Nat) := pick n (zeroVec n) x x (flip n x)
def absoluteOK (n x : Nat) : Bool := flipOK n x && pickOK n (zeroVec n) x (flip n x)

theorem signed_absolute {n x i : Nat} (hi : i < n) (h : absoluteOK n x = true) :
    signed (absolute n x) i = mag (signed x i) := by
  obtain ⟨hx,hp⟩ := Bool.and_eq_true_iff.mp h
  have he := signed_flip hi hx
  unfold signed at he
  rw [signed,absolute,pick_lane hi hp,zeroVec,lane_shift hi (by decide +kernel),mag,signed]
  split <;> split <;> omega

end FreeOrder.FullInfo.Packed
