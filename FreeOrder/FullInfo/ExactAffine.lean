import FreeOrder.FullInfo.Packed
import FreeOrder.Certificate.AffineI

/-! Signed affine products in packed 128-bit lanes. The offsets are
multiples of the unit, so rounding is performed only after all terms
in a derivative have been added. -/
namespace FreeOrder.FullInfo.Packed
open Cert

def offset : Nat := 2^58
def scale : Nat := 2^40
def shift (n b : Nat) := ones n * b

theorem lane_shift {n i b : Nat} (hi : i < n) (hb : b < base) :
    lane (shift n b) i = b := by
  rw [shift,lane_scalar,lane_ones hi,Nat.one_mul]
  intro j hj
  rw [lane_ones (Nat.lt_of_le_of_lt hj hi),Nat.one_mul]
  exact hb

def signed (x i : Nat) : Int := (lane x i : Int) - (offset : Int)
def raw (x i : Nat) : Int := (lane x i : Int) - ((2*offset^2 : Nat) : Int)

def rawMul (n x y : Nat) :=
  multiply n x y + shift n (3*offset^2) - (x+y)*offset

def compact (n x : Nat) : Bool := bounded n 59 x

theorem mul_signed {n x y i : Nat} (hi : i < n)
    (hx : compact n x = true) (hy : compact n y = true)
    (hh : (x+y)*offset ≤ multiply n x y + shift n (3*offset^2)) :
    raw (rawMul n x y) i = signed x i * signed y i := by
  have lx {j : Nat} (hj : j < n) : lane x j < 2^59 :=
    lane_bounded hj (by decide +kernel) hx
  have ly {j : Nat} (hj : j < n) : lane y j < 2^59 :=
    lane_bounded hj (by decide +kernel) hy
  have hmul {j : Nat} (hj : j < n) : lane (multiply n x y) j = lane x j * lane y j := by
    apply lane_mul hj (by decide +kernel) (Nat.lt_of_lt_of_le (lx hj) (by decide +kernel))
    intro k hk
    have hk' := Nat.lt_of_le_of_lt hk hj
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (lx hk')) (Nat.le_of_lt (ly hk')))
      (by decide +kernel)
  have h₂ {j : Nat} (hj : j < n) : lane (x+y) j = lane x j + lane y j := by
    apply lane_add
    intro k hk
    have hk' := Nat.lt_of_le_of_lt hk hj
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt (lx hk')) (Nat.le_of_lt (ly hk')))
      (by decide +kernel)
  have h₃ {j : Nat} (hj : j < n) : lane ((x+y)*offset) j = (lane x j+lane y j)*offset := by
    rw [lane_scalar,h₂ hj]
    intro k hk
    have hk' := Nat.lt_of_le_of_lt hk hj
    rw [h₂ hk']
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right offset
      (Nat.add_le_add (Nat.le_of_lt (lx hk')) (Nat.le_of_lt (ly hk')))) (by decide +kernel)
  have h₄ {j : Nat} (hj : j < n) :
      lane (multiply n x y + shift n (3*offset^2)) j = lane x j*lane y j+3*offset^2 := by
    rw [lane_add,hmul hj,lane_shift hj (by decide +kernel)]
    intro k hk
    have hk' := Nat.lt_of_le_of_lt hk hj
    rw [hmul hk',lane_shift hk' (by decide +kernel)]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.le_of_lt (lx hk')) (Nat.le_of_lt (ly hk'))) _) (by decide +kernel)
  have h₅ {j : Nat} (hj : j < n) :
      (lane x j+lane y j)*offset ≤ lane x j*lane y j+3*offset^2 := by
    by_cases hl : lane x j ≤ offset
    · have g := ly hj
      have ht := Nat.mul_le_mul_right offset (Nat.add_le_add hl (Nat.le_of_lt g))
      exact Nat.le_trans ht (Nat.le_trans (by decide +kernel : (offset+2^59)*offset ≤ 3*offset^2)
        (Nat.le_add_left _ _))
    have ht := Nat.mul_le_mul_right offset (Nat.le_of_lt (lx hj))
    have hu := Nat.mul_le_mul_right (lane y j) (Nat.le_of_not_le hl)
    rw [Nat.add_mul,Nat.mul_comm (lane y j)]
    exact Nat.le_trans (Nat.add_le_add ht hu) (by rw [Nat.add_comm]; exact Nat.add_le_add_left (by decide +kernel) _)
  rw [raw,rawMul,lane_sub _ hh,h₃ hi,h₄ hi,Int.natCast_sub (h₅ hi)]
  · simp only [signed,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.mul_sub,Int.sub_mul,
      Int.add_mul,Int.mul_comm (offset:Int)]
    unfold offset
    omega
  intro j hj
  have hj' := Nat.lt_of_le_of_lt hj hi
  rw [h₃ hj',h₄ hj']
  exact h₅ hj'


def success (n x y : Nat) : Bool :=
  compact n x && compact n y && decide ((x+y)*offset ≤ multiply n x y + shift n (3*offset^2))

theorem product_correct {n x y i : Nat} (hi : i < n) (h : success n x y = true) :
    raw (rawMul n x y) i = signed x i * signed y i := by
  simp only [success,Bool.and_eq_true,decide_eq_true_eq] at h
  exact mul_signed hi h.1.1 h.1.2 h.2

def recenter (n x b : Nat) : Nat := down n 40 x - shift n (b-offset)
def permitted (n x b : Nat) : Bool :=
  decide (shift n (b-offset) ≤ down n 40 x) && leVec n (shift n (b-offset)) (down n 40 x)

theorem recenter_correct {n x b i : Nat} (hi : i < n)
    (hb : offset ≤ b) (hl : b < base) (h : permitted n x b = true) :
    signed (recenter n x b) i = ((lane x i:Int) - (b:Int)*unit) / unit := by
  simp only [permitted,Bool.and_eq_true,decide_eq_true_eq] at h
  have hg (j : Nat) (hj : j ≤ i) := lane_le (Nat.lt_of_le_of_lt hj hi) h.2
  have hh := hg i (Nat.le_refl _)
  rw [signed,recenter,lane_sub hg h.1, Int.natCast_sub hh, lane_down hi (by decide +kernel),
    lane_shift hi (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hl), Int.natCast_sub hb,
    Int.sub_mul_ediv_right _ _ (by decide +kernel), Int.natCast_ediv]
  change (lane x i:Int) / unit - ((b:Int) - offset) - offset = _
  omega

def productAt (n x y : Nat) := recenter n (rawMul n x y) (2^77)
def productOK (n x y : Nat) : Bool :=
  success n x y && permitted n (rawMul n x y) (2^77)

theorem productAt_correct {n x y i : Nat} (hi : i < n) (h : productOK n x y = true) :
    signed (productAt n x y) i = signed x i * signed y i / unit := by
  obtain ⟨hs,hp⟩ := Bool.and_eq_true_iff.mp h
  rw [productAt,recenter_correct hi (by decide +kernel : offset ≤ 2^77)
    (by decide +kernel) hp]
  exact congrArg (fun a => a/unit) (product_correct hi hs)

def pair (n x y z w : Nat) := rawMul n x y + rawMul n z w
def pairAt (n x y z w : Nat) := recenter n (pair n x y z w) (2^78)
def pairOK (n x y z w : Nat) : Bool :=
  success n x y && success n z w && bounded n 126 (rawMul n x y) &&
    bounded n 126 (rawMul n z w) && permitted n (pair n x y z w) (2^78)

theorem pairAt_correct {n x y z w i : Nat} (hi : i < n) (h : pairOK n x y z w = true) :
    signed (pairAt n x y z w) i =
      (signed x i * signed y i + signed z i * signed w i) / unit := by
  simp only [pairOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hx,hz⟩,hb⟩,hc⟩,hp⟩ := h
  rw [pairAt,recenter_correct hi (by decide +kernel : offset ≤ 2^78) (by decide +kernel) hp,
    ← product_correct hi hx,← product_correct hi hz,pair,lane_add,Int.natCast_add]
  · apply congrArg (fun x => x / unit)
    unfold raw offset unit
    omega
  intro j hj
  have h' := Nat.lt_of_le_of_lt hj hi
  exact Nat.lt_of_le_of_lt (Nat.add_le_add
    (Nat.le_of_lt (lane_bounded h' (by decide +kernel) hb))
    (Nat.le_of_lt (lane_bounded h' (by decide +kernel) hc))) (by decide +kernel)

end FreeOrder.FullInfo.Packed
