import Std

/-!
# Arithmetic on packed vectors of unsigned fixed-point endpoints

A natural number stores a vector of 128-bit lanes, starting with the least
significant lane. Masking, addition, and multiplication by a scalar all
have short proofs by induction on the lane index. Multiplication of two
vectors uses one mask per bit of the first factor. Each mask selects all
the corresponding lanes of the second factor at once.
-/

namespace FreeOrder.FullInfo.Packed

def width : Nat := 128
def base : Nat := 2 ^ width

theorem base_pos : 0 < base := by decide +kernel
theorem base_gt : 1 < base := by decide +kernel

def lane (x i : Nat) : Nat := x / base ^ i % base

theorem lane_zero (x : Nat) : lane x 0 = x % base := by simp [lane]

theorem lane_next (x i : Nat) : lane x (i+1) = lane (x/base) i := by
  simp only [lane, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm base]

theorem lane_lt (x i : Nat) : lane x i < base := Nat.mod_lt _ base_pos

def ones (n : Nat) : Nat := (base^n - 1)/(base-1)

theorem geometric {b : Nat} (hb : 1 < b) (n : Nat) :
    b^n = 1 + (b-1)*((b^n-1)/(b-1)) ∧
    (b^(n+1)-1)/(b-1) = 1 + b*((b^n-1)/(b-1)) := by
  have geom (k : Nat) (h : b^k = 1 + (b-1)*((b^k-1)/(b-1))) :
      b^(k+1) = 1 + (b-1)*(1 + b*((b^k-1)/(b-1))) := by
    rw [Nat.pow_succ,Nat.mul_comm, congrArg (fun z => b*z) h]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add (b-1), Nat.mul_one, Nat.mul_left_comm b (b-1)]
    omega
  have step (k : Nat) (h : b^k = 1 + (b-1)*((b^k-1)/(b-1))) :
      (b^(k+1)-1)/(b-1) = 1 + b*((b^k-1)/(b-1)) := by
    rw [geom k h, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega : 0 < b-1)]
  have hi : b^n = 1 + (b-1)*((b^n-1)/(b-1)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [step n ih]; exact geom n ih
  exact ⟨hi,step n hi⟩

theorem ones_next (n : Nat) : ones (n+1) = 1 + base * ones n := (geometric base_gt n).2

theorem lane_ones {n i : Nat} (hi : i < n) : lane (ones n) i = 1 := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [ones_next,lane_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt base_gt]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [ones_next,lane_next,Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt base_gt,
          Nat.zero_add]
      exact ih (by omega)

theorem lane_and (x y i : Nat) : lane (x &&& y) i = lane x i &&& lane y i := by
  unfold lane base
  rw [← Nat.pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem sum_split (x y : Nat) :
    x + y = (x % base + y % base) + base * (x/base + y/base) := by
  rw [Nat.mul_add]
  have hx := Nat.mod_add_div x base
  have hy := Nat.mod_add_div y base
  omega

theorem lane_add {x y i : Nat} (h : ∀ j ≤ i, lane x j + lane y j < base) :
    lane (x+y) i = lane x i + lane y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 (Nat.le_refl _)
    simp only [lane_zero] at *
    rw [sum_split x y,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [lane_zero] at h0
    rw [lane_next, lane_next, lane_next, sum_split x y, Nat.add_mul_div_left _ _ base_pos,
      Nat.div_eq_of_lt h0, Nat.zero_add]
    apply ih
    intro j hj
    rw [← lane_next, ← lane_next]
    exact h (j+1) (by omega)

theorem scalar_split (x c : Nat) :
    x * c = x % base * c + base * ((x/base) * c) := by
  rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]

theorem lane_scalar {x c i : Nat} (h : ∀ j ≤ i, lane x j * c < base) :
    lane (x*c) i = lane x i * c := by
  induction i generalizing x with
  | zero =>
    have h0 := h 0 (Nat.le_refl _)
    simp only [lane_zero] at *
    rw [scalar_split x c,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [lane_zero] at h0
    rw [lane_next, lane_next, scalar_split x c, Nat.add_mul_div_left _ _ base_pos,
      Nat.div_eq_of_lt h0, Nat.zero_add]
    apply ih
    intro j hj
    rw [← lane_next]
    exact h (j+1) (by omega)


def digits (x k : Nat) := x % 2 ^ k
def bit (x k : Nat) := x / 2 ^ k % 2
def bitsAt (n x k : Nat) := (x >>> k) &&& ones n
def select (n x y k : Nat) := (bitsAt n x k * (base-1)) &&& y
def mul (n x y : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mul n x y k + (select n x y k <<< k)

theorem lane_bitsAt {n x i k : Nat} (hi : i < n) (hk : k < width) :
    lane (bitsAt n x k) i = bit (lane x i) k := by
  rw [bitsAt, lane_and, lane_ones hi, Nat.shiftRight_eq_div_pow]
  change lane (x/2^k) i &&& (2^1-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, lane, lane, bit]
  have hv : 2 ∣ base := Nat.pow_dvd_pow 2 (show 1 ≤ width by decide +kernel)
  have hw : 2^k * 2 ∣ base := Nat.pow_dvd_pow 2 (show k + 1 ≤ width from hk)
  rw [Nat.mod_mod_of_dvd _ hv,Nat.div_div_eq_div_mul, Nat.mul_comm (2^k),
      ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self (x/base^i % base) (2^k) 2,
      Nat.mod_mod_of_dvd _ hw, Nat.mod_mul_right_div_self]

theorem bit_bound (x k : Nat) : bit x k ≤ 1 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))

theorem lane_select {n x y i k : Nat} (hi : i < n) (hk : k < width) :
    lane (select n x y k) i = bit (lane x i) k * lane y i := by
  rw [select, lane_and, lane_scalar, lane_bitsAt hi hk]
  · rcases Nat.mod_two_eq_zero_or_one (lane x i / 2^k) with h|h
    · rw [bit, h,Nat.zero_mul,Nat.zero_and,Nat.zero_mul]
    · rw [bit,h,Nat.one_mul,Nat.one_mul,Nat.and_comm]
      exact Nat.and_two_pow_sub_one_of_lt_two_pow (lane_lt _ _)
  · intro j hj
    rw [lane_bitsAt (Nat.lt_of_le_of_lt hj hi) hk]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (bit_bound _ _))
      (by rw [Nat.one_mul]; have := base_gt; omega)

theorem product_step (a b k : Nat) :
    digits a (k+1) * b = digits a k * b + bit a k * b * 2^k := by
  rw [digits, Nat.pow_succ, Nat.mod_mul, Nat.add_mul, digits, bit,
    Nat.mul_assoc (2^k), Nat.mul_comm (2^k)]

theorem term_bound {a b k : Nat} (h : a*b < base) :
    digits a k * b + bit a k * b * 2^k < base := by
  rw [← product_step]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) h

theorem lane_term {n x y i k : Nat} (hi : i < n) (hk : k < width)
    (h : ∀ j ≤ i, lane x j * lane y j < base) :
    lane (select n x y k <<< k) i = bit (lane x i) k * lane y i * 2^k := by
  rw [Nat.shiftLeft_eq, lane_scalar, lane_select hi hk]
  intro j hj
  rw [lane_select (Nat.lt_of_le_of_lt hj hi) hk]
  exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (term_bound (k:=k) (h j hj))

theorem lane_mul_partial {n x y i k : Nat} (hi : i < n) (hk : k ≤ width)
    (h : ∀ j ≤ i, lane x j * lane y j < base) :
    lane (mul n x y k) i = digits (lane x i) k * lane y i := by
  induction k generalizing i with
  | zero => simp [mul, lane, digits, Nat.mod_one]
  | succ k ih =>
    rw [mul, lane_add, ih hi (Nat.le_of_succ_le hk) h, lane_term hi hk h, ← product_step]
    intro j hj
    have hj' := Nat.lt_of_le_of_lt hj hi
    have h' : ∀ a ≤ j, lane x a * lane y a < base := fun a ha => h a (Nat.le_trans ha hj)
    rw [ih hj' (Nat.le_of_succ_le hk) h', lane_term hj' hk h']
    exact term_bound (h j hj)

theorem lane_mul {n x y i k : Nat} (hi : i < n) (hk : k ≤ width)
    (hx : lane x i < 2^k) (h : ∀ j ≤ i, lane x j * lane y j < base) :
    lane (mul n x y k) i = lane x i * lane y i := by
  rw [lane_mul_partial hi hk h, digits, Nat.mod_eq_of_lt hx]


def keep (n k x : Nat) := x &&& (ones n * (2^k-1))
def bounded (n k x : Nat) : Bool := keep n k x == x

theorem lane_keep {n k i : Nat} (hi : i < n) (hk : k ≤ width) (x : Nat) :
    lane (keep n k x) i = lane x i % 2^k := by
  rw [keep, lane_and, lane_scalar, lane_ones hi, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  intro j hj
  rw [lane_ones (Nat.lt_of_le_of_lt hj hi), Nat.one_mul]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  unfold base
  have h' := Nat.pow_pos (n:=k) (by decide : 0 < 2)
  omega

theorem lane_bounded {n k i x : Nat} (hi : i < n) (hk : k ≤ width)
    (h : bounded n k x = true) : lane x i < 2^k := by
  have he := lane_keep hi hk x
  rw [beq_iff_eq.mp h] at he
  exact he.symm ▸ (Nat.mod_lt (lane x i) (Nat.pow_pos (by decide : 0 < 2) (n:=k)))

def down (n k x : Nat) := keep n (width-k) (x >>> k)

theorem lane_down {n k i : Nat} (hi : i < n) (hk : k ≤ width) (x : Nat) :
    lane (down n k x) i = lane x i / 2^k := by
  have he : 2^k * 2^(width-k) = base := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hk]; rfl
  rw [down, lane_keep hi (Nat.sub_le _ _), Nat.shiftRight_eq_div_pow, lane, lane,
    Nat.div_div_eq_div_mul, Nat.mul_comm (2^k), ← Nat.div_div_eq_div_mul,
    Nat.mod_mod_of_dvd _ (show 2^(width-k) ∣ base from Nat.pow_dvd_pow 2 (Nat.sub_le _ _)),
    ← Nat.mod_mul_right_div_self, he]

theorem lane_sub {x y i : Nat} (h : ∀ j ≤ i, lane y j ≤ lane x j)
    (hlt : y ≤ x) : lane (x-y) i = lane x i - lane y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 (Nat.le_refl _)
    simp only [lane_zero] at *
    have hd : y/base ≤ x/base := Nat.div_le_div_right hlt
    have he : x-y = x%base-y%base + base*(x/base-y/base) := by
      rw [Nat.mul_sub]
      have hx := Nat.mod_add_div x base
      have hy := Nat.mod_add_div y base
      have hh := Nat.mul_le_mul_left base hd
      omega
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.sub_le _ _) (Nat.mod_lt _ base_pos))]
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [lane_zero] at h0
    have hd : y/base ≤ x/base := Nat.div_le_div_right hlt
    have he : x-y = x%base-y%base + base*(x/base-y/base) := by
      rw [Nat.mul_sub]
      have hx := Nat.mod_add_div x base
      have hy := Nat.mod_add_div y base
      have hh := Nat.mul_le_mul_left base hd
      omega
    rw [lane_next, lane_next, lane_next, he, Nat.add_mul_div_left _ _ base_pos,
      Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ base_pos)), Nat.zero_add]
    apply ih _ hd
    intro j hj
    rw [← lane_next, ← lane_next]
    exact h (j+1) (by omega)


def largeBit : Nat := 2 ^ 127
def limit (n : Nat) := ones n * largeBit

theorem lane_limit {n i : Nat} (hi : i < n) : lane (limit n) i = largeBit := by
  rw [limit,lane_scalar,lane_ones hi,Nat.one_mul]
  intro j hj
  rw [lane_ones (Nat.lt_of_le_of_lt hj hi),Nat.one_mul]
  decide +kernel

theorem bit_limit : largeBit + largeBit = base := by decide +kernel

def leVec (n x y : Nat) : Bool :=
  let z := limit n + y
  decide (x ≤ z) && bounded n 127 x && bounded n 127 y &&
    ((z-x) &&& limit n == limit n)

theorem lane_le {n x y i : Nat} (hi : i < n) (h : leVec n x y = true) :
    lane x i ≤ lane y i := by
  simp only [leVec,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hxy,hx⟩,hy⟩,he⟩ := h
  have lx (j : Nat) (hj : j < n) : lane x j < largeBit :=
    lane_bounded hj (by decide +kernel) hx
  have ly (j : Nat) (hj : j < n) : lane y j < largeBit :=
    lane_bounded hj (by decide +kernel) hy
  have lz {j : Nat} (hj : j < n) : lane (limit n+y) j = largeBit + lane y j := by
    rw [lane_add,lane_limit hj]
    intro t ht
    have ht' := Nat.lt_of_le_of_lt ht hj
    rw [lane_limit ht', ← bit_limit]
    exact Nat.add_lt_add_left (ly t ht') _
  have hb := congrArg (fun t => lane t i) he
  change lane ((limit n + y - x) &&& limit n) i = lane (limit n) i at hb
  rw [lane_and,lane_limit hi,lane_sub _ hxy, lz hi] at hb
  · have hl : (largeBit + lane y i - lane x i) &&& largeBit ≤ largeBit + lane y i - lane x i := Nat.and_le_left
    rw [hb] at hl
    have hp : 0 < largeBit := by decide +kernel
    omega
  · intro t ht
    have ht' := Nat.lt_of_le_of_lt ht hi
    rw [lz ht']
    exact Nat.le_trans (Nat.le_of_lt (lx t ht')) (Nat.le_add_right _ _)


def multiply (n x y : Nat) : Nat := mul n x y 60

theorem lane_multiply {n x y i : Nat} (hi : i < n) (hx : bounded n 60 x = true)
    (hy : bounded n 60 y = true) :
    lane (multiply n x y) i = lane x i * lane y i := by
  apply lane_mul hi (by decide +kernel) (lane_bounded hi (by decide +kernel) hx)
  intro j hj
  have hj' := Nat.lt_of_le_of_lt hj hi
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.le_of_lt (lane_bounded hj' (by decide +kernel) hx))
    (Nat.le_of_lt (lane_bounded hj' (by decide +kernel) hy))) (by decide +kernel)

def quotient (n x y q : Nat) : Bool :=
  bounded n 60 q && bounded n 60 y && bounded n 120 x &&
    leVec n (multiply n q y) x && leVec n (x+ones n) (multiply n q y+y)

theorem lane_quotient {n x y q i : Nat} (hi : i < n) (h : quotient n x y q = true) :
    lane x i / lane y i = lane q i := by
  simp only [quotient,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hq,hy⟩,hx⟩,hl⟩,hu⟩ := h
  have lo := lane_le hi hl
  have up := lane_le hi hu
  have mulBound {j : Nat} (hj : j < n) : lane (multiply n q y) j + lane y j < base := by
    rw [lane_multiply hj hq hy]
    have hq' := Nat.le_of_lt (lane_bounded hj (by decide +kernel) hq)
    have hy' := Nat.le_of_lt (lane_bounded hj (by decide +kernel) hy)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul hq' hy') hy') (by decide +kernel)
  have plusOne {j : Nat} (hj : j < n) : lane x j + lane (ones n) j < base := by
    rw [lane_ones hj]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.le_of_lt (lane_bounded hj (by decide +kernel) hx)) _) (by decide +kernel)
  rw [lane_multiply hi hq hy] at lo
  rw [lane_add (fun _ hj => plusOne (Nat.lt_of_le_of_lt hj hi)),
    lane_add (fun _ hj => mulBound (Nat.lt_of_le_of_lt hj hi)),
    lane_ones hi, lane_multiply hi hq hy, ← Nat.succ_mul] at up
  exact Nat.div_eq_of_lt_le lo up

end FreeOrder.FullInfo.Packed
