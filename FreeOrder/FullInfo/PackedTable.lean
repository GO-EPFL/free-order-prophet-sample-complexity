import FreeOrder.FullInfo.PackedLookup

/-! Precompute blocks of the large-weight table from the sparse
certificate. The two price fields and the discounted endpoints use
only the forward and backward recurrences. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.Large LargeSegments Sparse

def cons (x y : Nat) := x + base*y

theorem cons_head {x : Nat} (hx : x < base) (y : Nat) : lane (cons x y) 0 = x := by
  rw [cons,lane_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

theorem cons_tail {x : Nat} (hx : x < base) (y i : Nat) :
    lane (cons x y) (i+1) = lane y i := by
  rw [cons,lane_next,Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt hx,Nat.zero_add]

structure Columns where
  keys : Nat
  low : Nat
  high : Nat
  lower : Nat
  upper : Nat
deriving DecidableEq

def Columns.Valid (d : Columns) (n : Nat) :=
  ∀ t < n,
    let i := lane d.keys t
    (row make i).exp = interval (lane d.low t) (lane d.high t) ∧
    (row make i).U = interval (lane d.lower t) (lane d.upper t) ∧ i ≤ emax

def Columns.empty : Columns := ⟨0,0,0,0,0⟩

def pack (i a b l u : Nat) (d : Columns) : Columns :=
  ⟨cons i d.keys,cons a d.low,cons b d.high,cons l d.lower,cons u d.upper⟩

def short (i a b l u : Nat) : Bool :=
  i < base && a < base && b < base && l < base && u < base

theorem pack_good {n : Nat} {d : Columns} {i a b l u : Nat}
    (hs : short i a b l u = true) (hi : i ≤ emax)
    (ha : Accurate i a b) (hu : (row make i).U = interval l u) (hd : d.Valid n) :
    (pack i a b l u d).Valid (n+1) := by
  simp only [short,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := hs
  intro j hj
  cases j with
  | zero =>
    simp only [pack,cons_head h1,cons_head h2,cons_head h3,cons_head h4,cons_head h5]
    exact ⟨ha,hu,hi⟩
  | succ j =>
    simp only [pack,cons_tail h1,cons_tail h2,cons_tail h3,cons_tail h4,cons_tail h5]
    exact hd j (by omega)

def build : Nat → Nat → Nat → Nat → LargeSegments.Entry → Option (LargeSegments.Entry × Columns)
  | 0,i,a,b,e =>
    if i == e.i && a == e.a && b == e.b then some (e,Columns.empty) else none
  | n+1,i,a,b,e =>
    if validPrice i a b then
      match build n (i+1) (Slope.loP a LargeSegments.low) (Slope.hiP b LargeSegments.high) e with
      | none => none
      | some (x,d) =>
        let r := back i a b x
        if x.l ≤ x.u && min (tagLow i a b) x.p ≤ max (tagHigh i a b) x.q &&
            short i a b r.l r.u
        then some (r,pack i a b r.l r.u d) else none
    else none

theorem build_good {n i a b : Nat} {e e' : LargeSegments.Entry} {d : Columns}
    (hi : i+n = e.i) (hN : e.i ≤ emax) (ha : Accurate i a b)
    (hG : Good e) (h : build n i a b e = some (e',d)) :
    e'.i = i ∧ Good e' ∧ d.Valid n := by
  induction n generalizing i a b e' d with
  | zero =>
    rw [build] at h
    split at h
    · cases h
      exact ⟨hi.symm,hG,fun _ hj => by omega⟩
    · contradiction
  | succ n ih =>
    rw [build] at h
    split at h
    · rename_i hv
      split at h
      · contradiction
      · rename_i x c hx
        dsimp only at h
        split at h
        · rename_i hbound
          simp only [Bool.and_eq_true,decide_eq_true_eq] at hbound
          cases h
          have hp := price_eq (by omega) ha hv
          simp only [validPrice,Bool.and_eq_true,decide_eq_true_eq] at hv
          have hn : Accurate (i+1) (Slope.loP a LargeSegments.low) (Slope.hiP b LargeSegments.high) := by
            unfold Accurate at *
            rw [exp_at (by omega),ha,show pulse.flip = interval LargeSegments.low LargeSegments.high from rfl,
              interval_mul hv.1.1.1.1.1.2 (by decide +kernel)]
          obtain ⟨he,hx',hd⟩ := ih (by omega) hn hx
          have hu := neighbor_eq hx' hp he.symm (by omega) hbound.1.2 hbound.1.1
          exact ⟨rfl,⟨ha,hu,hp⟩,pack_good hbound.2 (by omega) ha hu hd⟩
        · contradiction
    · contradiction

def extract (m n : Nat) : Option Columns := do
  let q ← lookupTable.find m
  let e ← lookupTable.find (m+n)
  if m+n ≤ emax then
    let (_,d) ← build n m q.a q.b e
    return d
  else none

theorem extract_sound {m n : Nat} {d : Columns} (h : extract m n = some d) :
    d.Valid n := by
  unfold extract at h
  simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff] at h
  obtain ⟨x,hx,y,hy,h⟩ := h
  have hx' := validLookup _ _ hx
  have hy' := validLookup _ _ hy
  split at h
  · rename_i hu
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨e,r⟩,hr,he⟩ := h
    cases he
    exact (build_good hy'.1 (by omega) (by rw [hx'.1]; exact hx'.2.1) hy'.2 hr).2.2
  · contradiction

/-- The positive denominator may have up to 88 bits. The quotient is
bounded by 2^40. The product itself is checked before multiplication
by comparing the divisor with a block-dependent upper bound. -/
def safeQuot (n x y q a b : Nat) : Bool :=
  bounded n a q && bounded n b y && bounded n 120 x && a ≤ 60 && b ≤ 90 &&
    a+b ≤ 124 && leVec n (mul n q y 60) x && leVec n (x+ones n) (mul n q y 60 + y)

theorem safeQuot_sound {n x y q a b i : Nat} (h : safeQuot n x y q a b = true) (hi : i < n) :
    lane x i / lane y i = lane q i := by
  simp only [safeQuot,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hq,hy⟩,hx⟩,ha⟩,hb⟩,hab⟩,hl⟩,hu⟩ := h
  have hs {j : Nat} (hj : j < n) :
      lane q j * lane y j ≤ 2^124 := by
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt (lane_bounded hj
      (by unfold width;omega) hq)) (Nat.le_of_lt (lane_bounded hj
      (by unfold width;omega) hy))) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) hab
  have hm {j : Nat} (hj : j < n) : lane (mul n q y 60) j = lane q j * lane y j := by
    apply lane_mul hj (by decide +kernel)
    · exact Nat.lt_of_lt_of_le (lane_bounded hj (by unfold width;omega) hq)
        (Nat.pow_le_pow_right (by decide) ha)
    intro k hk
    exact Nat.lt_of_le_of_lt (hs (Nat.lt_of_le_of_lt hk hj)) (by decide +kernel)
  have lo := lane_le hi hl
  have up := lane_le hi hu
  have mb {j : Nat} (hj : j < n) : lane (mul n q y 60) j + lane y j < base := by
    rw [hm hj]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (hs hj)
      (Nat.le_trans (Nat.le_of_lt (lane_bounded hj (by unfold width;omega) hy))
        (Nat.pow_le_pow_right (by decide) hb))) (by decide +kernel)
  have po {j : Nat} (hj : j < n) : lane x j + lane (ones n) j < base := by
    rw [lane_ones hj]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.le_of_lt (lane_bounded hj (by decide +kernel) hx)) _) (by decide +kernel)
  rw [hm hi] at lo
  rw [lane_add (fun _ hj => po (Nat.lt_of_le_of_lt hj hi)),
    lane_add (fun _ hj => mb (Nat.lt_of_le_of_lt hj hi)),
    lane_ones hi, hm hi, ← Nat.succ_mul] at up
  exact Nat.div_eq_of_lt_le lo up

def vLo (d : Columns) (n v a b : Nat) : Bool :=
  safeQuot n (shift n (scale*scale)) d.high v a b && bounded n 60 v && leVec n v (shift n scale)
def vHi (d : Columns) (n v a b : Nat) : Bool :=
  safeQuot n (shift n (scale*scale-1)) d.low (v-ones n) a b && bounded n 60 v &&
    leVec n (ones n) v && leVec n v (shift n scale) && decide (ones n ≤ v)
def discountOK (d : Columns) (n l u a b : Nat) := vLo d n l a b && vHi d n u a b && leVec n (ones n) d.low

theorem discount_get {d : Columns} {n l u i a b : Nat} (hd : d.Valid n)
    (h : discountOK d n l u a b = true) (hi : i < n) :
    (row make (lane d.keys i)).v = interval (lane l i) (lane u i) := by
  obtain ⟨ha,_,hb⟩ := hd i hi
  simp only [discountOK,vLo,vHi,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl,_⟩,_⟩,⟨⟨⟨⟨hu,_⟩,hx⟩,hy⟩,hz⟩⟩,ha'⟩ := h
  have h0 := lane_le hi ha'
  rw [lane_ones hi] at h0
  have h1 := safeQuot_sound hl hi
  rw [lane_shift hi (by decide +kernel)] at h1
  have h2 := safeQuot_sound hu hi
  rw [lane_shift hi (by decide +kernel),
    lane_sub (fun j hj => lane_le (Nat.lt_of_le_of_lt hj hi) hx) hz,lane_ones hi] at h2
  have h3 := lane_le hi hx
  rw [lane_ones hi] at h3
  have h4 := lane_le hi hy
  rw [lane_shift hi (by decide +kernel)] at h4
  have h5 : drawHigh (lane d.low i) = lane u i := by
    change (scale*scale-1)/lane d.low i + 1 = lane u i
    omega
  rw [sample_v hb,ha,discount h0 (Nat.le_trans (Nat.le_of_eq h5) h4), h5]
  exact congrArg (fun z => interval z _) h1

end FreeOrder.FullInfo.Packed
