import FreeOrder.FullInfo.SignedSelect
namespace FreeOrder.FullInfo.Packed
open Cert

def plus (n x y : Nat) := x+y-zeroVec n
def plusOK (n x y : Nat) : Bool :=
  compact n x && compact n y && leVec n (zeroVec n) (x+y) && decide (zeroVec n ≤ x+y)

theorem signed_plus {n i x y : Nat} (hi : i < n) (h : plusOK n x y = true) :
    signed (plus n x y) i = signed x i + signed y i := by
  simp only [plusOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,hy⟩,hs⟩,hh⟩ := h
  have hl (j : Nat) (hj : j ≤ i) := lane_le (Nat.lt_of_le_of_lt hj hi) hs
  rw [signed,plus,lane_sub hl hh,Int.natCast_sub (hl i (Nat.le_refl _)),
    zeroVec,lane_shift hi (by decide +kernel),lane_add,signed,signed]
  · omega
  intro j hj
  have ht := Nat.lt_of_le_of_lt hj hi
  exact Nat.lt_of_le_of_lt (Nat.add_le_add
    (Nat.le_of_lt (lane_bounded ht (by decide +kernel : 59 ≤ width) hx))
    (Nat.le_of_lt (lane_bounded ht (by decide +kernel : 59 ≤ width) hy))) (by decide +kernel)

def minus (n x y : Nat) := plus n x (flip n y)
def minusOK (n x y : Nat) : Bool := flipOK n y && plusOK n x (flip n y)

theorem signed_minus {n i x y : Nat} (hi : i < n) (h : minusOK n x y = true) :
    signed (minus n x y) i = signed x i - signed y i := by
  obtain ⟨hy,hp⟩ := Bool.and_eq_true_iff.mp h
  rw [minus,signed_plus hi hp,signed_flip hi hy,Int.sub_eq_add_neg]

def three (n x y z w u v : Nat) := pair n x y z w + rawMul n u v
def threeOK (n x y z w u v : Nat) : Bool :=
  success n x y && success n z w && success n u v &&
  bounded n 125 (rawMul n x y) && bounded n 125 (rawMul n z w) &&
  bounded n 125 (rawMul n u v)

theorem signed_three {n x y z w u v i : Nat} (hi : i < n)
    (h : threeOK n x y z w u v = true) :
    (lane (three n x y z w u v) i:Int) - ((6*offset^2:Nat):Int) =
      signed x i * signed y i + signed z i * signed w i + signed u i * signed v i := by
  simp only [threeOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hx,hz⟩,hu⟩,ha⟩,hb⟩,hc⟩ := h
  have hf (j : Nat) (hj : j < n) :
      lane (rawMul n x y) j + lane (rawMul n z w) j < base :=
    Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.le_of_lt (lane_bounded hj (by decide +kernel) ha))
      (Nat.le_of_lt (lane_bounded hj (by decide +kernel) hb))) (by decide +kernel)
  have hp (j : Nat) (hj : j < n) :
      lane (pair n x y z w) j = lane (rawMul n x y) j + lane (rawMul n z w) j :=
    lane_add (fun k hk => hf _ (Nat.lt_of_le_of_lt hk hj))
  rw [three,lane_add,hp i hi,← product_correct hi hx,← product_correct hi hz,← product_correct hi hu]
  · unfold raw offset
    omega
  intro j hj
  have h' := Nat.lt_of_le_of_lt hj hi
  rw [hp j h']
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add
    (Nat.le_of_lt (lane_bounded h' (by decide +kernel) ha))
    (Nat.le_of_lt (lane_bounded h' (by decide +kernel) hb)))
    (Nat.le_of_lt (lane_bounded h' (by decide +kernel) hc))) (by decide +kernel)

def ceilThree (n x y z w u v : Nat) :=
  recenter n (three n x y z w u v + shift n (6*scale-1)) (6*2^76)
def ceilThreeOK (n x y z w u v : Nat) : Bool :=
  threeOK n x y z w u v && bounded n 127 (three n x y z w u v) &&
    permitted n (three n x y z w u v + shift n (6*scale-1)) (6*2^76)

theorem signed_ceilThree {n x y z w u v i : Nat} (hi : i < n)
    (h : ceilThreeOK n x y z w u v = true) :
    signed (ceilThree n x y z w u v) i =
      -(-(signed x i * signed y i + signed z i * signed w i + signed u i * signed v i)/unit)+5 := by
  simp only [ceilThreeOK,Bool.and_eq_true] at h
  obtain ⟨⟨hs,ht⟩,hp⟩ := h
  rw [ceilThree,recenter_correct hi (by decide +kernel : offset ≤ 6*2^76) (by decide +kernel) hp,
    ← signed_three hi hs, lane_add,lane_shift hi (by decide +kernel)]
  · unfold unit offset scale
    omega
  intro j hj
  have hj' := Nat.lt_of_le_of_lt hj hi
  rw [lane_shift hj' (by decide +kernel)]
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.le_of_lt (lane_bounded hj' (by decide +kernel) ht)) _)
    (by decide +kernel)

end FreeOrder.FullInfo.Packed
