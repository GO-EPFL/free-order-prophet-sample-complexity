import FreeOrder.FullInfo.Slopes
import FreeOrder.FullInfo.PackedPanel
/-! Positive reciprocal witnesses for the fixed-point primitives. The
two floor/ceiling inequalities are evaluated for all coordinates at once. -/
namespace FreeOrder.FullInfo.Packed
open Cert

def posOK (n x : Nat) : Bool :=
  compact n x && leVec n (shift n (offset+1)) x && decide (zeroVec n ≤ x)

def natural (n x : Nat) := x - zeroVec n

theorem natural_signed {n x i : Nat} (hi : i < n) (h : posOK n x = true) :
    (lane (natural n x) i:Int) = signed x i ∧ 0 < signed x i := by
  simp only [posOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,hl⟩,hs⟩ := h
  have hb {j : Nat} (hj : j < n) : offset+1 ≤ lane x j := by
    have he := lane_le hj hl
    rw [lane_shift hj (by decide +kernel)] at he
    exact he
  have hm (j : Nat) (hj : j ≤ i) : lane (zeroVec n) j ≤ lane x j := by
    have hj' := Nat.lt_of_le_of_lt hj hi
    rw [zeroVec,lane_shift hj' (by decide +kernel)]
    exact Nat.le_of_succ_le (hb hj')
  rw [natural,lane_sub hm hs,Int.natCast_sub (hm i (Nat.le_refl _)),zeroVec,
    lane_shift hi (by decide +kernel),signed]
  have := hb hi
  omega

def recipOK (n x q : Nat) : Bool :=
  posOK n x && posOK n q &&
  quotient n (shift n (scale*scale)) (natural n x) (natural n q)

theorem signed_recip {n x q i : Nat} (hi : i < n) (h : recipOK n x q = true) :
    signed q i = unit*unit / signed x i := by
  simp only [recipOK,Bool.and_eq_true] at h
  obtain ⟨⟨hx,hq⟩,he⟩ := h
  have hh := lane_quotient hi he
  rw [lane_shift hi (by decide +kernel)] at hh
  rw [← (natural_signed hi hq).1,← (natural_signed hi hx).1,← hh,Int.natCast_ediv]
  rfl

def upRecipOK (n x q : Nat) : Bool :=
  posOK n x && posOK n q &&
  quotient n (shift n (scale*scale-1)) (natural n x) (natural n q - ones n) &&
  decide (ones n ≤ natural n q)

theorem signed_upRecip {n x q i : Nat} (hi : i < n) (h : upRecipOK n x q = true) :
    signed q i = -(-(unit*unit) / signed x i) := by
  simp only [upRecipOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hx,hq⟩,he⟩,hs⟩ := h
  have hl (j : Nat) (hj : j ≤ i) : lane (ones n) j ≤ lane (natural n q) j := by
    have hj' := Nat.lt_of_le_of_lt hj hi
    obtain ⟨ha,hb⟩ := natural_signed hj' hq
    rw [lane_ones hj']
    omega
  have hh := lane_quotient hi he
  rw [lane_shift hi (by decide +kernel),lane_sub hl hs,lane_ones hi] at hh
  have hm := hl i (Nat.le_refl _)
  rw [lane_ones hi] at hm
  have hz := natural_signed hi hx
  rw [← (natural_signed hi hq).1,← hz.1]
  have hv : 0 < lane (natural n x) i := by omega
  have ht := Slope.ceilD_cast (scale*scale) (lane (natural n x) i) hv
  change _ = -(-((scale*scale:Nat):Int) / (lane (natural n x) i:Int))
  rw [← ht]
  change (lane (natural n q) i:Int) = (((scale*scale-1)/lane (natural n x) i + 1 : Nat):Int)
  omega

structure Number where
  bits : Nat
  ok : Bool

namespace Number
def get (v : Number) (i : Nat) := signed v.bits i
def Models (n : Nat) (v : Number) (f : Nat → Int) := v.ok = true → ∀ i < n, v.get i = f i

def lit (n : Nat) (x : Int) : Number := ⟨valAt n x,constOK x⟩
def add (n : Nat) (x y : Number) : Number :=
  ⟨plus n x.bits y.bits,x.ok && y.ok && plusOK n x.bits y.bits⟩
def sub (n : Nat) (x y : Number) : Number :=
  ⟨minus n x.bits y.bits,x.ok && y.ok && minusOK n x.bits y.bits⟩
def mul (n : Nat) (x y : Number) : Number :=
  ⟨productAt n x.bits y.bits,x.ok && y.ok && productOK n x.bits y.bits⟩
def neg (n : Nat) (x : Number) : Number := ⟨flip n x.bits,x.ok && flipOK n x.bits⟩
def lo (n : Nat) (x y : Number) : Number :=
  ⟨pick n x.bits y.bits x.bits y.bits,x.ok && y.ok && pickOK n x.bits y.bits y.bits⟩
def hi (n : Nat) (x y : Number) : Number :=
  ⟨pick n x.bits y.bits y.bits x.bits,x.ok && y.ok && pickOK n x.bits y.bits x.bits⟩

variable {n : Nat} {a b : Number} {f g : Nat → Int}
theorem self (n : Nat) (a : Number) : Models n a a.get := fun _ _ _ => rfl
theorem literal (n : Nat) (x : Int) : Models n (lit n x) (fun _ => x) :=
  fun h _ hi => valAt_get hi h
theorem Models.add (h : Models n a f) (k : Models n b g) :
    Models n (add n a b) (fun i => f i + g i) := by
  intro H i hI
  simp only [Number.add,Bool.and_eq_true] at H
  dsimp only
  rw [← h H.1.1 i hI, ← k H.1.2 i hI]
  exact signed_plus hI H.2
theorem Models.sub (h : Models n a f) (k : Models n b g) :
    Models n (sub n a b) (fun i => f i - g i) := by
  intro H i hI
  simp only [Number.sub,Bool.and_eq_true] at H
  dsimp only
  rw [← h H.1.1 i hI, ← k H.1.2 i hI]
  exact signed_minus hI H.2
theorem Models.mul (h : Models n a f) (k : Models n b g) :
    Models n (mul n a b) (fun i => f i * g i / unit) := by
  intro H i hI
  simp only [Number.mul,Bool.and_eq_true] at H
  dsimp only
  rw [← h H.1.1 i hI, ← k H.1.2 i hI]
  exact productAt_correct hI H.2
theorem Models.neg (h : Models n a f) :
    Models n (neg n a) (fun i => -f i) := by
  intro H i hI
  simp only [Number.neg,Bool.and_eq_true] at H
  dsimp only
  rw [← h H.1 i hI]
  exact signed_flip hI H.2
theorem Models.lo (h : Models n a f) (k : Models n b g) :
    Models n (lo n a b) (fun i => min (f i) (g i)) := by
  intro H i hI
  simp only [Number.lo,Bool.and_eq_true] at H
  dsimp only
  rw [← h H.1.1 i hI, ← k H.1.2 i hI]
  simp only [get,Number.lo,signed,pick_lane hI H.2]
  split <;> omega
theorem Models.hi (h : Models n a f) (k : Models n b g) :
    Models n (hi n a b) (fun i => max (f i) (g i)) := by
  intro H i hI
  simp only [Number.hi,Bool.and_eq_true] at H
  dsimp only
  rw [← h H.1.1 i hI, ← k H.1.2 i hI]
  simp only [get,Number.hi,signed,pick_lane hI H.2]
  split <;> omega

def test (n : Nat) (a b : Number) : Bool := a.ok && b.ok && leVec n a.bits b.bits

theorem Models.test (h : Models n a f) (k : Models n b g) (ht : test n a b = true) :
    ∀ i < n, f i ≤ g i := by
  simp only [Number.test,Bool.and_eq_true] at ht
  intro i hI
  rw [← h ht.1.1 i hI,← k ht.1.2 i hI]
  exact Int.sub_le_sub (Int.ofNat_le.mpr (lane_le hI ht.2)) (Int.le_refl _)

end Number
end FreeOrder.FullInfo.Packed
