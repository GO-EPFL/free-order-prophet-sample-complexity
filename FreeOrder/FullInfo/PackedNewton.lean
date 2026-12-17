import FreeOrder.FullInfo.PackedLinear

/-! Exactness of the fixed-length integer Newton iteration. A floor
square-root witness can therefore replace all ten divisions. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.Large

namespace Newton

variable {y s t d : Int}

def Floor (y s : Int) := 0 ≤ s ∧ s*s ≤ y ∧ y < (s+1)*(s+1)

theorem lower (hf : Floor y s) (ht : s < t) : s ≤ (t+y/t)/2 := by
  obtain ⟨hs,hy,_⟩ := hf
  have hp : 0 < t := by omega
  have h : (2*s-t)*t ≤ s*s := by
    have hm := Int.mul_nonneg (show 0 ≤ t-s by omega) (show 0 ≤ t-s by omega)
    grind
  have he := (Int.le_ediv_iff_mul_le hp).mpr (Int.le_trans h hy)
  omega

theorem decrease (hf : Floor y s) (ht : s < t) : (t+y/t)/2 < t := by
  obtain ⟨hs,_,hy⟩ := hf
  have hp : 0 < t := by omega
  have he := (Int.ediv_lt_iff_lt_mul hp).mpr
    (Int.lt_of_lt_of_le hy (Int.mul_le_mul ht ht (by omega) (Int.le_of_lt hp)))
  omega

theorem fixed (hf : Floor y s) (n : Nat) : newton y s n = s := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [newton,if_pos]
    by_cases h : 0 < s
    · have h' := (Int.le_ediv_iff_mul_le h).mpr hf.2.1
      omega
    · have hz : s = 0 := by have := hf.1; omega
      rw [hz,Int.ediv_zero]
      decide

theorem upper (hf : Floor y s) (ht : s < t) :
    2*t*((t+y/t)/2-(s+1)) ≤ (t-(s+1))*(t-(s+1)) := by
  have hp : 0 < t := by have := hf.1; omega
  have ha := Int.ediv_mul_le y (by omega : t ≠ 0)
  have hb := Int.mul_le_mul_of_nonneg_left
    (show 2*((t+y/t)/2) ≤ t+y/t by omega) (Int.le_of_lt hp)
  have hc := hf.2.2
  grind

theorem step (hf : Floor y s) (ht : s < t) (hd : 0 < d)
    (he : d*(t-(s+1)) ≤ s+1) :
    2*d*d*((t+y/t)/2-(s+1)) ≤ s+1 := by
  have hp : 0 < t := by have := hf.1; omega
  have hd' := Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd)
  have ha := Int.mul_le_mul_of_nonneg_left (upper hf ht) hd'
  have he' := Int.mul_nonneg (Int.le_of_lt hd) (show 0 ≤ t-(s+1) by omega)
  have hb := Int.mul_le_mul he he he' (by omega)
  have hc := Int.mul_le_mul_of_nonneg_right (show s+1 ≤ t from ht) (show 0 ≤ s+1 by omega)
  apply Int.le_of_mul_le_mul_left _ hp
  grind

theorem done (hf : Floor y s) (ht : s ≤ t) (hu : t ≤ s+1) (n : Nat) :
    newton y t (n+1) = s := by
  by_cases h : s = t
  · rw [← h,fixed hf]
  have h : s < t := by omega
  rw [newton,if_neg (Int.not_le.mpr (decrease hf h))]
  have he : (t+y/t)/2 = s := by have := lower hf h; have := decrease hf h; omega
  rw [he,fixed hf]

theorem strengthen {k : Nat} (hf : Floor y s) (ht : s ≤ t) (hd : 0 < d)
    (he : d*(t-(s+1)) ≤ s+1)
    (hcomplete : ∀ u : Int, s ≤ u → 2*d*d*(u-(s+1)) ≤ s+1 → newton y u k = s) :
    newton y t (k+1) = s := by
  by_cases h : s = t
  · rw [← h,fixed hf]
  have hl : s < t := by omega
  rw [newton,if_neg (Int.not_le.mpr (decrease hf hl))]
  exact hcomplete _ (lower hf hl) (step hf hl hd he)

theorem finalStep (hf : Floor y s) (ht : s ≤ t) (hd : s+1 < d)
    (he : d*(t-(s+1)) ≤ s+1) (n : Nat) : newton y t (n+1) = s := by
  have h : t ≤ s+1 := by
    by_cases h : t ≤ s+1
    · exact h
    have hb := Int.mul_le_mul_of_nonneg_left (show 1 ≤ t-(s+1) by omega)
      (show 0 ≤ d by have := hf.1;omega)
    rw [Int.mul_one] at hb
    omega
  exact done hf ht h n

theorem converge (hf : Floor y s) (ht : s ≤ t) (he : t ≤ 2*(s+1))
    (hs : s < 2^60) : newton y t 10 = s := by
  have h : 1*(t-(s+1)) ≤ s+1 := by omega
  apply strengthen hf ht (by decide) h
  iterate 5
    intro u hu he'
    apply strengthen hf hu (by decide +kernel) he'
  intro u hu he'
  apply finalStep hf hu _ he'
  exact Int.lt_of_le_of_lt hs (by decide +kernel)

theorem startBounds (hf : Floor y s) :
    s ≤ (1:Int) <<< (y.toNat.log2/2+1) ∧
    (1:Int) <<< (y.toNat.log2/2+1) ≤ 2*(s+1) := by
  obtain ⟨hs,hl,hu⟩ := hf
  have hy := Int.le_trans (Int.mul_nonneg hs hs) hl
  let d := y.toNat.log2/2
  let a := (2:Int)^d
  have ha : 0 < a := Int.pow_pos (by decide)
  have he : (1:Int) <<< (y.toNat.log2/2+1) = 2*a := by
    rw [Int.shiftLeft_eq,Int.one_mul,Int.pow_succ,Int.mul_comm]
  have he' : 2*a*(2*a) = ((2^((d+1)+(d+1)) : Nat):Int) := by
    rw [Int.natCast_pow,Int.pow_add,Int.pow_succ]
    unfold a
    grind
  rw [he]
  constructor
  · have hdu : y.toNat.log2+1 ≤ (d+1)+(d+1) := by unfold d;omega
    have hb := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=y.toNat))
      (Nat.pow_le_pow_right (by decide : 0 < 2) hdu)
    have hm : y < 2*a*(2*a) := by rw [he']; omega
    by_cases h : s ≤ 2*a
    · exact h
    have hh := Int.mul_le_mul (show 2*a ≤ s by omega) (show 2*a ≤ s by omega)
      (show 0 ≤ 2*a by omega) hs
    omega
  · by_cases hz : y.toNat = 0
    · have hd : d = 0 := by rw [show d = y.toNat.log2/2 from rfl,hz];rfl
      unfold a
      rw [hd,Int.pow_zero]
      omega
    have hd : d+d ≤ y.toNat.log2 := by unfold d;omega
    have hb := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hd) (Nat.log2_self_le hz)
    have hh : a*a ≤ y := by
      have he'' : a*a = ((2^(d+d):Nat):Int) := by
        rw [Int.natCast_pow,Int.pow_add]
        rfl
      rw [he'']
      omega
    by_cases h : a ≤ s+1
    · omega
    have h' := Int.mul_le_mul (show s+1 ≤ a by omega) (show s+1 ≤ a by omega)
      (show 0 ≤ s+1 by omega) (Int.le_of_lt ha)
    omega

theorem root_exact {z : Int} (hf : Floor (z*unit) s) (hs : s < 2^60) :
    root z = s+1 := by
  have hb := startBounds hf
  have h := converge hf hb.1 hb.2 hs
  simp only [root,h,Bool.and_eq_true,decide_eq_true_eq]
  rw [if_pos]
  exact ⟨by have := hf.1; omega, Int.le_of_lt hf.2.2⟩

/-- A floor witness is nonnegative and the two tests bracket the
unrounded radicand. Comparing the rounded squares is sufficient because
the input is itself an integer number of units. -/
def checked (n : Nat) (v x : Number) :=
  let one := Number.lit n 1
  let y := Number.add n x one
  x.ok && Number.test n (Number.lit n 0) x && bounded n 60 x.bits &&
    Number.test n (Interval.upperMul n x x) v &&
    Number.test n (Number.add n v one) (Interval.upperMul n y y)

def guardCheck (q : Bool) (a : Number) : Number := ⟨a.bits,a.ok && q⟩

theorem guardCheck_correct {n : Nat} {q : Bool} {a : Number} {f : Nat → Int}
    (h : q = true → Number.Models n a f) : Number.Models n (guardCheck q a) f :=
  fun H => h (Bool.and_eq_true_iff.mp H).2 (Bool.and_eq_true_iff.mp H).1

def value (n : Nat) (v s : Number) : Number :=
  let t := Number.add n s (Number.lit n 1)
  guardCheck (checked n v s) t

theorem ceilMul {n : Nat} {v : Number} {f : Nat → Int} (hv : Number.Models n v f) :
    Number.Models n (Interval.upperMul n v v) (fun i => -(-(f i*f i)/unit)) := by
  intro H i hi
  refine ((hv.neg.mul hv).neg H i hi).trans ?_
  dsimp only
  rw [Int.neg_mul]

theorem witness {z s : Int} (hx : 0 ≤ s) (hs : s < 2^60)
    (hl : -(-(s*s)/unit) ≤ z) (hu : z+1 ≤ -(-((s+1)*(s+1))/unit)) :
    s+1 = root z := by
  refine (root_exact ?_ hs).symm
  exact ⟨hx,by unfold unit at *;omega,by unfold unit at *;omega⟩

theorem value_aux {n : Nat} {v w : Number} {f g : Nat → Int}
    (hv : Number.Models n v f) (hw : Number.Models n w g)
    (ht : (Number.add n w (Number.lit n 1)).ok = true)
    (hc : w.ok = true)
    (h1 : Number.test n (Number.lit n 0) w = true)
    (h2 : bounded n 60 w.bits = true)
    (h3 : Number.test n (Interval.upperMul n w w) v = true)
    (h4 : Number.test n (Number.add n v (Number.lit n 1))
      (Interval.upperMul n (Number.add n w (Number.lit n 1)) (Number.add n w (Number.lit n 1))) = true)
    (i : Nat) (hi : i < n) :
    (Number.add n w (Number.lit n 1)).get i = root (f i) := by
  have one := Number.literal n 1
  have hx := (Number.literal n 0).test hw h1 i hi
  have hs : g i < 2^60 := by
    have hb := lane_bounded hi (by decide +kernel) h2
    rw [← hw hc i hi]
    unfold Number.get signed offset
    omega
  have hl := (ceilMul hw).test hv h3 i hi
  have hu := (hv.add one).test (ceilMul (hw.add one)) h4 i hi
  exact (hw.add one ht i hi).trans (witness hx hs hl hu)

theorem value_correct {n : Nat} {v : Number} {f : Nat → Int}
    (hv : Number.Models n v f) (s : Number) :
    Number.Models n (value n v s) (fun i => root (f i)) := by
  refine guardCheck_correct ?_
  intro hc ht i hi
  simp only [checked,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hw,h1⟩,h2⟩,h3⟩,h4⟩ := hc
  exact value_aux hv (Number.self n s) ht hw h1 h2 h3 h4 i hi

end Newton
end FreeOrder.FullInfo.Packed
