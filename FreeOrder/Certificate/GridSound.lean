import FreeOrder.Certificate.GridI
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace Cert

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def val (i : Int) : K := (i : K)/(unit : K)

theorem posUnit : (0 : K) < (unit : K) := by norm_num [unit]

theorem val_mono {a b : Int} (h : a ≤ b) : (val a : K) ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) posUnit.le

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem val_zero : (val 0 : K) = 0 := by simp [val]
@[simp] theorem val_unit : (val unit : K) = 1 := div_self posUnit.ne'
@[simp] theorem val_times (a : Int) : (val (a*unit) : K) = a := by
  unfold val
  rw [Int.cast_mul,mul_div_cancel_right₀ _ (posUnit (K:=K)).ne']

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem val_neg (a : Int) : (val (-a) : K) = -val a := by simp [val, neg_div]
omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem val_add (a b : Int) : (val (a+b) : K) = val a + val b := by
  simp [val, add_div]
omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem val_sub (a b : Int) : (val (a-b) : K) = val a - val b := by
  simp [val, sub_div]

theorem floorBound (a : Int) {b : Int} (hb : 0 < b) :
    ((a/b : Int) : K) ≤ (a:K)/(b:K) := by
  have hb' : (0:K) < b := by exact_mod_cast hb
  apply (le_div_iff₀ hb').mpr
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem ceilingBound (a : Int) {b : Int} (hb : 0 < b) :
    (a:K)/(b:K) ≤ ((-(-a/b) : Int) : K) := by
  simpa only [Int.cast_neg, neg_div, neg_neg] using
    (neg_le_neg (floorBound (K:=K) (-a) hb))

def B.Holds (a : B) (x : K) : Prop := val a.lo ≤ x ∧ x ≤ val a.hi

namespace B
variable {a b : B} {x y : K}

omit [IsStrictOrderedRing K] in
theorem point (i : Int) : (pt i).Holds (val i : K) := ⟨le_rfl, le_rfl⟩

theorem integer (i : Int) : (C i).Holds (i : K) := by
  unfold C
  simpa using point (K:=K) (i*unit)

theorem rational (n : Int) {d : Int} (hd : 0 < d) :
    (rat n d).Holds ((n:K)/d) := by
  have h₁ := div_le_div_of_nonneg_right (floorBound (K:=K) (n*unit) hd) posUnit.le
  have h₂ := div_le_div_of_nonneg_right (ceilingBound (K:=K) (n*unit) hd) posUnit.le
  have eqn : ((↑(n*unit):K) / d) / unit = (n:K) / d := by
    rw [Int.cast_mul, mul_div_right_comm, mul_div_cancel_right₀ _ posUnit.ne']
  rw [eqn] at h₁ h₂
  unfold Holds rat val
  simp only [neg_mul]
  exact ⟨h₁,h₂⟩

theorem Holds.neg (ha : a.Holds x) : (-a).Holds (-x) := by
  change val (-a.hi) ≤ -x ∧ -x ≤ val (-a.lo)
  simpa only [val_neg] using And.intro (neg_le_neg ha.2) (neg_le_neg ha.1)

theorem Holds.add (ha : a.Holds x) (hb : b.Holds y) : (a+b).Holds (x+y) := by
  change val (a.lo+b.lo) ≤ x+y ∧ x+y ≤ val (a.hi+b.hi)
  simpa only [val_add] using And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

theorem Holds.sub (ha : a.Holds x) (hb : b.Holds y) : (a-b).Holds (x-y) := by
  change val (a.lo-b.hi) ≤ x-y ∧ x-y ≤ val (a.hi-b.lo)
  simpa only [val_sub] using And.intro (sub_le_sub ha.1 hb.2) (sub_le_sub ha.2 hb.1)

theorem productCell {l u i j : Int} (hl : l ≤ i*j) (hu : i*j ≤ u) :
    (⟨l/unit, -(-u/unit)⟩ : B).Holds ((val i : K)*val j) := by
  have hd : 0 < unit := by decide
  have h₁ := (floorBound (K:=K) l hd).trans
    (div_le_div_of_nonneg_right (show (l:K) ≤ ↑(i*j) from by exact_mod_cast hl)
      posUnit.le)
  have h₂ := (div_le_div_of_nonneg_right (show (↑(i*j):K) ≤ u from by exact_mod_cast hu)
    posUnit.le).trans (ceilingBound u hd)
  have he : ((val i:K)*val j) = ((↑(i*j):K)/unit)/unit := by
    rw [Int.cast_mul]
    unfold val
    ring
  rw [he]
  exact ⟨div_le_div_of_nonneg_right h₁ posUnit.le,
    div_le_div_of_nonneg_right h₂ posUnit.le⟩

theorem sides {u v : K} (hl : u ≤ x) (hu : x ≤ v)
    (h₁ : a.Holds (u*y)) (h₂ : a.Holds (v*y)) : a.Holds (x*y) := by
  rcases le_total 0 y with hp|hn
  · exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_right hl hp),
      (mul_le_mul_of_nonneg_right hu hp).trans h₂.2⟩
  · exact ⟨h₂.1.trans (mul_le_mul_of_nonpos_right hu hn),
      (mul_le_mul_of_nonpos_right hl hn).trans h₁.2⟩

theorem Holds.mul (ha : a.Holds x) (hb : b.Holds y) : (a*b).Holds (x*y) := by
  apply sides ha.1 ha.2
  · rw [mul_comm]
    apply sides hb.1 hb.2
    · rw [mul_comm]
      exact productCell ((min_le_left _ _).trans (min_le_left _ _))
        ((le_max_left _ _).trans (le_max_left _ _))
    · rw [mul_comm]
      exact productCell ((min_le_left _ _).trans (min_le_right _ _))
        ((le_max_right _ _).trans (le_max_left _ _))
  · rw [mul_comm]
    apply sides hb.1 hb.2
    · rw [mul_comm]
      exact productCell ((min_le_right _ _).trans (min_le_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [mul_comm]
      exact productCell ((min_le_right _ _).trans (min_le_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))


omit [IsStrictOrderedRing K] in
theorem Holds.meet (ha : a.Holds x) (hb : b.Holds x) : (a.meet b).Holds x := by
  change val (max a.lo b.lo) ≤ x ∧ x ≤ val (min a.hi b.hi)
  constructor
  · rcases le_total a.lo b.lo with h|h
    · rw [max_eq_right h]; exact hb.1
    · rw [max_eq_left h]; exact ha.1
  · rcases le_total a.hi b.hi with h|h
    · rw [min_eq_left h]; exact ha.2
    · rw [min_eq_right h]; exact hb.2

theorem Holds.supB (ha : a.Holds x) (hb : b.Holds y) :
    (a.supB b).Holds (max x y) := by
  change val (max a.lo b.lo) ≤ max x y ∧ max x y ≤ val (max a.hi b.hi)
  constructor
  · rcases le_total a.lo b.lo with h|h
    · rw [max_eq_right h]; exact hb.1.trans (le_max_right _ _)
    · rw [max_eq_left h]; exact ha.1.trans (le_max_left _ _)
  · exact max_le (ha.2.trans (val_mono (le_max_left _ _)))
      (hb.2.trans (val_mono (le_max_right _ _)))

theorem Holds.infB (ha : a.Holds x) (hb : b.Holds y) :
    (a.infB b).Holds (min x y) := by
  change val (min a.lo b.lo) ≤ min x y ∧ min x y ≤ val (min a.hi b.hi)
  constructor
  · exact le_min ((val_mono (min_le_left _ _)).trans ha.1)
      ((val_mono (min_le_right _ _)).trans hb.1)
  · rcases le_total a.hi b.hi with h|h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans ha.2
    · rw [min_eq_right h]; exact (min_le_right _ _).trans hb.2

theorem one : (C 1).Holds (1:K) := by simpa using integer (K:=K) 1
theorem zero : (C 0).Holds (0:K) := by simpa using integer (K:=K) 0

theorem Holds.pos (ha : a.Holds x) : a.pos.Holds (max 0 x) := zero.supB ha

theorem pctBounds (hl : 0 ≤ x) (hu : x ≤ 1) : (⟨0,unit⟩:B).Holds x :=
  ⟨by simpa using hl, by simpa using hu⟩

theorem Holds.pct (ha : a.Holds x) (hl : 0 ≤ x) (hu : x ≤ 1) :
    a.pct.Holds x := (pctBounds hl hu).meet ha

theorem Holds.enclosed (ha : a.Holds x) (h : a.enclosed b = true) : b.Holds x := by
  simp only [B.enclosed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(val_mono h.1).trans ha.1, ha.2.trans (val_mono h.2)⟩

omit [IsStrictOrderedRing K] in
theorem Holds.split (ha : a.Holds x) : a.lower.Holds x ∨ a.upper.Holds x := by
  rcases le_total x (val a.mid) with h|h
  · exact Or.inl ⟨ha.1,h⟩
  · exact Or.inr ⟨h,ha.2⟩

theorem positiveVal {i : Int} (hi : 0 < i) : (0 : K) < val i :=
  div_pos (by exact_mod_cast hi) posUnit

theorem Holds.flip (ha : a.Holds x) (h : 0 < a.lo) : a.flip.Holds (1/x) := by
  have hL := positiveVal (K:=K) h
  have hx : 0 < x := hL.trans_le ha.1
  have hR : 0 < a.hi := by
    by_contra! hn
    exact (hx.not_ge (ha.2.trans (by simpa using (val_mono (K:=K) hn))))
  have he (j : Int) (hj : 0 < j) :
      ((↑(unit*unit):K)/j)/unit = 1 / val j := by
    have hd := posUnit (K:=K)
    have hj' : (0:K) < j := by exact_mod_cast hj
    rw [Int.cast_mul]
    unfold val
    field_simp
  have hl := div_le_div_of_nonneg_right (floorBound (K:=K) (unit*unit) hR) posUnit.le
  have hu := div_le_div_of_nonneg_right (ceilingBound (K:=K) (unit*unit) h) posUnit.le
  rw [he a.hi hR] at hl
  rw [he a.lo h] at hu
  exact ⟨hl.trans (one_div_le_one_div_of_le hx ha.2),
    (one_div_le_one_div_of_le hL ha.1).trans hu⟩

theorem Holds.recip (ha : a.Holds x) (h : 1/16 ≤ x) : a.recip.Holds (1/x) := by
  unfold B.recip
  split
  · exact ha.flip (by assumption)
  · have ht := one_div_le_one_div_of_le (by norm_num : (0:K) < 1/16) h
    have hx : 0 < x := lt_of_lt_of_le (by norm_num) h
    change val 0 ≤ 1/x ∧ 1/x ≤ val (16*unit)
    rw [val_zero,val_times]
    constructor
    · positivity
    · norm_num at ht ⊢
      exact ht

theorem Holds.share (ha : a.Holds x) (hb : b.Holds y)
    (hl : 0 ≤ x/y) (hu : x/y ≤ 1) : (a.share b).Holds (x/y) := by
  unfold B.share
  split
  · apply Holds.pct _ hl hu
    simpa only [one_div, div_eq_mul_inv, one_mul] using ha.mul (hb.flip (by assumption))
  · exact pctBounds hl hu

theorem Holds.compare (ha : a.Holds x) (hb : b.Holds y) (h : a.hi ≤ b.lo) :
    x ≤ y := ha.2.trans ((val_mono h).trans hb.1)

theorem Holds.compareLt (ha : a.Holds x) (hb : b.Holds y) (h : a.hi < b.lo) :
    x < y := by
  have hp := positiveVal (K:=K) (sub_pos.mpr h)
  rw [val_sub] at hp
  exact lt_of_le_of_lt ha.2 ((sub_pos.mp hp).trans_le hb.1)

theorem Holds.nonpos (ha : a.Holds x) (h : a.hi ≤ 0) :
    x ≤ 0 := ha.compare zero (by simpa [C, pt] using h)

end B
end Cert
