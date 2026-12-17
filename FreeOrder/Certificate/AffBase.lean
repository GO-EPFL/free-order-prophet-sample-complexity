import FreeOrder.Certificate.PolynomialI
import FreeOrder.Certificate.GridSound

namespace Cert

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem absVal (n : Int) : (val (mag n):K) = |val n| := by
  unfold mag
  split
  · rename_i hn
    have hneg : val n ≤ (0:K) := by simpa using val_mono (K:=K) hn.le
    rw [val_neg, abs_of_nonpos hneg]
  · rename_i hn
    have hpos : (0:K) ≤ val n := by simpa using val_mono (K:=K) (le_of_not_gt hn)
    rw [abs_of_nonneg hpos]

def sqScale (n : Int) : K := ((n:K)/unit)/unit

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sqScale_mul (m n : Int) : (sqScale (m*n):K) = val m * val n := by
  simp only [sqScale,val,Int.cast_mul]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sqScale_add (m n : Int) : (sqScale (m+n):K) = sqScale m + sqScale n := by
  simp only [sqScale,Int.cast_add,add_div]

theorem roundHigh (n : Int) : (sqScale n:K) ≤ val (-(-n/unit)) :=
  div_le_div_of_nonneg_right (ceilingBound (K:=K) n (by decide : 0 < unit)) posUnit.le

theorem roundLow (n : Int) : (val (n/unit):K) ≤ sqScale n :=
  div_le_div_of_nonneg_right (floorBound (K:=K) n (by decide : 0 < unit)) posUnit.le

theorem roundBound (n : Int) : |sqScale n - (val (n/unit):K)| ≤ val 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (roundLow n)),sub_le_iff_le_add',← val_add]
  have hn : -(-n/unit) ≤ n/unit+1 := by
    have hd : 0 < unit := by decide
    have h := (Int.ediv_le_iff_le_mul hd).mp (le_refl (n/unit))
    rw [neg_le]
    apply (Int.le_ediv_iff_mul_le hd).mpr
    rw [neg_mul,add_mul,one_mul]
    exact neg_le_neg h.le
  exact (roundHigh n).trans (val_mono hn)

theorem roundProduct (m n : Int) :
    |val m * val n - (val (m*n/unit):K)| ≤ val 1 := by
  rw [← sqScale_mul]
  exact roundBound _

theorem roundPair (a b c d : Int) :
    |val a*val b+val c*val d - (val ((a*b+c*d)/unit):K)| ≤ val 1 := by
  rw [← sqScale_mul,← sqScale_mul,← sqScale_add]
  exact roundBound _

theorem val_five : (val 5:K) = 5*val 1 := by
  norm_num [val]
  ring

theorem B.Holds.hullL {a b : B} {x : K} (ha : a.Holds x) : (a.hull b).Holds x :=
  ⟨(val_mono (min_le_left _ _)).trans ha.1,ha.2.trans (val_mono (le_max_left _ _))⟩

theorem B.Holds.hullR {a b : B} {x : K} (hb : b.Holds x) : (a.hull b).Holds x :=
  ⟨(val_mono (min_le_right _ _)).trans hb.1,hb.2.trans (val_mono (le_max_right _ _))⟩

theorem B.Holds.notEmpty {a : B} {x : K} (ha : a.Holds x) : a.empty = false := by
  simp only [B.empty,decide_eq_false_iff_not]
  exact fun h => (lt_irrefl _ (ha.compareLt ha h))

theorem B.Holds.sec {a : B} {x : K} (ha : a.Holds x) : a.sec.Holds (x*x) := by
  simpa only [B.sec,max_eq_right (mul_self_nonneg x)] using (ha.mul ha).pos

theorem B.Holds.midH {a : B} {x : K} (ha : a.Holds x) : a.Holds (val a.mid : K) := by
  have h : a.lo ≤ a.hi := by
    by_contra! hh
    exact lt_irrefl x (ha.compareLt ha hh)
  exact ⟨val_mono (by unfold mid; omega),val_mono (by unfold mid; omega)⟩

theorem B.Holds.err {a : B} {x : K} (ha : a.Holds x) :
    |x-val a.mid| ≤ val a.radius := by
  have h₁ : (val (a.mid-a.lo):K) ≤ val a.radius := val_mono (le_max_left _ _)
  have h₂ : (val (a.hi-a.mid):K) ≤ val a.radius := val_mono (le_max_right _ _)
  rw [val_sub] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁,ha.1],by linarith only [h₂,ha.2]⟩

structure Inside (t : Four K) : Prop where
  x : |t.x| ≤ 1
  y : |t.y| ≤ 1
  h : |t.h| ≤ 1
  l : |t.l| ≤ 1

namespace A
variable {t : Four K} {a b : A} {x y : K}

def lin (a : A) (t : Four K) : K :=
  val a.x*t.x+val a.y*t.y+val a.z*t.h+val a.u*t.l

def At (t : Four K) (a : A) (x : K) : Prop := |x-(val a.c+a.lin t)| ≤ val a.e

theorem absLine (h : Inside t) (a : A) :
    |a.lin t| ≤ |val a.x|+|val a.y|+|val a.z|+|val a.u| := by
  have hh (x z : K) (hz : |z| ≤ 1) : |x*z| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hh _ _ h.x) (hh _ _ h.y)))
      (hh _ _ h.h))) (hh _ _ h.l))

theorem At.close (ha : At t a x) (h : Inside t) : |x-val a.c| ≤ val a.rad := by
  rw [show x-val a.c = a.lin t+(x-(val a.c+a.lin t)) by ring]
  simp only [rad,val_add,absVal]
  exact (abs_add_le _ _).trans (add_le_add (absLine h a) ha)

theorem At.box (ha : At t a x) (h : Inside t) : a.box.Holds x := by
  have hz := abs_le.mp (ha.close h)
  unfold A.box B.Holds
  simp only [val_add,val_sub]
  constructor <;> linarith only [hz.1,hz.2]

theorem At.errNonneg (ha : At t a x) : (0:K) ≤ val a.e := (abs_nonneg _).trans ha

theorem scalarAt (n : Int) : At t (scalar n) (val n) := by simp [At,scalar,lin]
theorem constAt (n : Int) : At t (C n) (n:K) := by simpa [C] using scalarAt (t:=t) (K:=K) (n*unit)
theorem one : At t (C 1) (1:K) := by simpa using constAt (t:=t) (K:=K) 1
theorem zero : At t (C 0) (0:K) := by simpa using constAt (t:=t) (K:=K) 0

theorem ballAt {b : B} (hb : b.Holds x) : At t (ball b) x := by
  simpa only [At,lin,ball,val_zero,zero_mul,add_zero] using hb.err

end A
end Cert
