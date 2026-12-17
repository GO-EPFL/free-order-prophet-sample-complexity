import FreeOrder.Certificate.Ranges
import FreeOrder.Certificate.Domains
import FreeOrder.Certificate.BudgetSound

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Coordinates after restricting rank to 24 and setting k = h/a. -/
structure State (K : Type*) where
  r : K
  a : K
  k : K
  W : K

namespace State
def h (s : State K) := s.a*s.k
def w (s : State K) (p : Clock K) := p.v s.r*s.k
def R (s : State K) := s.r-s.h
def z (s : State K) (p : Clock K) := p.v s.R
def d (s : State K) (p : Clock K) := s.W-s.w p*ell p s.h
def Y (s : State K) (j : Kind) := if j.pre then s.W else 1
def e (s : State K) (j : Kind) := s.Y j/s.k
def b (s : State K) (j : Kind) := if j = .small then s.e j else s.W
end State

structure Admissible (p : Clock K) (s : State K) : Prop where
  rMax : s.r ≤ 24
  aMin : 1/500 ≤ s.a
  aMax : s.a ≤ 1
  kPos : 0 < s.k
  hCap : s.h ≤ s.r
  wNonneg : 0 ≤ s.W
  size : s.a*s.W^2 ≤ 1
  dNonneg : 0 ≤ s.d p
  first : s.W ≤ s.k*(sinc p s.h-p.v s.r)
  second : (s.W+s.w p)^2 ≤ s.k*th p s.h
  left : (p.v s.h)^2 ≤ 1-s.a+(p.v s.r)^2
  right : (s.z p)^2 ≤ s.a+(p.v s.r)^2
  comp : (1-s.z p-s.a*s.d p)^2*(1+s.z p) ≤ (1-s.a)*(1-s.z p)

structure Mode (j : Kind) (s : State K) : Prop where
  small : j = .small → s.k ≤ 1
  long : j ≠ .small → 1 ≤ s.k
  pre : j.pre = true → s.W ≤ 1
  post : j.pre = false → 1 ≤ s.W

variable {p : Clock K} {log : K → K} {s : State K} {j : Kind}

namespace Admissible
theorem ap (hs : Admissible p s) : 0 < s.a :=
  lt_of_lt_of_le (by norm_num) hs.aMin

theorem hp (hs : Admissible p s) : 0 < s.h := mul_pos hs.ap hs.kPos
theorem rp (hs : Admissible p s) : 0 < s.r := hs.hp.trans_le hs.hCap
theorem Rn (hs : Admissible p s) : 0 ≤ s.R := sub_nonneg.mpr hs.hCap
theorem wp (hs : Admissible p s) (hp : Smooth p log) : 0 < s.w p :=
  mul_pos (hp.strict _ hs.rp.le) hs.kPos

theorem eHigh (hs : Admissible p s) (hm : Mode j s) :
    s.e j ≤ sinc p s.h-p.v s.r := by
  apply (div_le_iff₀ hs.kPos).mpr
  rw [mul_comm]
  unfold State.Y
  split
  · exact hs.first
  · rename_i hn
    exact (hm.post (by simpa using hn)).trans hs.first

theorem smallE (hs : Admissible p s) :
    p.v s.r*ell p s.h ≤ s.e .small := by
  apply (le_div_iff₀ hs.kPos).mpr
  change p.v s.r*ell p s.h*s.k ≤ s.W
  have hd := hs.dNonneg
  unfold State.d State.w at hd
  linarith only [hd]

theorem kMax (hs : Admissible p s) : s.k ≤ 12000 := by
  have h : s.a*s.k ≤ 24 := hs.hCap.trans hs.rMax
  linarith only [h,mul_le_mul_of_nonneg_right hs.aMin hs.kPos.le]

theorem WMax (hs : Admissible p s) : s.W ≤ 24 := by
  have h : (1/500)*s.W^2 ≤ 1 := (mul_le_mul_of_nonneg_right hs.aMin
    (sq_nonneg s.W)).trans hs.size
  by_contra! hn
  have hg : (24:K)^2 ≤ s.W^2 := by gcongr
  linarith only [h,hg]

theorem Yunit (hs : Admissible p s) (hm : Mode j s) :
    0 ≤ s.Y j ∧ s.Y j ≤ 1 := by
  unfold State.Y
  split
  · exact ⟨hs.wNonneg,hm.pre (by assumption)⟩
  · exact ⟨zero_le_one,le_rfl⟩

theorem eUnit (hs : Admissible p s) (hm : Mode j s) (hp : Smooth p log) :
    0 ≤ s.e j ∧ s.e j ≤ 1 := by
  have hm₁ := hp.sincDown 0 _ le_rfl hs.hp.le
  have hw : sinc p 0 = 1 := by simp [sinc]
  exact ⟨div_nonneg (hs.Yunit hm).1 hs.kPos.le,
    (hs.eHigh hm).trans ((sub_le_self _ (hp.pos _ hs.rp.le)).trans (hm₁.trans_eq hw))⟩

theorem select (hs : Admissible p s) (hp : Smooth p log) : ∃ j, Mode j s := by
  by_cases h : s.k ≤ 1
  · have hv := hp.sincDown 0 _ le_rfl hs.hp.le
    have h₀ := hp.pos _ hs.rp.le
    have hs₀ : sinc p 0 = 1 := by simp [sinc]
    have h₁ : s.W ≤ s.k := hs.first.trans (mul_le_of_le_one_right hs.kPos.le
      ((sub_le_self _ h₀).trans (hv.trans_eq hs₀)))
    exact ⟨.small,fun _ => h,fun hn => False.elim (hn rfl),fun _ => h₁.trans h,
      fun hx => by contradiction⟩
  rcases le_total s.W 1 with hu|hu
  · exact ⟨.long,fun h' => by contradiction,fun _ => le_of_not_ge h,fun _ => hu,
      fun h' => by contradiction⟩
  · exact ⟨.post,fun h' => by contradiction,fun _ => le_of_not_ge h,
      fun h' => by contradiction,fun _ => hu⟩
end Admissible

structure Within (j : Kind) (b : Cube) (s : State K) : Prop where
  r : b.r.Holds s.r
  a : b.a.Holds s.a
  k : b.k.Holds s.k
  u : b.b.Holds (s.b j)
  rank : Interior b.r
  aPos : 0 < b.a.lo
  kPos : j ≠ .small → 0 < b.k.lo

theorem slabPos {f : Panel} (hf : f.valid = true) : 0 < f.slab.lo := by
  simp only [Panel.valid,Bool.and_eq_true,decide_eq_true_eq] at hf
  change 0 < f.low*1099511627776/1000
  omega

theorem startSound (hp : Smooth p log) (hs : Admissible p s) (hm : Mode j s)
    {f : Panel} (hf : f.valid = true)
    (hl : (f.low:K)/1000 ≤ s.a) (hu : s.a ≤ (f.high:K)/1000) :
    Within j (start f j) s := by
  have hl' : (B.rat f.low 1000).Holds ((f.low:K)/1000) := by
    simpa using rational (K:=K) f.low (d:=1000) (by decide)
  have hu' : (B.rat f.high 1000).Holds ((f.high:K)/1000) := by
    simpa using rational (K:=K) f.high (d:=1000) (by decide)
  refine ⟨?_,⟨hl'.1.trans hl,hu.trans hu'.2⟩,?_,?_,⟨le_rfl,le_rfl⟩,slabPos hf,?_⟩
  · change val 0 ≤ s.r ∧ s.r ≤ val (24*unit)
    rw [val_zero,val_times,Int.cast_ofNat]
    exact ⟨hs.rp.le,hs.rMax⟩
  · simp only [start]
    split
    · exact pctBounds hs.kPos.le (hm.small (by assumption))
    · rename_i hn
      change val unit ≤ s.k ∧ s.k ≤ val (12000*unit)
      rw [val_unit,val_times,Int.cast_ofNat]
      exact ⟨hm.long hn,hs.kMax⟩
  · cases j
    · exact pctBounds (hs.eUnit hm hp).1 (hs.eUnit hm hp).2
    · exact pctBounds hs.wNonneg (hm.pre rfl)
    · change val unit ≤ s.W ∧ s.W ≤ val (24*unit)
      rw [val_unit,val_times,Int.cast_ofNat]
      exact ⟨hm.post rfl,hs.WMax⟩
  · intro hn
    simp only [start,if_neg hn]
    exact (by decide : 0 < unit)
end Cert.Large
