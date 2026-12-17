import FreeOrder.Certificate.PreCap

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

variable {σ J z : K}

def cutoffT (a : K) := (24/1000)/a

def remainder (p : Clock K) (s : State K) :=
  if s.r ≤ cutoffT s.a then 0 else s.r*(p.v s.r)^2/s.a*(2+9*s.r)

theorem remainderNN (hs : Reach p s) : 0 ≤ remainder p s := by
  have hr := hs.rp
  have ha := hs.ap
  unfold remainder
  split <;> positivity

theorem postDeriv (hr : Rank p s) (hj : j.pre = false) (hz : 0 ≤ z) :
    (fixed p s j).prime p s j z ≤ s.w p*((150/1000)*(p.v s.r/s.a)) := by
  have hρ : s.rho p j = 1 := by
    rw [State.rho,hr.post hj,div_self hr.wp.ne']
  have hv := hr.vp
  have ha := hr.ap
  have h₀ : (fixed p s j).D0 p s j = 150/1000*(p.v s.r/s.a) := by
    simp only [Data.D0,fixed,State.Y,preFactor,hj,Bool.false_eq_true,if_false,hr.ratio]
    ring
  have h₁ : (fixed p s j).D1 p s j = -(75/1000)*(p.v s.r/s.a) := by
    simp only [Data.D1,fixed,State.Y,hj,Bool.false_eq_true,if_false,hr.ratio,hρ]
    ring
  rw [hr.prime,h₀,h₁]
  exact mul_le_mul_of_nonneg_left (add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))) hr.hp.le)) hr.wp.le

theorem postSmall (hs : Reach p s) (hp : Smooth p log) (hm : Cap j s)
    (ha : Alive p j s σ) (hj : j.pre = false) (hJ : 0 ≤ J)
    (hw : s.a ≤ 1/500) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    flow p log s j σ J z ≤ (fixed p s j).bound p s j z + remainder p s := by
  have hr := hs.rank hp
  have hv := hr.vp
  have hh := hr.ap
  have hw₁ := hr.wp
  have h₀ := hs.rate hm hp ha hJ hz hz'
  rw [budgetD,loss,hj,if_neg (by decide : ¬false = true),if_neg (by decide : ¬false = true)] at h₀
  have h₁ := postDeriv hr hj hz
  have h₂ := mul_le_mul_of_nonneg_left (hs.slope hp).2.1 hw₁.le
  have h₃ : s.w p*(p.v s.r*(2+9*s.r)-225/1000*(p.v s.r/s.a)) ≤ remainder p s := by
    unfold remainder
    split
    · rename_i ht
      have ht' := (le_div_iff₀ hh).mp ht
      apply mul_nonpos_of_nonneg_of_nonpos hw₁.le
      apply sub_nonpos.mpr
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hh).mpr
      linarith only [mul_le_mul_of_nonneg_left hw hv.le,mul_le_mul_of_nonneg_left ht' hv.le,hv]
    · have h₄ : s.w p ≤ s.r*p.v s.r/s.a := by
        apply (le_div_iff₀ hh).mpr
        rw [State.w]
        have hc : s.a*s.k ≤ s.r := hs.cap
        linarith only [mul_le_mul_of_nonneg_left hc hv.le]
      have h₅ := hs.rp
      calc
        _ ≤ s.w p*(p.v s.r*(2+9*s.r)) := mul_le_mul_of_nonneg_left
          (sub_le_self _ (by positivity)) hw₁.le
        _ ≤ (s.r*p.v s.r/s.a)*(p.v s.r*(2+9*s.r)) :=
          mul_le_mul_of_nonneg_right h₄ (by positivity)
        _ = _ := by ring
  rw [Data.bound,preFactor,hj,if_neg (by decide : ¬false = true)]
  change (flow _ _ _ _ _ _ _) ≤ (0*_ * _-(1570/1000)*_ * _-_) + _
  linarith only [h₀,h₁,h₂,h₃,mul_pos hw₁ hv]

theorem uniformSmall (ok : accepted makeTable = true) (hs : Reach p s) (hp : Smooth p log)
    (hm : Cap j s) (ha : Alive p j s σ) (hJ : 0 ≤ J) (hw : s.a ≤ 1/500)
    (hi : j.pre = true → SmallInputs p log s) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    flow p log s j σ J z ≤ (fixed p s j).bound p s j z + remainder p s := by
  cases hj : j.pre with
  | true => exact ((preSmall ok hs hp hm ha hj hJ hw (hi hj)).all
      (hs.rank hp) hz hz').trans (le_add_of_nonneg_right (remainderNN hs))
  | false => exact postSmall hs hp hm ha hj hJ hw hz hz'

end Cert.Large
