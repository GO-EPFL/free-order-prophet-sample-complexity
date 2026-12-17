import FreeOrder.Certificate.MassBounds

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

variable {σ J : K}

theorem Reach.alive (hs : Reach p s) (hm : Cap j s) (hp : Smooth p log)
    (ha : Alive p j s σ) : 0 ≤ σ ∧ σ ≤ 1 := by
  have h₁ := hs.ap
  have h₂ := hs.wn
  have hI : 0 ≤ area j s := by
    unfold area
    split
    · positivity
    · rename_i he
      linarith only [hm.post (by simpa using he)]
  have h₃ : 0 ≤ past p s := by
    have h : 0 < 1+p.a := by linarith only [hp.lower]
    exact le_trans (by positivity) ha.base
  have h₄ : 0 ≤ priceF p (F p s.r) := by
    obtain ⟨hf,hf'⟩ := F_unit hp hs.rp.le
    unfold priceF
    linarith only [Hmin hp.toRegular hf hf',hf']
  exact ⟨(hp.pos _ (by positivity)).trans ha.lo,ha.hi.trans (vLe hp.toRegular (by positivity))⟩

theorem Reach.sigmaLow (hs : Reach p s) (hm : Cap j s) (hp : Smooth p log)
    (ha : Alive p j s σ) (hw : s.a ≤ 1/500) (hj : j.pre = true) : 994/1000 ≤ σ := by
  have h₁ := hs.ap
  have h₂ := hs.wn
  have h₃ := hm.pre hj
  obtain ⟨hf,hf'⟩ := F_unit hp hs.rp.le
  have h₄ : 0 ≤ priceF p (F p s.r) := by
    unfold priceF
    linarith only [Hmin hp.toRegular hf hf',hf']
  have h := ha.lo
  rw [area,if_pos hj] at h
  apply le_trans _ h
  apply le_trans _ (hp.Taylor _ (by positivity)).1
  have h₅ : priceF p (F p s.r)+(3/8)*s.W ≤ 3 := by
    have h₆ := (hs.prices hm hp).2.1
    rw [State.tariff,State.Y,if_pos hj,State.head] at h₆
    unfold priceF
    linarith only [h₆]
  have h₇ := mul_le_mul_of_nonneg_right h₅ h₂
  have hb : priceF p (F p s.r)*s.W+3/8*(1/2*s.W*s.W) ≤ 3 := by
    linarith only [h₇,h₃,sq_nonneg s.W]
  linarith only [mul_le_mul_of_nonneg_left hb h₁.le,hw]

def budgetD (p : Clock K) (s : State K) (j : Kind) :=
  D p s+(if j.pre then 3/8*s.w p else 0)

theorem Reach.limitNet (hs : Reach p s) (hm : Cap j s) (hp : Smooth p log)
    (ha : Alive p j s σ) : σ*netFlow p s j ≤ budgetD p s j := by
  obtain ⟨hl,hu⟩ := hs.alive hm hp ha
  have ht := hs.future hm hp
  have hv := (hs.rank hp).vp
  have hw := (hs.rank hp).wp
  have hh := hs.hh
  have he := (hs.slope hp).1
  have hB : 0 ≤ budgetD p s j := by
    unfold budgetD
    split <;> positivity
  have hf : 0 ≤ s.tariff p j*T p s j := mul_nonneg (hs.prices hm hp).1 (ht.1.trans ht.2)
  have hj : 0 ≤ s.tariff p j*s.tariff p j*p.v s.r*s.h :=
    mul_nonneg (mul_nonneg (mul_self_nonneg _) hv.le) hh.le
  have hz : netFlow p s j ≤ budgetD p s j :=
    (sub_le_self _ hf).trans (max_le hB (sub_le_self _ hj))
  simpa only [one_mul] using (mul_le_mul_of_nonneg_left hz hl).trans
    (mul_le_mul_of_nonneg_right hu hB)

theorem Reach.both (hs : Reach p s) (hm : Cap j s) (hp : Smooth p log)
    (ha : Alive p j s σ) (hj : 0 ≤ J) :
    firstRate p log s j σ ≤ budgetD p s j-loss p s j ∧
    secondRate p s j σ J ≤ budgetD p s j-loss p s j := by
  have h := hs.limitNet hm hp ha
  exact ⟨sub_le_sub ((mul_le_mul_of_nonneg_left (sub_le_self _ (le_max_left _ _))
    (hs.alive hm hp ha).1).trans h) le_rfl,
    (sub_le_self _ (hs.saving hm hp hj)).trans (sub_le_sub h le_rfl)⟩

theorem Reach.rate (hs : Reach p s) (hm : Cap j s) (hp : Smooth p log)
    (ha : Alive p j s σ) (hj : 0 ≤ J) {z : K} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    flow p log s j σ J z ≤ s.w p*(budgetD p s j-loss p s j) := by
  obtain ⟨h₀,h₁⟩ := hs.both hm hp ha hj
  apply mul_le_mul_of_nonneg_left _ (hs.rank hp).wp.le
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hz'),
    mul_le_mul_of_nonneg_left h₁ hz]

/-- Includes the tail of the credit as well as the original objective. -/
theorem largeTail (hs : Reach p s) (hm : Cap j s) (hp : Smooth p log)
    (ha : Alive p j s σ) (hj : 0 ≤ J) {z : K} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hw : 1/500 ≤ s.a) (hr : 24 ≤ s.r) {η : K} (he : η ≤ 4) :
    flow p log s j σ J z+η*p.v s.r*s.w p ≤
      (s.r^2*(p.v s.r)^2)*500*(9+(3/8)*500) := by
  have hv := (hs.rank hp).vp
  have h₁ := (hs.rank hp).wp
  have h₂ := hs.rp
  have hc : s.k ≤ s.r*500 := by
    have ht : s.a*s.k ≤ s.r := hs.cap
    linarith only [ht,mul_le_mul_of_nonneg_right hw hs.kp.le]
  have h₃ : s.w p ≤ s.r*p.v s.r*500 := by
    rw [State.w]
    linarith only [mul_le_mul_of_nonneg_left hc hv.le]
  have h₄ := headBound hp.toRegular hr he (F_unit hp hs.rp.le).2
  have h₅ := mul_le_mul_of_nonneg_left h₄ h₂.le
  rw [mul_add,mul_div_cancel₀ _ h₂.ne'] at h₅
  have h₆ : 0 ≤ loss p s j := by
    have ha₀ := hs.ap
    unfold loss
    split <;> positivity
  have h₇ : budgetD p s j-loss p s j+η*p.v s.r ≤ s.r*p.v s.r*(9+(3/8)*500) := by
    have ha₀ := mul_le_mul_of_nonneg_left h₅ hv.le
    unfold budgetD D slope
    rw [← pow_two]
    split <;> linarith only [ha₀,h₆,h₃,mul_pos h₂ hv]
  calc
    _ ≤ s.w p*(budgetD p s j-loss p s j+η*p.v s.r) := by
      linarith only [hs.rate hm hp ha hj hz hz']
    _ ≤ (s.r*p.v s.r*500)*(s.r*p.v s.r*(9+(3/8)*500)) :=
      (mul_le_mul_of_nonneg_left h₇ h₁.le).trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
    _ = _ := by ring

end Cert.Large
