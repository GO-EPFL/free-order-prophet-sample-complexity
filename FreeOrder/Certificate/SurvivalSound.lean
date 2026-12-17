import FreeOrder.Certificate.StorageSound

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def past (p : Clock K) (s : State K) :=
  (1-(1/4)*(3/8)-p.v s.r*p.U s.r)/(1-p.v s.r)
def area (j : Kind) (s : State K) :=
  if j.pre then (1/2)*s.W*s.W else s.W-1/2

/-- Survival inputs from the weighted-average inequality. -/
structure Alive (p : Clock K) (j : Kind) (s : State K) (σ : K) : Prop where
  base : 1/(1+p.a) ≤ past p s
  lo : p.v (s.a*(priceF p (F p s.r)*s.W+(3/8)*area j s)) ≤ σ
  hi : σ ≤ p.v (s.a*(past p s*s.W+(3/8)*area j s))

variable {p : Clock K} {log : K → K} {c : Cache} {s : State K}
variable {l : Local} {j : Kind} {σ : K}

theorem areaSound (hm : Mode j s) (hl : Tracks p j l s) :
    0 ≤ area j s ∧
    (if j.pre then half*l.W*l.W else l.W-half).Holds (area j s) := by
  unfold area
  split
  · exact ⟨by rw [mul_assoc];exact mul_nonneg (by norm_num) (mul_self_nonneg _),
      (halfH.mul hl.W).mul hl.W⟩
  · rename_i h
    exact ⟨by linarith only [hm.post (by simpa only [Bool.not_eq_true] using h)],hl.W.sub halfH⟩

theorem pastLow (hp : Smooth p log) (hc : Reliable c p log) (hl : Tracks p j l s)
    (ha : Alive p j s σ) :
    let γ := (C 1+alpha).recip
    let u := inc c Sample.U l.box.r
    let m := if l.v.hi < unit then
        max γ.lo (((C 1-rat 1 4*tau-l.v*u)*(C 1-l.v).flip).lo) else γ.lo
    val m ≤ past p s := by
  have hg := (one.add hp.toRegular.alphaH).recip
    (show 1/16 ≤ 1+p.a by linarith only [hp.lower])
  have h₀ := hg.1.trans ha.base
  dsimp only
  split
  · rename_i hv
    have hd : 0 < (C 1-l.v).lo := by
      change 0 < 1*unit-l.v.hi
      rwa [one_mul,sub_pos]
    have hu := avgSound hp hc hl.box.r hl.box.rank
    have h₁ := ((one.sub (quarterH.mul tauH)).sub (hl.v.mul hu)).mul ((one.sub hl.v).flip hd)
    rw [← div_eq_mul_one_div] at h₁
    rw [max_def]
    split
    · exact h₁.1
    · exact h₀
  · exact h₀

theorem survSound (hp : Smooth p log) (hc : Reliable c p log) (hs : Admissible p s)
    (hm : Mode j s) (hl : Tracks p j l s) (ha : Alive p j s σ) :
    (survival c j l).Holds σ := by
  obtain ⟨hI,hi⟩ := areaSound hm hl
  have h₀ := hs.wNonneg
  have h₁ := hs.ap
  have hγ : 0 ≤ 1/(1+p.a) := by
    have hh : 0 < 1+p.a := by linarith only [hp.lower]
    positivity
  have hpast := hγ.trans ha.base
  have hM : 0 ≤ priceF p (F p s.r) := by
    obtain ⟨hf₁,hf₂⟩ := F_unit hp hs.rp.le
    have hg := Hmin hp.toRegular hf₁ hf₂
    unfold priceF
    linarith only [hg,hf₂]
  let I := if j.pre then half*l.W*l.W else l.W-half
  have hM₀ := MRangeSound hp.toRegular hl.F hl.unitF.1 hl.unitF.2
  have hlo := hl.box.a.mul ((hM₀.mul hl.W).add (tauH.mul hi))
  have hn : 0 ≤ s.a*(priceF p (F p s.r)*s.W+(3/8)*area j s) := by positivity
  have hlh : 0 ≤ (l.box.a*(MRange l.F*l.W+tau*I)).hi := by
    by_contra! h
    have h' := hlo.compareLt zero (by simpa only [C,pt,zero_mul] using h)
    exact hn.not_gt h'
  have hlow := (vPointSound hp hc hlh).1.trans ((hp.anti _ _ hn hlo.2).trans ha.lo)
  let m := if l.v.hi < unit then max (C 1+alpha).recip.lo
    (((C 1-rat 1 4*tau-l.v*inc c Sample.U l.box.r)*(C 1-l.v).flip).lo)
    else (C 1+alpha).recip.lo
  have hc₁ : val m ≤ past p s := pastLow hp hc hl ha
  have hu := hl.box.a.mul (((point (K:=K) m).mul hl.W).add (tauH.mul hi))
  have hu' := hu.1.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hc₁ h₀) le_rfl) h₁.le)
  let u := (l.box.a*(pt m*l.W+tau*I)).lo
  have hbound : val (max 0 u) ≤ s.a*(past p s*s.W+(3/8)*area j s) := by
    rw [max_def]
    split
    · exact hu'
    · rw [val_zero]; positivity
  have h₂ : 0 ≤ max 0 u := le_max_left _ _
  have hy : (0:K) ≤ val (max 0 u) := by simpa only [val_zero] using val_mono (K:=K) h₂
  exact ⟨hlow,ha.hi.trans ((hp.anti _ _ hy hbound).trans (vPointSound hp hc h₂).2)⟩

end Cert.Large
