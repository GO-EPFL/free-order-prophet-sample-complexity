import FreeOrder.Certificate.Endpoint
import FreeOrder.Certificate.SmallCorrect
import FreeOrder.Certificate.SmallWeights

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

/-- Untruncated moment conditions, with no lower bound on the weight. -/
structure Reach (p : Clock K) (s : State K) : Prop where
  ap : 0 < s.a
  au : s.a ≤ 1
  kp : 0 < s.k
  cap : s.h ≤ s.r
  wn : 0 ≤ s.W
  size : s.a*s.W^2 ≤ 1
  dn : 0 ≤ s.d p
  upper : s.W ≤ s.k*(sinc p s.h-p.v s.r)
  second : (s.W+s.w p)^2 ≤ s.k*th p s.h
  left : (p.v s.h)^2 ≤ 1-s.a+(p.v s.r)^2
  right : (s.z p)^2 ≤ s.a+(p.v s.r)^2
  comp : (1-s.z p-s.a*s.d p)^2*(1+s.z p) ≤ (1-s.a)*(1-s.z p)

omit [IsStrictOrderedRing K] in
theorem Reach.large (h : Reach p s) (hl : 1/500 ≤ s.a) (hr : s.r ≤ 24) :
    Admissible p s :=
  ⟨hr,hl,h.au,h.kp,h.cap,h.wn,h.size,h.dn,h.upper,h.second,h.left,h.right,h.comp⟩

theorem Reach.hh (h : Reach p s) : 0 < s.h := mul_pos h.ap h.kp
theorem Reach.rp (h : Reach p s) : 0 < s.r := h.hh.trans_le h.cap
theorem Reach.rank (h : Reach p s) (hp : Smooth p log) : Rank p s :=
  ⟨h.ap,h.kp,h.hh,hp.strict _ h.rp.le⟩

/-- The cap decision does not depend on which of the two pre-cap
    parameterisations is used. -/
structure Cap (j : Kind) (s : State K) : Prop where
  pre : j.pre = true → s.W ≤ 1
  post : j.pre = false → 1 ≤ s.W

omit [IsStrictOrderedRing K] in
theorem Mode.cap (hm : Mode j s) : Cap j s := ⟨hm.pre,hm.post⟩

theorem Reach.y (h : Reach p s) (hm : Cap j s) : 0 ≤ s.Y j ∧ s.Y j ≤ 1 := by
  unfold State.Y
  split
  · exact ⟨h.wn,hm.pre (by assumption)⟩
  · exact ⟨zero_le_one,le_rfl⟩

omit [IsStrictOrderedRing K] in
theorem phiHalf (hp : Smooth p log) {r : K} (h : 0 ≤ r) : 1/2 ≤ φ p r :=
  (show (1/2:K) = φ p 0 by simp [φ]).le.trans (hp.phiRise 0 r le_rfl h)

theorem rvBound (hp : Smooth p log) {r : K} (h : 0 < r) : r*p.v r ≤ 4/9 := by
  have hi := phiHalf hp h.le
  rw [φ,if_neg h.ne',le_div_iff₀ h,le_div_iff₀ h,expP] at hi
  have hv := hp.strict _ h.le
  have he : 9/4*r ≤ 1/p.v r := by linarith only [hi,sq_nonneg (r-5/4)]
  linarith only [(le_div_iff₀ hv).mp he]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem priceEq (p : Clock K) (r : K) : mark p r = priceF p (F p r) := by
  unfold mark priceF H F
  rw [show 1+p.a-(1-(1+r)*p.v r) = p.a+(1+r)*p.v r by ring]

theorem Reach.prices (hs : Reach p s) (hm : Cap j s) (hp : Smooth p log) :
    0 ≤ s.tariff p j ∧ s.tariff p j ≤ 3 ∧ 0 ≤ p.U s.r := by
  obtain ⟨hf,hf'⟩ := F_unit hp hs.rp.le
  have h₁ := Hmin hp.toRegular hf hf'
  have h₂ := priceMono hp.toRegular hf hf' le_rfl
  have h₃ := Hmax hp.toRegular (le_refl (1:K))
  have h₄ := hp.front _ hs.rp.le
  rw [priceEq] at h₄
  obtain ⟨hy,hy'⟩ := hs.y hm
  unfold State.tariff State.head priceF at *
  constructor
  · linarith only [hy,hf',h₁]
  exact ⟨by linarith only [h₂,h₃,hy'],by linarith only [h₄,h₁,hf']⟩

def D (p : Clock K) (s : State K) := s.r*p.v s.r*slope p (F p s.r)
def Tb (p : Clock K) (s : State K) (j : Kind) :=
  p.v s.r*(p.U s.r+(3/8)*(s.Y j+min (s.w p) (1-s.Y j)/2))
def T (p : Clock K) (s : State K) (j : Kind) :=
  TM p s.r+(3/8)*(p.v s.r*future (s.Y j) (s.w p))

theorem Reach.slope (hs : Reach p s) (hp : Smooth p log) :
    0 ≤ D p s ∧ D p s ≤ 9*(s.r*p.v s.r) ∧ D p s ≤ 4 := by
  obtain ⟨hf,hf'⟩ := F_unit hp hs.rp.le
  have h₁ := Hmin hp.toRegular hf hf'
  have h₂ := Hmax hp.toRegular hf'
  have h := (hs.rank hp).vp
  have hh : H p (F p s.r)*H p (F p s.r) ≤ 3*3 :=
    mul_le_mul h₂ h₂ (le_trans (by norm_num) h₁) (by norm_num)
  have he : Cert.Large.slope p (F p s.r) ≤ 9 := by
    unfold Cert.Large.slope
    linarith only [hh]
  have ht := mul_nonneg hs.rp.le h.le
  refine ⟨mul_nonneg ht (slopePos hp.toRegular hf hf').le,?_⟩
  unfold D
  have hg := mul_le_mul_of_nonneg_left he ht
  exact ⟨by linarith only [hg],by linarith only [hg,rvBound hp hs.rp]⟩

theorem Reach.future (hs : Reach p s) (hm : Cap j s) (hp : Smooth p log) :
    0 ≤ Tb p s j ∧ Tb p s j ≤ T p s j := by
  obtain ⟨hy,hy'⟩ := hs.y hm
  have hw := (hs.rank hp).wp
  have hv := (hs.rank hp).vp
  have hU := (hs.prices hm hp).2.2
  have hd := le_min hw.le (sub_nonneg.mpr hy')
  have h := (futureBounds hw hy').1
  unfold Tb T TM
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left h hv.le]⟩

theorem Reach.saving (hs : Reach p s) (hm : Cap j s) (hp : Smooth p log)
    {J : K} (hj : 0 ≤ J) : 0 ≤ savingRate p s j J := by
  have hx := add_nonneg hs.hh.le (mul_nonneg (mul_nonneg hs.ap.le hs.dn)
    (hs.prices hm hp).1)
  exact div_nonneg (mul_nonneg (hp.pos _ hx) hj)
    (mul_nonneg (hs.rank hp).wp.le (sq_nonneg _))

end Cert.Large
