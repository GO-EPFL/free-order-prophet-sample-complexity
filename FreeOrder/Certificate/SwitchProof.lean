import FreeOrder.Certificate.SwitchFacts

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

variable {u b d f q : K}

/-- A strict cubic inequality gives the crossing in the integral estimate. -/
theorem slopeCubic (hp : Regular p) (hl : 0 ≤ u) (hu : u ≤ 1) :
    2*u*(1-u) < (1+p.a-u)*(1-3/8*(1+p.a-u)^2) := by
  have h₁ : 13414/10000-u ≤ 1+p.a-u := by linarith only [hp.lower]
  have h₂ : 1+p.a-u ≤ 13415/10000-u := by linarith only [hp.upper]
  have h₃ : 0 ≤ 1+p.a-u := le_trans (by norm_num) (Hpos hp hu)
  have h₄ : (1+p.a-u)^3 ≤ (13415/10000-u)^3 := by gcongr
  linarith only [h₁,h₄,hl,sq_nonneg (u-3/5),mul_nonneg (sq_nonneg (u-3/5)) hl]

theorem switchSign (hp : Regular p) (hd : 0 ≤ d) (hb : 0 ≤ b) (he : d+b ≤ 1)
    (ht : 0 ≤ q ∧ q ≤ 1) :
    2*b*q*(1-q) < (1+p.a-(d+b*q))*(1-3/8*(1+p.a-(d+b*q))^2) := by
  obtain ⟨hl,hu⟩ := segmentUnit hd hb he ht
  apply lt_of_le_of_lt _ (slopeCubic hp hl hu)
  have h₁ := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hu)) (sub_nonneg.mpr ht.2)
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr he) hl) ht.1
  linarith only [h₁,h₂]

theorem iterBelow (hp : Regular p) (hd : 0 ≤ d) (hb : 0 ≤ b) (he : d+b ≤ 1)
    (hf : 0 ≤ f) (hq : 0 ≤ q ∧ q ≤ 1) (hs : q = sw p (d+b*q) f) :
    testU p d b f ≤ d+b*((1+2*q)*(1/3)) := by
  have hu := (segmentUnit hd hb he hq).2
  have h₁ := (swRise hp hd (le_add_of_nonneg_right (mul_nonneg hb hq.1)) hu hf).trans_eq
    hs.symm
  have h₂ := (swRise hp (argumentUnit hp hd hb he hf).1.1 (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h₁ hb)) hu hf).trans_eq hs.symm
  unfold testU
  dsimp only
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [h₂]) hb)

theorem switchMinimum (hm : 0 ≤ u) (q : K) :
    (3/8)*shrink (u*(1/(3/8))) ≤ (3/8)*q^2+u*(1-q)^2 := by
  have h : 0 < 1+u*(1/(3/8)) := by positivity
  unfold shrink
  rw [← mul_div_assoc]
  apply (div_le_iff₀ h).mpr
  linarith only [sq_nonneg ((3/8+u)*q-u)]

/-- Once the crossing q is chosen, Jensen on [q,1] and the integral on
    [0,q] yield the expression on the right. -/
theorem switchSaving (hp : Regular p) (hd : 0 ≤ d) (hb : 0 ≤ b) (he : d+b ≤ 1)
    (hf : 0 ≤ f) (hq : 0 ≤ q ∧ q ≤ 1) (hs : q = sw p (d+b*q) f) :
    ((3/8)/2)*(b*b*sw p (testU p d b f) f) ≤
      b^2/2*((3/8)*q^2+slope p (d+b*((1+2*q)*(1/3)))*f*(1-q)^2) := by
  have hi := iterBelow hp hd hb he hf hq hs
  have hu := (argumentUnit hp hd hb he hf).2
  have hw := segmentUnit hd hb he (u:=((1+2*q)*(1/3))) ⟨by linarith [hq.1],by linarith [hq.2]⟩
  have hs₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (slopeRise hp hu.1 hi hw.2) hf) (sq_nonneg (1-q))
  have hs₂ := switchMinimum (mul_nonneg (slopePos hp hu.1 hu.2).le hf) q
  have hm := mul_le_mul_of_nonneg_left
    (hs₂.trans (add_le_add le_rfl hs₁)) (show 0 ≤ b^2/2 by positivity)
  unfold sw weight
  linarith only [hm]

/-- Jensen as used here only needs the tangent inequality for the inverse square. -/
theorem tangentH (hp : Regular p) {v : K} (hu : u ≤ 1) (hv : v ≤ 1) :
    slope p v + 2*(H p v)^3*(u-v) ≤ slope p u := by
  have a : 0 < 1+p.a-u := lt_of_lt_of_le (by norm_num) (Hpos hp hu)
  have b' : 0 < 1+p.a-v := lt_of_lt_of_le (by norm_num) (Hpos hp hv)
  unfold slope H
  field_simp
  linarith only [mul_nonneg (sq_nonneg (u-v)) (add_nonneg (mul_nonneg
    (by norm_num : (0:K) ≤ 2) a.le) b'.le)]

end Cert.Large
