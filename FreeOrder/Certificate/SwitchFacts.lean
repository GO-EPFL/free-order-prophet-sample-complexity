import FreeOrder.Certificate.LagSound
import FreeOrder.Certificate.BigSearch

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

def slope (p : Clock K) (u : K) := H p u * H p u-3/8
def weight (p : Clock K) (u f : K) := slope p u*f*(1/(3/8))
def shrink (v : K) := v/(1+v)
def sw (p : Clock K) (u f : K) := shrink (weight p u f)

def testU (p : Clock K) (d b f : K) :=
  let s₁ := sw p d f
  let s₂ := sw p (d+b*s₁) f
  d + b*((1+2*s₂)*(1/3))

def leftSaving (p : Clock K) (s : State K) :=
  let f := s.d p*(1/(s.R*(1-s.z p)))
  let b := F p s.R-s.d p
  ((3/8)/2)*(b*b*sw p (testU p (s.d p) b f) f)

def rightWeight (p : Clock K) (s : State K) :=
  slope p (F p s.r)*s.w p*(1/((1+s.r)*p.v s.r))*(1/(3/8))

def rightSaving (p : Clock K) (s : State K) (g : K) :=
  ((3/8)/2)*(g*g*shrink (rightWeight p s))

structure Saving (p : Clock K) (s : State K) (J : K) : Prop where
  nn : 0 ≤ J
  low : s.d p < F p s.R → leftSaving p s ≤ J
  high : F p s.r < min 1 (s.d p) → rightSaving p s (min 1 (s.d p)-F p s.r) ≤ J

variable {u v f d b J : K}

theorem slopePos (hp : Regular p) (hl : 0 ≤ u) (hu : u ≤ 1) : 0 < slope p u := by
  have h := Hmin hp hl hu
  exact sub_pos.mpr ((by norm_num : (3/8:K) < 7/10*(7/10)).trans_le
    (mul_le_mul h h (by norm_num) ((by norm_num : (0:K) ≤ 7/10).trans h)))

theorem slopeRise (hp : Regular p) (hl : 0 ≤ u) (hm : u ≤ v) (hu : v ≤ 1) :
    slope p u ≤ slope p v := by
  have h := Hmono hp hm hu
  have hr := le_trans (by norm_num : (0:K) ≤ 7/10) (Hmin hp hl (hm.trans hu))
  exact sub_le_sub (mul_le_mul h h hr (hr.trans h)) le_rfl

theorem weightNN (hp : Regular p) (hl : 0 ≤ u) (hu : u ≤ 1) (hf : 0 ≤ f) :
    0 ≤ weight p u f :=
  mul_nonneg (mul_nonneg (slopePos hp hl hu).le hf) (by norm_num)

theorem shrinkEq (h : 0 ≤ v) : 1-1/(1+v) = shrink v := by
  have hp : 0 < 1+v := by positivity
  unfold shrink
  field_simp
  ring

theorem shrinkRise (hl : 0 ≤ u) (hm : u ≤ v) : shrink u ≤ shrink v := by
  rw [← shrinkEq hl,← shrinkEq (hl.trans hm)]
  exact sub_le_sub le_rfl (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem swRise (hp : Regular p) (hl : 0 ≤ u) (hm : u ≤ v) (hu : v ≤ 1) (hf : 0 ≤ f) :
    sw p u f ≤ sw p v f :=
  shrinkRise (weightNN hp hl (hm.trans hu) hf) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (slopeRise hp hl hm hu) hf) (by norm_num))

theorem shrinkUnit (h : 0 ≤ v) : 0 ≤ shrink v ∧ shrink v ≤ 1 := by
  refine ⟨div_nonneg h (by positivity),?_⟩
  rw [← shrinkEq h]
  exact sub_le_self _ (by positivity)

theorem swUnit (hp : Regular p) (hl : 0 ≤ u) (hu : u ≤ 1) (hf : 0 ≤ f) :
    0 ≤ sw p u f ∧ sw p u f ≤ 1 := shrinkUnit (weightNN hp hl hu hf)

theorem segmentUnit (hd : 0 ≤ d) (hb : 0 ≤ b) (he : d+b ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) : 0 ≤ d+b*u ∧ d+b*u ≤ 1 :=
  ⟨add_nonneg hd (mul_nonneg hb hu.1),(add_le_add le_rfl
    (mul_le_of_le_one_right hb hu.2)).trans he⟩

theorem argumentUnit (hp : Regular p) (hd : 0 ≤ d) (hb : 0 ≤ b) (he : d+b ≤ 1)
    (hf : 0 ≤ f) :
    (0 ≤ d+b*sw p d f ∧ d+b*sw p d f ≤ 1) ∧
    (0 ≤ testU p d b f ∧ testU p d b f ≤ 1) := by
  have h₁ := segmentUnit hd hb he (swUnit hp hd (by linarith) hf)
  have h₂ := swUnit hp h₁.1 h₁.2 hf
  exact ⟨h₁,segmentUnit hd hb he ⟨by linarith only [h₂.1],by linarith only [h₂.2]⟩⟩

theorem leftAssume (hp : Smooth p log) (hs : Admissible p s) (hl : s.d p < F p s.R) :
    s.d p ≤ 1 ∧ 0 ≤ s.d p*(1/(s.R*(1-s.z p))) ∧
    0 ≤ F p s.R-s.d p ∧ s.d p+(F p s.R-s.d p) ≤ 1 := by
  have hu := (F_unit hp hs.Rn).2
  have hz : s.z p ≤ 1 := vLe hp.toRegular hs.Rn
  exact ⟨hl.le.trans hu,mul_nonneg hs.dNonneg (div_nonneg zero_le_one
    (mul_nonneg hs.Rn (sub_nonneg.mpr hz))),sub_nonneg.mpr hl.le,by linarith only [hu]⟩

theorem leftNN (hp : Smooth p log) (hs : Admissible p s) (hl : s.d p < F p s.R) :
    0 ≤ leftSaving p s := by
  obtain ⟨_,hf,hb,he⟩ := leftAssume hp hs hl
  have hu := (argumentUnit hp.toRegular hs.dNonneg hb he hf).2
  exact mul_nonneg (by norm_num) (mul_nonneg (mul_self_nonneg _)
    (swUnit hp.toRegular hu.1 hu.2 hf).1)

theorem rightWNN (hp : Smooth p log) (hs : Admissible p s) :
    0 ≤ rightWeight p s := by
  obtain ⟨hl,hu⟩ := F_unit hp hs.rp.le
  exact mul_nonneg (mul_nonneg (mul_nonneg (slopePos hp.toRegular hl hu).le (hs.wp hp).le)
    (div_nonneg zero_le_one (mul_nonneg (add_nonneg zero_le_one hs.rp.le)
      (hp.pos _ hs.rp.le)))) (by norm_num)

theorem rightNN (hp : Smooth p log) (hs : Admissible p s) (g : K) :
    0 ≤ rightSaving p s g :=
  mul_nonneg (by norm_num) (mul_nonneg (mul_self_nonneg _) (shrinkUnit (rightWNN hp hs)).1)

theorem Saving.bound (hj : Saving p s J) (hp : Smooth p log) (hs : Admissible p s)
    (hl : F p s.r < u) (hu : u ≤ min 1 (s.d p)) : rightSaving p s (u-F p s.r) ≤ J := by
  have h := sub_le_sub hu (le_refl (F p s.r))
  have hh := sub_nonneg.mpr hl.le
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul h h hh (hh.trans h)) (shrinkUnit (rightWNN hp hs)).1)
      (by norm_num : (0:K) ≤ (3/8)/2)).trans (hj.high (hl.trans_le hu))

theorem dBelow (hp : Smooth p log) (hs : Admissible p s) : s.d p ≤ s.W :=
  sub_le_self _ (mul_nonneg (hs.wp hp).le (mul_nonneg hs.hp.le (phiPos hp hs.hp.le).le))

theorem postBelow (hp : Smooth p log) (hs : Admissible p s) (hw : 1 ≤ s.W) :
    1-s.w p*ell p s.h ≤ min 1 (s.d p) :=
  le_min (sub_le_self _ (mul_nonneg (hs.wp hp).le
    (mul_nonneg hs.hp.le (phiPos hp hs.hp.le).le))) (sub_le_sub hw le_rfl)

end Cert.Large
