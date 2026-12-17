import FreeOrder.Certificate.Reachable

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

theorem Reach.split (hs : Reach p s) (hp : Smooth p log) :
    p.v s.r = s.z p*p.v s.h := by
  unfold State.z
  rw [State.R,← hp.prod _ _ (sub_nonneg.mpr hs.cap) hs.hh.le,sub_add_cancel]

theorem Reach.ell (hs : Reach p s) (hp : Smooth p log) :
    s.z p = p.v s.r+s.a*((s.w p+s.W)-s.d p) := by
  have h₀ : s.h*Cert.Large.ell p s.h = expP p s.h-1-s.h := by
    rw [Cert.Large.ell,φ,if_neg hs.hh.ne']
    have hh := hs.hh
    field_simp
  have h₁ : p.v s.r*expP p s.h = s.z p := by
    rw [hs.split hp,expP]
    have hh := hp.strict _ hs.hh.le
    field_simp
  have he : s.a*s.w p = p.v s.r*s.h := by unfold State.h State.w; ring
  rw [State.d]
  linear_combination - h₁ - p.v s.r*h₀ - (1+Cert.Large.ell p s.h)*he

theorem Reach.complement (hs : Reach p s) (hp : Smooth p log) :
    s.a ≤ (s.z p)^2+2*s.a*s.d p*(1+s.z p) := by
  have h₀ : s.z p ≤ 1 := vLe hp.toRegular (sub_nonneg.mpr hs.cap)
  have h₁ : 0 ≤ s.z p := hp.pos _ (sub_nonneg.mpr hs.cap)
  rcases h₀.eq_or_lt with h|h
  · rw [h]
    linarith only [hs.au,mul_nonneg hs.ap.le hs.dn]
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp
  linarith only [hs.comp,mul_nonneg (sq_nonneg (s.a*s.d p)) (add_nonneg zero_le_one h₁)]

theorem Reach.m₁ (hs : Reach p s) (hp : Smooth p log) :
    p.v s.r*(s.w p+s.W) ≤ s.w p := by
  have h := hp.sincDown 0 _ le_rfl hs.hh.le
  rw [show sinc p 0 = 1 by simp [sinc]] at h
  have hw : s.w p+s.W ≤ s.k := by
    unfold State.w
    linarith only [hs.upper,mul_le_mul_of_nonneg_left h hs.kp.le]
  exact mul_le_mul_of_nonneg_left hw (hs.rank hp).vp.le

theorem Reach.m₂ (hs : Reach p s) (hp : Smooth p log) :
    2*p.v s.r*(s.w p+s.W)^2 ≤ s.w p := by
  have h := hp.thDown 0 _ le_rfl hs.hh.le
  rw [show th p 0 = 1/2 by simp [th,sinc,hp.start,one_add_one_eq_two]] at h
  have hw : (s.w p+s.W)^2 ≤ s.k*(1/2) := by
    rw [add_comm]
    exact hs.second.trans (mul_le_mul_of_nonneg_left h hs.kp.le)
  have hh := mul_le_mul_of_nonneg_left hw (hs.rank hp).vp.le
  unfold State.w at *
  linarith only [hh]

theorem Reach.yw (hs : Reach p s) (hp : Smooth p log) :
    s.w p*Cert.Large.ell p s.h ≤ s.W ∧ s.w p*s.h ≤ 2*s.W := by
  have h := sub_nonneg.mp hs.dn
  have hb := mul_le_mul_of_nonneg_left (phiHalf hp hs.hh.le) hs.hh.le
  have h' := mul_le_mul_of_nonneg_left hb (hs.rank hp).wp.le
  exact ⟨h,by unfold Cert.Large.ell at h; linarith only [h,h']⟩

def asPoint (p : Clock K) (s : State K) : Point K := ⟨s.r,s.w p,s.W,s.h⟩

theorem Reach.scalar (hs : Reach p s) (hp : Smooth p log) (hu : s.W ≤ 1) (hw : s.w p ≤ 8)
    (ha : s.a ≤ 1/500) (hL : s.h+s.h^2/3+s.h^3/12 ≤ 2*Cert.Large.ell p s.h) :
    Valid p (asPoint p s) := by
  have hvh : p.v s.r*s.h = s.a*s.w p := by unfold State.h State.w; ring
  have hr := hs.rank hp
  refine ⟨hs.hh,hs.cap,hr.wp,hw,hs.wn,hu,hvh.le.trans (mul_le_mul_of_nonneg_right ha hr.wp.le),
    (hs.yw hp).2,hs.m₁ hp,hs.m₂ hp,?_⟩
  exact Prophet.small_profile s.a s.h (p.v s.r) (s.w p) s.W (s.w p+s.W)
    (s.d p) (s.z p) (Cert.Large.ell p s.h) hs.ap hs.hh ha hr.wp.le hvh (hs.ell hp)
      rfl hL hs.wn (add_nonneg hr.wp.le hs.wn) (hs.complement hp)

theorem Reach.hasMode (hs : Reach p s) (hp : Smooth p log) : ∃ j, Mode j s := by
  by_cases h : s.k ≤ 1
  · have hv := hp.sincDown 0 _ le_rfl hs.hh.le
    have h₀ := hp.pos _ hs.rp.le
    have hs₀ : sinc p 0 = 1 := by simp [sinc]
    have h₁ : s.W ≤ s.k := hs.upper.trans (mul_le_of_le_one_right hs.kp.le
      ((sub_le_self _ h₀).trans (hv.trans_eq hs₀)))
    exact ⟨.small,fun _ => h,fun hn => False.elim (hn rfl),fun _ => h₁.trans h,
      fun hx => by contradiction⟩
  rcases le_total s.W 1 with hu|hu
  · exact ⟨.long,fun h' => by contradiction,fun _ => le_of_not_ge h,fun _ => hu,
      fun h' => by contradiction⟩
  · exact ⟨.post,fun h' => by contradiction,fun _ => le_of_not_ge h,
      fun h' => by contradiction,fun _ => hu⟩

end Cert.Large
