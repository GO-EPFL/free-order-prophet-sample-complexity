import FreeOrder.Certificate.SmallTerms

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

theorem capPenalty (hs : Reach p s) (hp : Smooth p log) (hj : j.pre = true)
    (hw : 8 ≤ s.w p) :
    (75/1000)*s.w p*(s.w p-1)^2 ≤ (fixed p s j).qy*(s.g p j)^2/s.h := by
  have hg : s.w p-1 ≤ s.g p j := by
    rw [State.g,State.Y,if_pos hj]
    exact le_trans (by linarith only [hs.wn]) (le_max_right _ _)
  have h₀ : 0 ≤ s.w p-1 := by linarith only [hw]
  have h := (hs.rank hp).wp
  have hq : (fixed p s j).qy = (150/1000)*s.W := by simp [fixed,State.Y,hj]
  rw [hq]
  apply (le_div_iff₀ hs.hh).mpr
  have ht := (hs.yw hp).2
  have hl : (s.w p-1)^2 ≤ (s.g p j)^2 := by gcongr
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (s.w p-1)),
    mul_le_mul_of_nonneg_left hl hs.wn]

theorem fixedBound (hs : Reach p s) (hm : Cap j s) (hp : Smooth p log)
    (hj : j.pre = true) (hw : 8 ≤ s.w p) :
    (fixed p s j).D0 p s j ≤
      79/1000+(79/1000)*s.w p+6*(337/1000)+146/1000-(75/1000)*s.w p*(s.w p-1)^2 := by
  let d := fixed p s j
  obtain ⟨hy,hy'⟩ := hs.y hm
  have hr := hs.rank hp
  have hv := hr.vp
  have h := hr.wp
  obtain ⟨hx,hx'⟩ := (units hr).1
  obtain ⟨_,hb,hby⟩ := bSmall p s j hy hy'
  obtain ⟨ha,hax⟩ := dataAMin p s j hy hy' hx hx'
  let e := p.v s.r*s.Y j/s.w p
  have he : 0 ≤ e := div_nonneg (mul_nonneg hv.le hy) h.le
  have he' : e ≤ 1 := by
    apply (div_le_iff₀ h).mpr
    rw [State.Y,if_pos hj,one_mul]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h.le) hv.le).trans (hs.m₁ hp)
  have h₀ : e*(1-s.X p)^2 ≤ 1 := by
    have hh : (1-s.X p)^2 ≤ 1^2 := by gcongr; linarith only [hx]
    exact (mul_le_of_le_one_left (sq_nonneg _) he').trans (by simpa using hh)
  have hh := mul_le_mul_of_nonneg_left ha (mul_nonneg he (sq_nonneg (1-s.X p)))
  have hbx : d.bx = 0 := rfl
  have hbl : d.bl = 0 := rfl
  change d.D0 p s j ≤ _
  rw [Data.D0,hbx,hbl,preFactor,if_pos hj]
  unfold d
  unfold e at hh h₀
  linear_combination 6*hh+(6*337/1000)*h₀+hb+hax+s.w p*hby+capPenalty hs hp hj hw

theorem highW (hs : Reach p s) (hm : Cap j s) (hp : Smooth p log)
    (hj : j.pre = true) (hw : 8 ≤ s.w p) : Pair p s j := by
  have hr := hs.rank hp
  have hp₀ := (hs.prices hm hp).1
  have ht := (hs.future hm hp).1
  obtain ⟨hy,hy'⟩ := hs.y hm
  have h : Eb p s j ≤ 0 := by
    unfold Eb Qb
    linarith only [fixedBound hs hm hp hj hw, Prophet.small_cubic _ hw, (hs.slope hp).2.2,
      vLe hp.toRegular hs.rp.le,bernNN hy hy',mul_nonneg hp₀ ht]
  have h₁ := div_nonpos_of_nonpos_of_nonneg (bSmall p s j hy hy').1 hs.hh.le
  have h₂ : 0 ≤ s.rho p j := div_nonneg (le_max_left _ _) hr.wp.le
  have h₃ : s.rho p j ≤ 1 := by
    apply (div_le_iff₀ hr.wp).mpr
    rw [one_mul]
    exact max_le hr.wp.le (by linarith only [hy'])
  have h₄ : 0 ≤ 2-s.rho p j := by linarith only [h₃]
  have h₅ := hr.wp
  exact ⟨(sub_le_self _ (le_max_left _ _)).trans h,
    (sub_le_self _ (by positivity)).trans (add_nonpos h h₁)⟩

theorem pairAll (ok : accepted makeTable = true) (hs : Reach p s)
    (hm : Cap j s) (hp : Smooth p log) (hj : j.pre = true) (ha : s.a ≤ 1/500)
    (hL : s.h+s.h^2/3+s.h^3/12 ≤ 2*ell p s.h) : Pair p s j := by
  rcases le_total (s.w p) 8 with hw|hw
  · exact signsPair (proposedSmall ok hp.toRegular _ (hs.scalar hp (hm.pre hj) hw ha hL)) hj
  · exact highW hs hm hp hj hw

end Cert.Large
