import FreeOrder.Certificate.SmallSearch
import FreeOrder.Certificate.PriceSound

namespace Cert

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open B

theorem c6H : (C 6).Holds (6:K) := by simpa using integer (K:=K) 6
theorem epsH : eps.Holds ((1:K)/500) := by
  simpa [eps] using rational (K:=K) 1 (d:=500) (by decide)
theorem halfH : half.Holds ((1:K)/2) := by
  simpa [half] using rational (K:=K) 1 (d:=2) (by decide)
theorem d3H : d3.Holds ((1:K)/3) := by
  simpa [d3] using rational (K:=K) 1 (d:=3) (by decide)
theorem d12H : d12.Holds ((1:K)/12) := by
  simpa [d12] using rational (K:=K) 1 (d:=12) (by decide)
theorem m2H : (mil 2).Holds ((2:K)/1000) := by
  simpa [mil] using rational (K:=K) 2 (d:=1000) (by decide)
theorem m3H : (mil 3).Holds ((3:K)/1000) := by
  simpa [mil] using rational (K:=K) 3 (d:=1000) (by decide)
theorem m9H : (mil 9).Holds ((9:K)/1000) := by
  simpa [mil] using rational (K:=K) 9 (d:=1000) (by decide)
theorem m6H : (mil 6).Holds ((6:K)/1000) := by
  simpa [mil] using rational (K:=K) 6 (d:=1000) (by decide)
theorem m45H : (mil 45).Holds ((45:K)/1000) := by
  simpa [mil] using rational (K:=K) 45 (d:=1000) (by decide)
theorem m75H : (mil 75).Holds ((75:K)/1000) := by
  simpa [mil] using rational (K:=K) 75 (d:=1000) (by decide)
theorem m76H : (mil 76).Holds ((76:K)/1000) := by
  simpa [mil] using rational (K:=K) 76 (d:=1000) (by decide)
theorem m80H : (mil 80).Holds ((80:K)/1000) := by
  simpa [mil] using rational (K:=K) 80 (d:=1000) (by decide)
theorem m150H : (mil 150).Holds ((150:K)/1000) := by
  simpa [mil] using rational (K:=K) 150 (d:=1000) (by decide)
theorem m191H : (mil 191).Holds ((191:K)/1000) := by
  simpa [mil] using rational (K:=K) 191 (d:=1000) (by decide)
theorem m994H : (mil 994).Holds ((994:K)/1000) := by
  simpa [mil] using rational (K:=K) 994 (d:=1000) (by decide)
theorem m1570H : (mil 1570).Holds ((1570:K)/1000) := by
  simpa [mil] using rational (K:=K) 1570 (d:=1000) (by decide)

structure Point (K : Type*) where
  r : K
  w : K
  y : K
  h : K

def side (v w y : K) := 1-2*y-2*v*(w+y)-(1/500)*(w+y)*(y+(w+y))

structure Valid (p : Clock K) (s : Point K) : Prop where
  hp : 0 < s.h
  cap : s.h ≤ s.r
  wp : 0 < s.w
  wb : s.w ≤ 8
  yn : 0 ≤ s.y
  yb : s.y ≤ 1
  small : p.v s.r * s.h ≤ (1/500)*s.w
  dist : s.w*s.h ≤ 2*s.y
  mom1 : p.v s.r*(s.w+s.y) ≤ s.w
  mom2 : 2*p.v s.r*(s.w+s.y)^2 ≤ s.w
  comp : side (p.v s.r) s.w s.y + s.w*(s.h+s.h^2/3+s.h^3/12-p.v s.r/s.h) ≤ 0

structure Box.Holds (a : Box) (s : Point K) : Prop where
  r : a.b.Covers s.r
  y : a.Y.Holds s.y
  w : a.w.Holds s.w

variable {p : Clock K} {t : Table} {a : Box} {s : Point K}

omit [IsStrictOrderedRing K] in
theorem Valid.rp (hs : Valid p s) : 0 < s.r := hs.hp.trans_le hs.cap

theorem Valid.begin (hs : Valid p s) : initial.Holds s := by
  refine ⟨fullBand hs.rp.le,pctBounds hs.yn hs.yb,?_⟩
  change val 0 ≤ s.w ∧ s.w ≤ val (8*unit)
  rw [val_zero,val_times]
  exact ⟨hs.wp.le,hs.wb.trans (by norm_num)⟩

theorem notEmpty (hs : Valid p s) (ha : a.Holds s)
    {v : B} (hv : v.Holds (p.v s.r)) : emptyTest v a.w a.Y = false := by
  have hx := ha.w.add ha.y
  simp only [emptyTest,Bool.or_eq_false_iff,decide_eq_false_iff_not]
  exact ⟨fun h => hs.mom1.not_gt (ha.w.compareLt (hv.mul hx) h),
    fun h => hs.mom2.not_gt (by
      rw [pow_two]
      exact ha.w.compareLt ((twoH.mul hv).mul (hx.mul hx)) h)⟩

theorem polyContra (hs : Valid p s) (hv : 0 ≤ p.v s.r)
    {m : K} (hm : 0 < m) (hu : m ≤ s.h) :
    side (p.v s.r) s.w s.y*m+s.w*(m*m*(1+m*(1/3)+m*m*(1/12))-p.v s.r) ≤ 0 := by
  have h₁ : m+m^2/3+m^3/12 ≤ s.h+s.h^2/3+s.h^3/12 := by gcongr
  have h₂ : p.v s.r/s.h ≤ p.v s.r/m := div_le_div_of_nonneg_left hv hm hu
  have h₃ := (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub h₁ h₂)
    hs.wp.le) (side (p.v s.r) s.w s.y)).trans hs.comp
  have he : (side (p.v s.r) s.w s.y+s.w*(m+m^2/3+m^3/12-p.v s.r/m))*m =
      side (p.v s.r) s.w s.y*m+s.w*(m*m*(1+m*(1/3)+m*m*(1/12))-p.v s.r) := by
    field_simp
  rw [← he]
  exact mul_nonpos_of_nonpos_of_nonneg h₃ hm.le

theorem htestSound (hp : Regular p) (hs : Valid p s) (ha : a.Holds s)
    {v : B} (hv : v.Holds (p.v s.r)) {m : Int}
    (ok : htest a.b v a.w a.Y m = true) : 0 < m ∧ s.h ≤ val m := by
  simp only [htest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨h,hrest⟩ := ok
  have hm := point (K:=K) m
  have hv₀ := hp.pos _ hs.rp.le
  refine ⟨h,?_⟩
  rcases hrest with (((⟨hl,hu⟩|h₁)|h₂)|h₃)
  · exact hs.cap.trans ((ha.r.hi.resolve_right hl.ne).trans (val_mono hu))
  · have hle := hs.small.trans ((epsH.mul ha.w).compare (hv.mul hm) h₁)
    rcases hv₀.eq_or_lt with hh|hh
    · have hpos : 0 < (1/500:K)*s.w :=
        mul_pos (by norm_num) hs.wp
      have hh' := (epsH.mul ha.w).compare (hv.mul hm) h₁
      rw [← hh,zero_mul] at hh'
      exact False.elim (hpos.not_ge hh')
    · exact (mul_le_mul_iff_right₀ hh).mp hle
  · exact (mul_le_mul_iff_right₀ hs.wp).mp (hs.dist.trans
      ((twoH.mul ha.y).compare (ha.w.mul hm) h₂))
  · have hx := ha.w.add ha.y
    have hl := ((one.sub (twoH.mul ha.y)).sub ((twoH.mul hv).mul hx)).sub
      ((epsH.mul hx).mul (ha.y.add hx))
    have hq := (hm.mul hm).mul ((one.add (hm.mul d3H)).add ((hm.mul hm).mul d12H))
    have hgt := zero.compareLt ((hl.mul hm).add (ha.w.mul (hq.sub hv)))
      (by simpa only [C,pt,zero_mul,rhs] using h₃)
    exact le_of_not_gt fun hj => (polyContra hs hv₀ (positiveVal h) hj.le).not_gt hgt

def bonus (w y Q h : K) :=
  max 0 ((1/2)*Q - (80/1000)*h - (9/1000)*w - (6/1000)*y)

theorem boundsSound (hp : Regular p) (hs : Valid p s) (ha : a.Holds s)
    {v Q : B} {q : K} (hv : v.Holds (p.v s.r)) (hq : Q.Holds q) :
    let out := bounds a.b v a.w a.Y Q
    ∃ z G : K, out.1.Holds z ∧ out.2.Holds G ∧ 0 ≤ z ∧ z ≤ 1/s.h ∧
      G ≤ bonus s.w s.y q s.h := by
  unfold bounds
  dsimp only
  split
  · rename_i ok
    have hu := htestSound hp hs ha hv ok
    refine ⟨_,_,(point _).flip hu.1,
      ((((halfH.mul hq).sub (m80H.mul (point _))).sub (m9H.mul ha.w)).sub
        (m6H.mul ha.y)).pos,?_,one_div_le_one_div_of_le hs.hp hu.2,?_⟩
    · exact div_nonneg zero_le_one (positiveVal hu.1).le
    · unfold bonus
      apply max_le_max le_rfl
      linarith only [hu.2]
  · exact ⟨0,0,zero,zero,le_rfl, div_nonneg zero_le_one hs.hp.le,le_max_left _ _⟩

end Cert
