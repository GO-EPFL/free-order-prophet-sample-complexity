import FreeOrder.Certificate.ScalarH

namespace Cert

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open B

def bernstein (y : K) : K :=
  (825*(1-y)^6+545*6*y*(1-y)^5+2*15*y^2*(1-y)^4+447*20*y^3*(1-y)^3+
    177*15*y^4*(1-y)^2+323*6*y^5*(1-y)+350*y^6)/1000

def polynomial (y : K) : K :=
  let z := 2*y-1
  (18008)/64000+z*((-2928)/64000+z*((14160)/64000+z*((-20000)/64000+z*((15720)/64000+z*((7728)/64000+z*((-10288)/64000))))))

theorem polynomialEq (y : K) : polynomial y = bernstein y := by
  unfold polynomial bernstein
  ring

theorem allowanceH {a : B} {y : K} (h : a.Holds y) :
    (allowance a).Holds (bernstein y) := by
  have t0 : (rat (18008) 64000).Holds ((18008:K)/64000) := by
    simpa using rational (K:=K) (18008) (d:=64000) (by decide)
  have t1 : (rat (-2928) 64000).Holds ((-2928:K)/64000) := by
    simpa using rational (K:=K) (-2928) (d:=64000) (by decide)
  have t2 : (rat (14160) 64000).Holds ((14160:K)/64000) := by
    simpa using rational (K:=K) (14160) (d:=64000) (by decide)
  have t3 : (rat (-20000) 64000).Holds ((-20000:K)/64000) := by
    simpa using rational (K:=K) (-20000) (d:=64000) (by decide)
  have t4 : (rat (15720) 64000).Holds ((15720:K)/64000) := by
    simpa using rational (K:=K) (15720) (d:=64000) (by decide)
  have t5 : (rat (7728) 64000).Holds ((7728:K)/64000) := by
    simpa using rational (K:=K) (7728) (d:=64000) (by decide)
  have t6 : (rat (-10288) 64000).Holds ((-10288:K)/64000) := by
    simpa using rational (K:=K) (-10288) (d:=64000) (by decide)
  have z := (twoH.mul h).sub one
  rw [← polynomialEq]
  exact (t0.add (z.mul (t1.add (z.mul (t2.add (z.mul (t3.add (z.mul (t4.add (z.mul (t5.add (z.mul t6))))))))))))

/-- Both sign tests at a specified state, before using an upper guess for h.
  Here E excludes the nonpositive term proportional to g squared. -/
def target (w y h q g E B₀ ρ : K) : Prop :=
  let Eb := E-(150/1000)*y*g^2/h
  Eb-bonus w y q h ≤ 0 ∧ Eb+B₀/h-(75/1000)*y^2*w*ρ*(2-ρ)/h^2 ≤ 0

def signs (p : Clock K) (s : Point K) : Prop :=
  let r := s.r
  let w := s.w
  let y := s.y
  let v := p.v r
  let H := 1/(p.a+(1+r)*v)
  let X := (6*v)/(1+6*v)
  let e := (v*y)/w
  let F := 1-(1+r)*v
  let P := H+(3/8)*(y-F)
  let T := v*(p.U r+(3/8)*(y+min w (1-y)/2))
  let Q := r*v*(H^2-3/8)+(3/8)*w
  let g := max 0 (w+y-1)
  let d := -(3/1000)-(76/1000)*y
  let A := 45/1000-(191/1000)*X
  let B₀ := (1-y)*d
  let L := -B₀+w*(-d-(76/1000)*(1-y))
           -6*e*(1-X)^2*(1-y)*(A-(191/1000)*X)+X*(1-2*y)*A
  let E := Q-(994/1000)*P*T+(1570/1000)*v-bernstein y+L
  target w y s.h Q g E B₀ (g/w)

theorem weaken {w y h q g E B₀ ρ z G : K}
    (hh : 0 < h) (hw : 0 ≤ w) (hy : 0 ≤ y) (hd : w*h ≤ 2*y)
    (hb : B₀ ≤ 0) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (hz : 0 ≤ z) (hu : z ≤ 1/h) (hG : G ≤ bonus w y q h)
    (ok : let E₀ := E-(150/1000)*max (y*z) ((1/2)*w)*(g*g)
          E₀-G ≤ 0 ∧ E₀+B₀*z-(75/1000)*(y*y)*w*(z*z)*(ρ*(2-ρ)) ≤ 0) :
    target w y h q g E B₀ ρ := by
  have h₁ : max (y*z) ((1/2)*w) ≤ y/h := by
    apply max_le
    · simpa only [one_div,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hu hy
    · apply (le_div_iff₀ hh).mpr
      linarith only [hd]
  have h₂ : (150/1000)*max (y*z) ((1/2)*w)*(g*g) ≤ (150/1000)*y*g^2/h := by
    calc
      _ ≤ (150/1000)*(y/h)*(g*g) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (mul_self_nonneg g)
      _ = _ := by ring
  have h₃ : B₀/h ≤ B₀*z := by
    simpa only [one_div,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonpos_left hu hb
  have h₄ : (75/1000)*(y*y)*w*(z*z)*(ρ*(2-ρ)) ≤
      (75/1000)*y^2*w*ρ*(2-ρ)/h^2 := by
    have ha : 0 ≤ 2-ρ := by linarith only [hr']
    calc
      _ ≤ (75/1000)*(y*y)*w*(1/h*(1/h))*(ρ*(2-ρ)) := by gcongr
      _ = _ := by ring
  exact ⟨(sub_le_sub (sub_le_sub le_rfl h₂) hG).trans ok.1,
    (sub_le_sub (add_le_add (sub_le_sub le_rfl h₂) h₃) h₄).trans ok.2⟩


variable {p : Clock K} {s : Point K} {a : Box} {t : Table}

theorem shareH (hp : Regular p) (hs : Valid p s) {v w Y : B}
    (hv : v.Holds (p.v s.r)) (hw : w.Holds s.w) (hy : Y.Holds s.y) :
    ((share (v*Y) w).meet ⟨0,unit-v.lo⟩).Holds (p.v s.r*s.y/s.w) := by
  have h₀ := hp.pos _ hs.rp.le
  have hl := div_nonneg (mul_nonneg h₀ hs.yn) hs.wp.le
  have hu : p.v s.r*s.y/s.w ≤ 1-p.v s.r := by
    apply (div_le_iff₀ hs.wp).mpr
    linarith only [hs.mom1]
  apply ((hv.mul hy).share hw hl (hu.trans (sub_le_self _ h₀))).meet
  change val 0 ≤ _ ∧ _ ≤ val (unit-v.lo)
  rw [val_zero,val_sub,val_unit]
  exact ⟨hl,hu.trans (sub_le_sub le_rfl hv.1)⟩

theorem rightAndLeft (hp : Regular p) (ht : tableOK t = true) (hs : Valid p s)
    (ha : a.Holds s)
    (ok : let p' := residues a.b (a.b.disc t) a.w a.Y (a.b.avg t)
          p'.1.hi ≤ 0 ∧ p'.2.hi ≤ 0) : signs p s := by
  have hv := ha.r.discH hp ht
  have hr := ha.r.prodH hp ht
  have hu := ha.r.avgH hp ht
  have h₀ := hp.pos _ hs.rp.le
  have hH := hp.inverseH hs.rp.le hv hr
  have hf := one.sub (hv.add hr)
  have zid : p.v s.r+s.r*p.v s.r = (1+s.r)*p.v s.r := by ring
  rw [zid] at hH hf
  have hX := one.sub ((one.add (c6H.mul hv)).recip
    (show 1/16 ≤ 1+6*p.v s.r by linarith only [h₀]))
  have xid : 1-1/(1+6*p.v s.r) = (6*p.v s.r)/(1+6*p.v s.r) := by
    have hn : 0 < 1+6*p.v s.r := by positivity
    field_simp
    ring
  rw [xid] at hX
  have he := shareH hp hs hv ha.w ha.y
  have hP := hH.add (tauH.mul (ha.y.sub hf))
  have hδ := halfH.mul (ha.w.infB (one.sub ha.y))
  rw [show (1/2:K)*min s.w (1-s.y) = min s.w (1-s.y)/2 by ring] at hδ
  have hT := hv.mul (hu.add (tauH.mul (ha.y.add hδ)))
  have hQ := (hr.mul ((hH.mul hH).sub tauH)).add (tauH.mul ha.w)
  have hg := ((ha.w.add ha.y).sub one).pos
  have hlρ := div_nonneg (le_max_left (0:K) (s.w+s.y-1)) hs.wp.le
  have huρ : max 0 (s.w+s.y-1)/s.w ≤ 1 := by
    apply (div_le_iff₀ hs.wp).mpr
    rw [one_mul]
    exact max_le hs.wp.le (by linarith only [hs.yb])
  have hρ := hg.share ha.w hlρ huρ
  have hd := m3H.neg.sub (m76H.mul ha.y)
  have hA := m45H.sub (m191H.mul hX)
  have hB := (one.sub ha.y).mul hd
  have hL₁ := hB.neg.add (ha.w.mul (hd.neg.sub (m76H.mul (one.sub ha.y))))
  have hL₂ := ((((c6H.mul he).mul ((one.sub hX).mul (one.sub hX))).mul
    (one.sub ha.y)).mul (hA.sub (m191H.mul hX)))
  have hL₃ := (hX.mul (one.sub (twoH.mul ha.y))).mul hA
  have hL := (hL₁.sub hL₂).add hL₃
  obtain ⟨z,G,hz,hG,hz₀,hzu,hGu⟩ := boundsSound hp hs ha hv hQ
  have hE := (((hQ.sub ((m994H.mul hP).mul hT)).add
    (m1570H.mul hv)).sub (allowanceH ha.y)).add hL
  have hc := (m150H.mul ((ha.y.mul hz).supB (halfH.mul ha.w))).mul (hg.mul hg)
  have hE₀ := hE.sub hc
  have hok₀ := (hE₀.sub hG).nonpos ok.1
  have hlast := ((((m75H.mul (ha.y.mul ha.y)).mul ha.w).mul (hz.mul hz)).mul
    (hρ.mul (twoH.sub hρ)))
  have hok₁ := ((hE₀.add (hB.mul hz)).sub hlast).nonpos ok.2
  have hbn : (1-s.y)*(-(3/1000)-(76/1000)*s.y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.yb) (by linarith only [hs.yn])
  unfold signs
  dsimp only
  rw [pow_two,pow_two]
  exact weaken hs.hp hs.wp.le hs.yn hs.dist hbn hlρ huρ hz₀ hzu hGu ⟨hok₀,hok₁⟩

theorem passSound (hp : Regular p) (ht : tableOK t = true) (hs : Valid p s)
    (ha : a.Holds s) (ok : passed t a = true) : signs p s := by
  simp only [passed,notEmpty hs ha (ha.r.discH hp ht),Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq] at ok
  exact rightAndLeft hp ht hs ha ok

end Cert
