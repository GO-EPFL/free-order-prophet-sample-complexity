import FreeOrder.Certificate.PanelBridge

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

variable {f : Panel}

theorem boundTwice (hp : Smooth p log) {r b : K} (hr : 0 ≤ r) (h : p.v r ≤ b) :
    p.v (2*r) ≤ b^2 := by
  have h₀ := hp.pos _ hr
  rw [two_mul,hp.prod r r hr hr,pow_two]
  exact mul_le_mul h h h₀ (h₀.trans h)

theorem terminal (hp : Smooth p log) : p.v 24 ≤ 4/100000000000 := by
  have h := (hp.Taylor (3/32) (by norm_num)).2
  have h₁ := boundTwice hp (by norm_num) h
  have h₂ := boundTwice hp (by norm_num) h₁
  have h₃ := boundTwice hp (by norm_num) h₂
  have h₄ := boundTwice hp (by norm_num) h₃
  have h₅ := boundTwice hp (by norm_num) h₄
  have h₆ := boundTwice hp (by norm_num) h₅
  have h₇ := boundTwice hp (by norm_num) h₆
  have h₈ := boundTwice hp (by norm_num) h₇
  norm_num at h₈
  exact h₈.trans (by norm_num)

theorem penUnit (hf : f.Good K) {y : K} (hl : 0 ≤ y) (hu : y ≤ 1) :
    0 ≤ f.pen y ∧ f.pen y ≤ 1 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hf.Q
  have h := hf.Qcap
  unfold Panel.pen
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ val f.q0+1*(val f.q1+1*(val f.q2+1*val f.q3)) := by gcongr
    _ ≤ (1:K) := by linarith only [h]

theorem units (hr : Rank p s) :
    (0 ≤ s.X p ∧ s.X p ≤ 1) ∧ (0 ≤ s.U ∧ s.U ≤ 1) ∧ (0 ≤ s.L p ∧ s.L p ≤ 1) :=
  ⟨shrinkUnit (mul_nonneg (by norm_num) hr.vp.le),shrinkUnit hr.hp.le,shrinkUnit hr.wp.le⟩

/-- Uniform endpoint bound for the shifted polynomials. -/
def endpoint (v : K) := 24*v*500*80+6*v*5+24*v^2*500^2
def rest (v : K) := 301*v^2*500*(9+(3/8)*500)

theorem endBound (hp : Smooth p log) (hs : Admissible p s) (hm : Mode j s)
    (hf : f.Good K) (he : s.r = 24) :
    |(panelData f p s j).potential p s j| ≤ endpoint (p.v 24) := by
  have hr := hs.rank hp
  obtain ⟨hX,hu,hl⟩ := units hr
  obtain ⟨hy,hy'⟩ := hs.Yunit hm
  obtain ⟨hb,ha⟩ := f.control hX.1 hX.2 hy hy' hu.1 hu.2 hl.1 hl.2 hf.Bcap hf.Acap
  obtain ⟨hq,hq'⟩ := penUnit hf hy hy'
  have hv := hr.vp
  have hw := hr.wp
  have hh := hr.hp
  have h₁ : s.w p ≤ 24*p.v s.r*500 := by
    rw [State.w]
    linarith only [mul_le_mul_of_nonneg_left hs.kMax hv.le]
  have h₂ : s.X p ≤ 6*p.v s.r := by
    exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
  have h₃ : s.g p j ≤ s.w p := max_le hw.le (by linarith only [hy'])
  have h₄ : s.w p/s.h ≤ p.v s.r*500 := by
    rw [hr.ratio]
    apply (div_le_iff₀ hr.ap).mpr
    linarith only [mul_le_mul_of_nonneg_left hs.aMin hv.le]
  have hg : 0 ≤ s.g p j := le_max_left _ _
  have h₅ : f.pen (s.Y j)*(s.g p j)^2/s.h ≤ 24*(p.v s.r)^2*500^2 := by
    calc
      _ ≤ 1*(s.w p)^2/s.h := by gcongr
      _ = s.w p*(s.w p/s.h) := by ring
      _ ≤ (24*p.v s.r*500)*(p.v s.r*500) := by gcongr
      _ = _ := by ring
  have hx := hX.1
  unfold Data.potential
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  dsimp only [panelData]
  rw [abs_mul,abs_mul (s.X p*s.Y j),abs_of_pos hw,abs_of_nonneg (mul_nonneg hx hy),
    abs_of_nonneg (show 0 ≤ f.pen (s.Y j)*(s.g p j)^2/s.h by positivity),← he]
  exact add_le_add (add_le_add (mul_le_mul h₁ hb (abs_nonneg _) (by positivity))
    (mul_le_mul ((mul_le_of_le_one_right hx hy').trans h₂) ha (abs_nonneg _)
      (by positivity))) h₅

theorem headBound (hp : Regular p) {r η : K} (hr : 24 ≤ r) (he : η ≤ 4)
    (h : F p r ≤ 1) : H p (F p r)^2-3/8+η/r ≤ 9 := by
  have hr₀ : 0 < r := by linarith only [hr]
  have hη : η/r ≤ 1/6 := (div_le_iff₀ hr₀).mpr (by linarith only [he,hr])
  have hp₀ : 0 < 1+p.a-F p r := lt_of_lt_of_le (by norm_num) (Hpos hp h)
  have hH : H p (F p r) ≤ 3 := Hmax hp h
  have hh : 0 ≤ H p (F p r) := div_nonneg zero_le_one hp₀.le
  have hH' : H p (F p r)^2 ≤ 3^2 := by gcongr
  linarith only [hH',hη]

theorem allowance (hp : Smooth p log) : endpoint (p.v 24)+rest (p.v 24) < 1/20000 := by
  have h₀ := hp.pos 24 (by norm_num)
  have h := terminal hp
  calc
    _ ≤ endpoint (4/100000000000 : K)+rest (4/100000000000 : K) := by
      unfold endpoint rest
      gcongr
    _ < _ := by norm_num [endpoint,rest]

theorem netLarge (hp : Smooth p log) (hf : f.Good K) :
    1/2000 < f.credit-endpoint (p.v 24)-rest (p.v 24) := by
  linarith only [hf.paid,allowance hp]

end Cert.Large
