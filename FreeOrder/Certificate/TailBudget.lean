import FreeOrder.Certificate.PostCap

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

theorem discount (hp : Smooth p log) {d : K} (hd : 0 ≤ d) :
    (1+d+d^2/2)*p.v d ≤ 1 := by
  rcases hd.eq_or_lt with he|h
  · rw [← he,hp.start]; norm_num
  have hi := phiHalf hp hd
  rw [φ,if_neg h.ne',le_div_iff₀ h,le_div_iff₀ h,expP] at hi
  apply (le_div_iff₀ (hp.strict _ hd)).mp
  linarith only [hi]

theorem powerDecay (hp : Smooth p log) {u : K} (ht : 12 ≤ u) :
    u^3*p.v (2*u) ≤ 12^3*p.v 24 := by
  let d := u-12
  have hd : 0 ≤ d := sub_nonneg.mpr ht
  have hu : 0 ≤ u := by linarith only [ht]
  have hv := hp.pos _ hd
  have hd' := discount hp hd
  have h₀ : u^3 ≤ 12^3*(1+d+d^2/2)^2 := by
    rw [show u = 12+d by unfold d; ring]
    linarith only [hd,sq_nonneg d,pow_nonneg hd 3,pow_nonneg hd 4]
  have h₁ : u^3*(p.v d)^2 ≤ 12^3 := by
    have h₂ : ((1+d+d^2/2)*p.v d)^2 ≤ 1^2 := by gcongr
    linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (p.v d)),h₂]
  have he : p.v (2*u) = p.v 24*((p.v d)^2) := by
    rw [show 2*u = 24+(d+d) by unfold d;ring,hp.prod 24 _ (by norm_num) (by positivity),
      hp.prod d d hd hd,pow_two]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right h₁ (hp.pos 24 (by norm_num))]

def tailInt (p : Clock K) (a : K) :=
  let u := cutoffT a
  p.v (2*u)/a*((9/2)*u^2+(11/2)*u+11/4)

theorem smallTail (hp : Smooth p log) {a : K} (ha : 0 < a) (hb : a ≤ 1/500) :
    tailInt p a < 1/50000 := by
  let u := cutoffT a
  have ht : 12 ≤ u := (le_div_iff₀ ha).mpr (by linarith only [hb])
  have hn : 0 ≤ u := le_trans (by norm_num) ht
  have hv := hp.pos (2*u) (by positivity)
  have h : (9/2)*u^2+(11/2)*u+11/4 ≤ 5*u^2 := by
    linarith only [mul_le_mul_of_nonneg_right ht hn,ht]
  have h₂ := powerDecay hp ht
  have h₃ := terminal hp
  calc
    _ ≤ p.v (2*u)/a*(5*u^2) := mul_le_mul_of_nonneg_left h (div_nonneg hv ha.le)
    _ = (1000/24)*5*(u^3*p.v (2*u)) := by unfold u cutoffT;ring
    _ ≤ (1000/24)*5*(12^3*(4/100000000000)) := by
      exact mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₃
        (by norm_num))) (by norm_num)
    _ < _ := by norm_num

def netFixed : K := (1570/1000)/4-(825+545+2+447+177+323+350)/(1000*7)
theorem netSmall (hp : Smooth p log) {a : K} (ha : 0 < a) (hb : a ≤ 1/500) :
    1/2000 < netFixed-tailInt p a := by
  unfold netFixed
  linarith only [smallTail hp ha hb]

end Cert.Large
