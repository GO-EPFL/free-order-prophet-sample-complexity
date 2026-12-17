import FreeOrder.Certificate.FutureSound

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

theorem termsNN {z : K} (hz : 0 ≤ z) (j n : Nat) : 0 ≤ oddTerms z j n := by
  induction n generalizing j with
  | zero => exact le_rfl
  | succ n ih =>
    rw [oddTerms]
    exact add_nonneg (by positivity) (mul_nonneg hz (ih _))

theorem psiCap (hp : Smooth p log) {h : K} (hh : 0 < h) (hu : h ≤ 24) :
    ψ p log h ≤ h := by
  by_cases hl : ell p h ≤ h
  · exact (hp.psiRange _ hh.le).2.trans (by linarith only [hl,hh])
  have hs : 1/33 ≤ sinc p h := (one_div_le_one_div_of_le
    (by positivity) (show 1+h ≤ 33 by linarith only [hu])).trans (hp.sincLo h hh.le)
  have ht := hp.sincDown 0 h le_rfl hh.le
  rw [show sinc p 0 = 1 by simp [sinc]] at ht
  have hlog := (hp.logs _ hs ht).1
  have h₀ : 0 < 1+sinc p h := by linarith only [hs]
  have he : 0 ≤ -log (sinc p h) := (mul_nonneg
    (mul_nonneg (by norm_num : (0:K) ≤ 2) (div_nonneg (sub_nonneg.mpr ht) h₀.le))
    (termsNN (mul_self_nonneg _) 0 128)).trans hlog
  have hL := lt_of_lt_of_le hh (le_of_not_ge hl)
  unfold ψ
  rw [if_neg hh.ne',sub_le_iff_le_add]
  apply (div_le_iff₀ hL).mpr
  linarith only [mul_nonneg (add_nonneg zero_le_one hL.le) he, hl]

/-- The signed expression whose positive part is the threshold correction. -/
def signedLag (p : Clock K) (log : K → K) (s : State K) (j : Kind) :=
  let d := s.r-ψ p log s.h
  let Hs := 1/(1+p.a-F p s.r+p.v s.r*ell p s.h*d)
  let dm := (s.head p*Hs-3/8)*p.v s.r*φ p s.h*d
  let q := if j.pre then (3/8)*(s.w p*φ p s.h) else 0
  dm+q-s.tariff p j*s.tariff p j*p.v s.r*ell p s.h

theorem lagSound (hp : Smooth p log) (hc : Reliable c p log)
    (hs : Admissible p s) (hl : Tracks p j l s)
    (ht : Inside t) (hx : Joint t p j x s) :
    A.At t (lag c j l x) (signedLag p log s j) := by
  have hd := hx.r.sub (psiLinearSound hp hc ht hx.h hl.h hl.rankH)
  have hL := (hx.h.mul hx.ph ht).thin hl.L
  have h₀ := (Hpos hp.toRegular (F_unit hp hs.rp.le).2)
  have hv := hp.pos _ hs.rp.le
  have hL₀ : 0 ≤ s.h*φ p s.h := mul_nonneg hs.hp.le (phiPos hp hs.hp.le).le
  have hc₀ := sub_nonneg.mpr ((psiCap hp hs.hp (hs.hCap.trans hs.rMax)).trans hs.hCap)
  have h := (((A.one.add (A.ballAt hp.toRegular.alphaH)).sub hx.F).add
    ((hx.v.mul hL ht).mul hd ht))
  have hi := sInvSound ht h (le_add_of_le_of_nonneg h₀
    (mul_nonneg (mul_nonneg hv hL₀) hc₀))
  have hdm := ((((hx.H.mul hi ht).sub constTau).mul hx.v ht).mul hx.ph ht).mul hd ht
  have he : A.At t (if j.pre then A.scale tau.lo (x.w*x.ph) else A.C 0)
      (if j.pre then (3/8)*(s.w p*φ p s.h) else 0) := by
    split
    · exact mulTau ht (hx.w.mul hx.ph ht)
    · exact A.zero
  exact (hdm.add he).sub (((hx.P.mul hx.P ht).mul hx.v ht).mul hL ht)

end Cert.Large
