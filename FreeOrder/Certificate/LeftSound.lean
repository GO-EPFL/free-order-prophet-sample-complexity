import FreeOrder.Certificate.SwitchProof

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

variable {u f J : K}

theorem switchBoundSound (hp : Regular p) (ht : Inside t)
    {a b : A} (ha : A.At t a u) (hb : A.At t b f)
    (hl : 0 ≤ u) (hu : u ≤ 1) (hf : 0 ≤ f) :
    A.At t (switchBound a b) (sw p u f) := by
  have hh := sInvSound ht ((A.one.add (A.ballAt hp.alphaH)).sub ha) (Hpos hp hu)
  have h := ((((hh.mul hh ht).sub constTau).mul hb ht).mul
    (A.ballAt (tauH.flip (by decide))) ht)
  exact h.squash ht (h.box ht) (weightNN hp hl hu hf)

theorem shrinkSound {a : B} (ha : a.Holds u) (hu : 0 ≤ u) :
    (C 1-(C 1+a.pos).recip).Holds (shrink u) := by
  have h := ha.pos
  rw [max_eq_right hu] at h
  rw [← shrinkEq hu]
  exact one.sub ((one.add h).recip (by linarith only [hu]))

theorem mBoundSound (hp : Regular p) {a b : B} (ha : a.Holds u) (hb : b.Holds f)
    (hl : 0 ≤ u) (hu : u ≤ 1) (hf : 0 ≤ f) :
    (mBound a b).Holds (sw p u f) := by
  have hh := ((one.add hp.alphaH).sub (ha.pct hl hu)).recip
    (le_trans (by norm_num) (Hpos hp hu))
  exact shrinkSound ((((hh.mul hh).sub tauH).mul hb).mul
    (tauH.flip (by decide))) (weightNN hp hl hu hf)

theorem leftSound (hp : Smooth p log) (hc : Reliable c p log)
    (hs : Admissible p s) (hl : Tracks p j l s)
    (ht : Inside t) (hx : Joint t p j x s) {d : A} (hd : A.At t d (s.d p))
    (hj : Saving p s J) (h : s.d p < F p s.R) :
    ∃ q : K, 0 ≤ q ∧ q ≤ J ∧ A.At t (left c l x d) q := by
  unfold left
  dsimp only
  split
  · rename_i he
    refine ⟨leftSaving p s,leftNN hp hs h,hj.low h,?_⟩
    obtain ⟨hd',hf,hb,hu⟩ := leftAssume hp hs h
    have hR := hx.r.sub hx.h
    have hg := (FLinearSound hp hc ht hR hl.R hl.rankR.lo).sub hd
    have hz := vLinearSound hp hc ht hR hl.R hl.rankR.lo
    have hf' := hd.mul ((hR.mul (A.one.sub hz) ht).inverse ht
      (hl.R.mul (one.sub hl.z)) he) ht
    obtain ⟨hm,hw⟩ := argumentUnit hp.toRegular hs.dNonneg hb hu hf
    have h₁ := switchBoundSound hp.toRegular ht hd hf' hs.dNonneg hd' hf
    have h₂ := (switchBoundSound hp.toRegular ht (hd.add (hg.mul h₁ ht))
      hf' hm.1 hm.2 hf).times 2
    rw [Int.cast_ofNat] at h₂
    have h₃ := hd.add (hg.mul ((A.one.add h₂).mul (A.ballAt thirdH) ht) ht)
    exact tauAmount ht ((hg.mul hg ht).mul
      (switchBoundSound hp.toRegular ht h₃ hf' hw.1 hw.2 hf) ht)
  · exact ⟨0,le_rfl,hj.nn,A.zero⟩

theorem halfTau : (half*tau).Holds (((3:K)/8)/2) := by
  rw [show ((3:K)/8)/2 = (1/2)*(3/8) by ring]
  exact halfH.mul tauH

theorem leftBSound (hp : Smooth p log) (hs : Admissible p s) (hl : Tracks p j l s)
    (hj : Saving p s J) (h : s.d p < F p s.R) :
    ∃ q : K, 0 ≤ q ∧ q ≤ J ∧ (leftB l).Holds q := by
  unfold leftB
  dsimp only
  split
  · rename_i he
    refine ⟨leftSaving p s,leftNN hp hs h,hj.low h,?_⟩
    obtain ⟨hd',hf,hb,hu⟩ := leftAssume hp hs h
    have hf' := hl.d.mul ((hl.R.mul (one.sub hl.z)).flip he)
    have hg := hl.Fz.sub hl.d
    obtain ⟨hm,hw⟩ := argumentUnit hp.toRegular hs.dNonneg hb hu hf
    have h₁ := mBoundSound hp.toRegular hl.d hf' hs.dNonneg hd' hf
    have h₂ := mBoundSound hp.toRegular (hl.d.add (hg.mul h₁)) hf' hm.1 hm.2 hf
    have h₃ := hl.d.add (hg.mul ((one.add (twoH.mul h₂)).mul thirdH))
    have ht := (halfTau.mul (hg.mul hg)).mul (mBoundSound hp.toRegular h₃ hf' hw.1 hw.2 hf)
    rw [mul_assoc] at ht
    exact ht
  · exact ⟨0,le_rfl,hj.nn,zero⟩

end Cert.Large
