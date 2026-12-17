import FreeOrder.Certificate.ClockFacts

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K}

theorem halfH : half.Holds (1/2:K) := by
  simpa [half] using rational (K:=K) 1 (d:=2) (by decide)

theorem thirdH : (rat 1 3).Holds (1/3:K) := by
  simpa using rational (K:=K) 1 (d:=3) (by decide)

theorem sixthH : (rat 1 6).Holds (1/6:K) := by
  simpa using rational (K:=K) 1 (d:=6) (by decide)

theorem quarterH : (rat 1 4).Holds (1/4:K) := by
  simpa using rational (K:=K) 1 (d:=4) (by decide)

theorem logCoreSound {x : K} {b : B} (hb : b.Holds x) (j n : Nat) :
    (logCore b j n).Holds (oddTerms x j n) := by
  induction n generalizing j with
  | zero => exact zero
  | succ n ih =>
    have h : (rat 1 (2*(j:Int)+1)).Holds (1/(2*(j:K)+1)) := by
      have h₀ : 0 < 2*(j:Int)+1 := by omega
      simpa using rational (K:=K) 1 h₀
    exact h.add (hb.mul (ih _))

theorem logSound (hp : Smooth p log) {x : K} {b : B}
    (hb : b.Holds x) (hl : 1/33 ≤ x) (hu : x ≤ 1) (h₀ : 0 ≤ b.lo) :
    (logBound b).Holds (-log x) := by
  have hd : 0 < (C 1+b).lo := by
    change 0 < 1*unit+b.lo
    have h₁ : 0 < unit := by decide
    omega
  have h := (one.sub hb).mul ((one.add hb).flip hd)
  rw [← div_eq_mul_one_div] at h
  have hf := (twoH.mul h).mul (logCoreSound (h.mul h) 0 128)
  let t := (1-x)/(1+x)
  let l := 2*t*oddTerms (t*t) 0 128
  have hq : (rat 1 10000000).Holds ((1:K)/10000000) := by
    simpa using rational (K:=K) 1 (d:=10000000) (by decide)
  have htail : (⟨0,(rat 1 10000000).hi⟩:B).Holds (-log x-l) := by
    have hlow : l ≤ -log x := (hp.logs x hl hu).1
    have hhigh : -log x ≤ l+(1:K)/10000000 :=
      (hp.logs x hl hu).2.trans (add_le_add le_rfl (by
        rw [show (257:Nat) = 128+129 by decide,pow_add]
        norm_num))
    refine ⟨?_, (show -log x-l ≤ 1/10000000 by linarith only [hhigh]).trans hq.2⟩
    change val 0 ≤ _
    rw [val_zero]
    exact sub_nonneg.mpr hlow
  have H := hf.add htail
  change (logBound b).Holds (l+(-log x-l)) at H
  rwa [add_sub_cancel] at H

def Deals (a : Sample) (p : Clock K) (log : K → K) (r : K) : Prop :=
  a.v.Holds (p.v r) ∧ a.phi.Holds (φ p r) ∧ a.dphi.Holds (dφ p r) ∧
  a.psi.Holds (ψ p log r) ∧ a.sinc.Holds (sinc p r) ∧ a.th.Holds (th p r)

theorem invExp (hp : Smooth p log) {r : K} (hr : 0 ≤ r) {E : B}
    (he : E.Holds (expP p r)) (hE : 0 < E.lo) :
    E.flip.pct.Holds (p.v r) := by
  have hv := he.flip hE
  simp only [expP,one_div,inv_inv] at hv
  exact hv.pct (hp.pos r hr) (vLe hp.toRegular hr)

theorem cookGood (hp : Smooth p log) {i : Nat} {E U : B}
    (hi : i ≤ emax) (he : E.Holds (expP p (val (knot i)))) (hE : 0 < E.lo) :
    Deals (cook i E U) p log (val (knot i)) := by
  have hv := invExp hp (knotNonneg _) he hE
  by_cases h₀ : i = 0
  · subst i
    rw [knotValue,Nat.cast_zero,zero_div] at hv ⊢
    unfold Deals
    rw [cook,if_pos rfl]
    simp only [φ,dφ,ψ,th,sinc,if_true,hp.start,one_add_one_eq_two]
    rw [hp.start] at hv
    exact ⟨hv,halfH,sixthH,zero,one,halfH⟩
  let r : K := val (knot i)
  let b := pt (knot i)
  have h₁ : 0 < knot i := by
    unfold knot
    exact mul_pos (by omega) (by decide)
  have hr : 0 < r := positiveVal h₁
  have h₂ : r ≤ 32 := by
    unfold r
    rw [knotValue]
    have hmax : (i:K) ≤ 131072 := by exact_mod_cast (show i ≤ 131072 from hi)
    linarith only [hmax]
  have hb : b.Holds r := point _
  have ht := hb.flip h₁
  have hf : ((E-C 1-b)*b.flip*b.flip).Holds (φ p r) := by
    rw [φ,if_neg hr.ne']
    simpa only [div_eq_mul_inv,one_mul] using (((he.sub one).sub hb).mul ht).mul ht
  have hd := ((one.add ((hb.sub twoH).mul hf)).mul ht)
  have hd' : dφ p r = (1+(r-2)*φ p r)*(1/r) := by
    rw [dφ,if_neg hr.ne',div_eq_mul_one_div]
  rw [← hd'] at hd
  have he' := hp.dRange r hr.le
  have hdLo := thirdH.mul hf
  have hdHi := (thirdH.add hb).mul hf
  let fi := (E-C 1-b)*b.flip*b.flip
  have hd₀ := hd.meet (show (⟨(rat 1 3*fi).lo,((rat 1 3+b)*fi).hi⟩:B).Holds (dφ p r) from
    ⟨hdLo.1.trans he'.1,he'.2.trans hdHi.2⟩)
  let S := ((C 1-E.flip.pct)*b.flip).pct
  have hslo : 1/33 ≤ sinc p r := by
    apply le_trans _ (hp.sincLo _ hr.le)
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [h₂])
  have hshi : sinc p r ≤ 1 :=
    (hp.sincDown 0 _ le_rfl hr.le).trans_eq (by simp [sinc])
  have hs : S.Holds (sinc p r) := by
    have h := (one.sub hv).mul ht
    rw [← div_eq_mul_one_div,← show sinc p r = (1-p.v r)/r by rw [sinc,if_neg hr.ne']] at h
    exact h.pct (le_trans (by norm_num) hslo) hshi
  have hh : 0 < (C 1+E.flip.pct).lo := by
    change 0 < 1*unit+max 0 E.flip.lo
    have hq : 0 < unit := by decide
    omega
  have hth := hs.mul ((one.add hv).flip hh)
  rw [← div_eq_mul_one_div] at hth
  have hL := hb.mul hf
  let L := b*((E-C 1-b)*b.flip*b.flip)
  have hP := hp.psiRange r hr.le
  have hZ : (⟨0,(half*L).hi⟩:B).Holds (ψ p log r) :=
    ⟨by change val 0 ≤ _; rw [val_zero];exact hP.1,
      hP.2.trans (halfH.mul hL).2⟩
  unfold Deals
  rw [cook,if_neg h₀]
  refine ⟨hv,hf,hd₀,?_,hs,hth⟩
  change (if 0 < L.lo then (((C 1+L)*(b-logBound S)*L.flip)-C 1).meet _ else _).Holds
    (ψ p log r)
  split
  · rename_i hL₀
    have hS : 0 ≤ S.lo := le_max_left _ _
    have hlog := logSound hp hs hslo hshi hS
    have hx := (((one.add hL).mul (hb.sub hlog)).mul (hL.flip hL₀)).sub one
    have heq : ψ p log r = (1+r*φ p r)*(r - -log (sinc p r))*(1/(r*φ p r))-1 := by
      rw [ψ,if_neg hr.ne',ell,sub_neg_eq_add,div_eq_mul_one_div]
    rw [← heq] at hx
    exact hx.meet hZ
  · exact hZ
end Cert.Large
