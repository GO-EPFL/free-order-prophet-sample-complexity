import FreeOrder.Certificate.LinearSound

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace State
def head (s : State K) (p : Clock K) := H p (F p s.r)
def tariff (s : State K) (p : Clock K) (j : Kind) :=
  s.head p+(3/8)*(s.Y j-F p s.r)
def X (s : State K) (p : Clock K) := (6*p.v s.r)/(1+6*p.v s.r)
def U (s : State K) := s.h/(1+s.h)
def L (s : State K) (p : Clock K) := s.w p/(1+s.w p)
def g (s : State K) (p : Clock K) (j : Kind) := max 0 (s.Y j+s.w p-1)
def rho (s : State K) (p : Clock K) (j : Kind) := s.g p j/s.w p
def prob (s : State K) (p : Clock K) := 1-p.v s.h
end State

structure Joint (t : Four K) (p : Clock K) (j : Kind) (x : Vars) (s : State K) : Prop where
  r : A.At t x.r s.r
  a : A.At t x.a s.a
  k : A.At t x.k s.k
  h : A.At t x.h s.h
  w : A.At t x.w (s.w p)
  Y : A.At t x.Y (s.Y j)
  e : A.At t x.e (s.e j)
  v : A.At t x.v (p.v s.r)
  F : A.At t x.F (F p s.r)
  H : A.At t x.H (s.head p)
  P : A.At t x.P (s.tariff p j)
  ph : A.At t x.ph (φ p s.h)

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

omit [IsStrictOrderedRing K] in
theorem Tracks.posInv (hl : Tracks p j l s) :
    0 < (C 1+alpha-l.F).lo := by
  change 0 < 1*unit+alpha.lo-l.F.hi
  have h := hl.unitF.2
  have ht : 0 < alpha.lo := by decide
  omega

theorem Tracks.invH (hl : Tracks p j l s) (hp : Regular p) :
    (C 1+alpha-l.F).flip.Holds (s.head p) :=
  ((one.add hp.alphaH).sub hl.F).flip hl.posInv

theorem Tracks.priceH (hl : Tracks p j l s) (hp : Regular p) :
    (MRange l.F+tau*l.Y).Holds (s.tariff p j) := by
  have ht := (MRangeSound hp hl.F hl.unitF.1 hl.unitF.2).add (tauH.mul hl.Y)
  have h : s.tariff p j = priceF p (Cert.Large.F p s.r)+3/8*s.Y j := by
    unfold State.tariff State.head priceF
    ring
  rw [h]
  exact ht

theorem Admissible.Pnonneg (hs : Admissible p s) (hp : Smooth p log) (hm : Mode j s) :
    0 ≤ s.tariff p j := by
  obtain ⟨h₁,h₂⟩ := F_unit hp hs.rp.le
  have h : (7/10:K) ≤ s.head p := Hmin hp.toRegular h₁ h₂
  unfold State.tariff
  linarith only [h,h₂,(hs.Yunit hm).1]

theorem bracket (a : B) {r : K} (ha : a.Holds r) (h : Interior a) :
    0 ≤ a.mid ∧ a.mid ≤ 24*unit := by
  have h₁ := orderOk ha
  have h₂ := h.lo
  have h₃ := h.hi
  unfold mid
  omega

theorem varsSound (hp : Smooth p log) (hc : Reliable c p log) (hs : Admissible p s)
    (hl : Tracks p j l s) (hvEq : l.v = vRange c l.box.r) :
    ∃ t : Four K, Inside t ∧ Joint t p j (vars c j l) s ∧
      (vars c j l).r.c = l.box.r.mid := by
  obtain ⟨u,ht,hr,ha,hk,hb⟩ := param hl.box.r hl.box.a hl.box.k hl.box.u
  let k := A.varZ l.box.k
  let m := A.varU l.box.b
  let Y := if j = .small then (m*k).thin l.Y else if j.pre then m else A.C 1
  let e := if j = .small then m else (Y*k.inverse l.box.k).thin l.e
  have hh := (ha.mul hk ht).thin hl.h
  have hr₀ := hl.box.r.midH
  have hm := (bracket l.box.r hl.box.r hl.box.rank).1
  have hr' := loReal hr₀ hl.box.rank.lo
  obtain ⟨u₁,h₁,h₂,he⟩ := hp.mvV _ _ hs.rp.le hr'
  have hv := hr.approx ht (vPointSound hp hc hm)
    (vRangeSound hp hc (between hl.box.r hr₀ h₁ h₂) hl.box.rank.lo).neg
  erw [← he] at hv
  rw [← hvEq] at hv
  have hw := (hv.mul hk ht).thin hl.w
  obtain ⟨u₂,h₃,h₄,hf⟩ := hp.mvF _ _ hs.rp.le hr'
  have hg := between hl.box.r hr₀ h₃ h₄
  have hF := hr.approx ht (FPointSound hp hc hm)
    (hg.mul (vRangeSound hp hc hg hl.box.rank.lo))
  erw [← hf] at hF
  rw [← hvEq] at hF
  have hY : A.At u Y (s.Y j) := by
    unfold Y
    split
    · rename_i hj
      subst j
      have hu := hb.mul hk ht
      have h₀ : s.b .small*s.k = s.Y .small := div_mul_cancel₀ _ hs.kPos.ne'
      rw [h₀] at hu
      exact hu.thin hl.Y
    · rename_i hn
      unfold State.Y
      split
      · simpa only [State.b,if_neg hn] using hb
      · exact A.one
  have he' : A.At u e (s.e j) := by
    unfold e
    split
    · rename_i hj
      subst j
      exact hb
    · rename_i hn
      have ht' := hY.mul (hk.inverse ht hl.box.k (hl.box.kPos hn)) ht
      rw [← div_eq_mul_one_div] at ht'
      exact ht'.thin hl.e
  have hH := ((A.one.add (A.ballAt hp.toRegular.alphaH)).sub hF).inverse ht
    ((one.add hp.toRegular.alphaH).sub hl.F) hl.posInv
  have hP := hH.add (mulTau ht (hY.sub hF))
  have hph := phiLinearSound hp hc ht hh hl.h hl.rankH
  exact ⟨u,ht,⟨hr,ha,hk,hh,hw,hY,he',hv,hF,hH,hP,hph⟩,rfl⟩

end Cert.Large
