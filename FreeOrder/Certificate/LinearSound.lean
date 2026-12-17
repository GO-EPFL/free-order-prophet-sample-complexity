import FreeOrder.Certificate.RegionSound
import FreeOrder.Certificate.StorageI

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {r x : K} {b : B} {a : A}

omit [IsStrictOrderedRing K] in
theorem between {q : K} (hr : b.Holds r) (hx : b.Holds x)
    (hl : min r x ≤ q) (hu : q ≤ max r x) : b.Holds q :=
  ⟨(le_min hr.1 hx.1).trans hl,hu.trans (max_le hr.2 hx.2)⟩

theorem adj (hb : b.Holds r) {q : Int} {z : K}
    (hl : min r (val q) ≤ z) (hu : z ≤ max r (val q)) :
    (b.hull (pt q)).Holds z := between hb.hullL (point _).hullR hl hu

theorem hullI (h : Interior b) {m : Int} (hl : 0 ≤ m) (hu : m ≤ 24*unit) :
    Interior (b.hull (pt m)) :=
  ⟨le_min h.lo hl,max_le h.hi hu⟩

theorem vLinearSound (hp : Smooth p log) (hc : Reliable c p log) (ht : Inside t)
    (ha : A.At t a r) (hb : b.Holds r) (hl : 0 ≤ b.lo) :
    A.At t (vLinear c a b) (p.v r) := by
  unfold vLinear
  split
  · rename_i hm
    obtain ⟨z,h₁,h₂,he⟩ := hp.mvV _ _ (loReal hb hl)
      (show (0:K) ≤ val a.c by simpa using val_mono (K:=K) hm)
    rw [he]
    exact ha.approx ht (vPointSound hp hc hm)
      (vRangeSound hp hc (adj hb h₁ h₂) (le_min hl hm)).neg
  · exact A.ballAt (vRangeSound hp hc hb hl)

theorem FLinearSound (hp : Smooth p log) (hc : Reliable c p log) (ht : Inside t)
    (ha : A.At t a r) (hb : b.Holds r) (hl : 0 ≤ b.lo) :
    A.At t (FLinear c a b) (F p r) := by
  unfold FLinear
  split
  · rename_i hm
    obtain ⟨z,h₁,h₂,he⟩ := hp.mvF _ _ (loReal hb hl)
      (show (0:K) ≤ val a.c by simpa using val_mono (K:=K) hm)
    rw [he]
    have hz := adj hb h₁ h₂
    exact ha.approx ht (FPointSound hp hc hm)
      (hz.mul (vRangeSound hp hc hz (le_min hl hm)))
  · exact A.ballAt (FRangeSound hp hc hb hl)

theorem phiLinearSound (hp : Smooth p log) (hc : Reliable c p log) (ht : Inside t)
    (ha : A.At t a r) (hb : b.Holds r) (hr : Interior b) :
    A.At t (phiLinear c a b) (φ p r) := by
  unfold phiLinear
  split
  · rename_i hm
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hm
    obtain ⟨z,h₁,h₂,he⟩ := hp.mvPhi _ _ (loReal hb hr.lo)
      (show (0:K) ≤ val a.c by simpa using val_mono (K:=K) hm.1)
    rw [he]
    have hi := hullI hr hm.1 hm.2
    exact ha.approx ht (fPointSound hp hc hm.1 hm.2)
      (incSound (adj hb h₁ h₂) hi.lo hi.hi hp.dRise (fun i h => (hc i h).dphi))
  · exact A.ballAt (fRangeSound hp hc hb hr)

theorem psiLinearSound (hp : Smooth p log) (hc : Reliable c p log) (ht : Inside t)
    (ha : A.At t a r) (hb : b.Holds r) (hr : Interior b) :
    A.At t (psiLinear c a b) (ψ p log r) := by
  have hg := incSound (q:=Sample.psi) hb hr.lo hr.hi hp.psiRise
    (fun i h => (hc i h).psi)
  unfold psiLinear
  dsimp only
  split
  · rename_i hm
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hm
    obtain ⟨z,d,h₁,h₂,h₃,h₄,he⟩ := hp.mvPsi _ _ (loReal hb hr.lo)
      (show (0:K) ≤ val a.c by simpa using val_mono (K:=K) hm.1)
    have hi := hullI hr hm.1 hm.2
    have hs := incSound (q:=Sample.psi) (point (K:=K) a.c) hm.1 hm.2 hp.psiRise
      (fun i h => (hc i h).psi)
    have hz := adj hb h₁ h₂
    have hz₀ := loReal hz hi.lo
    have hf := fRangeSound hp hc hz hi
    have hdf := incSound (c:=c) (q:=Sample.dphi) hz hi.lo hi.hi hp.dRise
      (fun i h => (hc i h).dphi)
    have hL := (hz.mul hf).pos
    rw [max_eq_right (mul_nonneg hz₀ (phiPos hp hz₀).le)] at hL
    have hlow : ∀ x : B, 0 < (C 1+x.pos).lo := by
      intro x
      change 0 < 1*unit+max (0*unit) x.lo
      have hu : 0 < unit := by decide
      omega
    have hd := halfH.mul ((one.add hL).flip (hlow _))
    let q := b.hull (pt a.c)
    let slope : B := ⟨(half*(C 1+(q*fRange c q).pos).flip).lo,half.hi⟩
    have hd' : slope.Holds d := ⟨hd.1.trans h₃,h₄.trans halfH.2⟩
    apply A.At.thin _ hg
    rw [he]
    exact ha.approx ht hs (hd'.mul (hf.add (hz.mul hdf)))
  · exact A.ballAt hg

theorem sInvSound (ht : Inside t) (ha : A.At t a r) (hl : 1/4 ≤ r) :
    A.At t (sInv a) (1/r) := by
  have h := (ha.box ht).supB quarterH
  rw [max_eq_left hl] at h
  exact ha.inverse ht h (lt_of_lt_of_le (by decide : 0 < (rat 1 4).lo)
    (le_max_right _ _))

theorem mulTau (ht : Inside t) (ha : A.At t a r) :
    A.At t (A.scale tau.lo a) ((3/8)*r) := by
  have h : (val tau.lo:K) = 3/8 := by norm_num [val,tau,rat,unit]
  rw [← h]
  exact ha.scale _ ht

theorem constTau : A.At t (A.scalar tau.lo) (3/8:K) := by
  have h : (val tau.lo:K) = 3/8 := by norm_num [val,tau,rat,unit]
  rw [← h]
  exact A.scalarAt _

theorem halfProd (ht : Inside t) (ha : A.At t a r) :
    A.At t (A.scale half.lo a) ((1/2)*r) := by
  have h : (val half.lo:K) = 1/2 := by norm_num [val,half,rat,unit]
  rw [← h]
  exact ha.scale _ ht

theorem tauAmount (ht : Inside t) (ha : A.At t a r) :
    A.At t (A.scale (tau.lo/2) a) (((3/8)/2)*r) := by
  have h : (val (tau.lo/2):K) = (3/8)/2 := by norm_num [val,tau,rat,unit]
  rw [← h]
  exact ha.scale _ ht

end Cert.Large
