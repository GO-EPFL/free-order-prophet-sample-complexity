import FreeOrder.Certificate.LargeW

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

variable {σ J : K}

/-- In the application, M(r)-M(r-log(1+L)). -/
def dropM (p : Clock K) (log : K → K) (s : State K) :=
  let d := s.r-ψ p log s.h
  let Hs := 1/(1+p.a-F p s.r+p.v s.r*ell p s.h*d)
  s.h*((s.head p*Hs-3/8)*p.v s.r*φ p s.h*d)

/-- Scalar series and integrated derivative input. -/
def SmallInputs (p : Clock K) (log : K → K) (s : State K) :=
  (s.h+s.h^2/3+s.h^3/12 ≤ 2*ell p s.h) ∧
  (ell p s.h ≤ s.h/2+s.h*ell p s.h/3) ∧
  s.h*D p s/2-(8/100)*s.h^2 ≤ dropM p log s

theorem lagIdentity (p : Clock K) (log : K → K) (s : State K)
    (hh : 0 < s.h) (hj : j.pre = true) :
    (dropM p log s+(3/8)*s.w p*ell p s.h-(s.tariff p j)^2*p.v s.r*(s.h*ell p s.h))/s.h =
      signedLag p log s j := by
  rw [div_eq_iff hh.ne']
  simp only [signedLag,dropM,hj,if_true,ell]
  ring

omit [IsStrictOrderedRing K] in
theorem preNet (p : Clock K) (s : State K) (hj : j.pre = true) :
    max 0 (D p s+(3/8)*s.w p-(s.tariff p j)^2*p.v s.r*s.h)-s.tariff p j*T p s j =
      netFlow p s j := by
  rw [pow_two,netFlow,if_pos hj]
  rfl

theorem preSmall (ok : accepted makeTable = true) (hs : Reach p s) (hp : Smooth p log)
    (hm : Cap j s) (ha : Alive p j s σ) (hj : j.pre = true) (hJ : 0 ≤ J)
    (hw : s.a ≤ 1/500) (hi : SmallInputs p log s) : Pointwise (fixed p s j) p log s j σ J := by
  have hy : s.Y j = s.W := by rw [State.Y,if_pos hj]
  have hl : s.h/2 ≤ ell p s.h :=
    by unfold ell; linarith only [mul_le_mul_of_nonneg_left (phiHalf hp hs.hh.le) hs.hh.le]
  have hl' : s.w p*ell p s.h ≤ s.Y j := (hs.yw hp).1.trans_eq hy.symm
  have hvh : p.v s.r*s.h = s.a*s.w p := by unfold State.h State.w; ring
  have hr := hs.rank hp
  obtain ⟨hP,hP',_⟩ := hs.prices hm hp
  have hT := hs.future hm hp
  obtain ⟨h₀,h₁⟩ := Prophet.small_pair s.a s.h (p.v s.r) (s.w p) (s.Y j) (ell p s.h)
    (D p s) (s.tariff p j) (dropM p log s) σ (T p s j) (Tb p s j) (1570/1000)
    (bernstein (s.Y j)) ((fixed p s j).D0 p s j) ((fixed p s j).b) (s.rho p j)
    (savingRate p s j J) hs.ap hw hs.hh hr.vp.le hr.wp.le (hs.y hm).1 (hs.slope hp).1
    hvh hl hi.2.1 hl' hP hP' hi.2.2 (hs.sigmaLow hm hp ha hw hj) (hs.alive hm hp ha).2
    hT.1 hT.2 (hs.saving hm hp hJ)
  rw [lagIdentity p log s hs.hh hj,preNet p s hj] at h₀
  rw [preNet p s hj] at h₁
  obtain ⟨hh,hk⟩ := pairAll ok hs hm hp hj hw hi.1
  have hg : (fixed p s j).D1 p s j = (fixed p s j).b -
      (75/1000)*(s.Y j)^2*(p.v s.r/s.a)*s.rho p j*(2-s.rho p j) := by
    simp only [Data.D1,hr.ratio,fixed]
    ring
  constructor
  · have h : σ*(netFlow p s j-max 0 (signedLag p log s j))+
        (1570/1000)*p.v s.r+(fixed p s j).D0 p s j-bernstein (s.Y j) ≤ 0 := by
      apply h₀.trans
      rw [bonus,show (1/2:K)*Qb p s = Qb p s/2 by ring,
        show (80/1000:K) = 8/100 by norm_num] at hh
      exact hh
    rw [firstRate,loss,if_pos hj,sub_zero,preFactor,if_pos hj,one_mul]
    exact h
  · have h := (div_le_iff₀ hs.hh).mp (h₁.trans hk)
    rw [zero_mul] at h
    rw [secondRate,loss,if_pos hj,sub_zero,preFactor,if_pos hj,one_mul,hg]
    exact h

end Cert.Large
