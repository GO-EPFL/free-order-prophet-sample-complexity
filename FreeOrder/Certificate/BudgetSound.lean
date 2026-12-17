import FreeOrder.Certificate.PolySound

namespace Cert

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Panel

def credit (p : Panel) : K :=
  val p.η*(1/4)-(val p.c0+val p.c2*(1/12)+val p.c4*(1/80)+val p.c6*(1/448))

theorem intervalSound {p : Panel} {n : Nat} {y : K} (ok : intervalS p n = true)
    (h : (n:K)/256 ≤ y) (h' : y ≤ ((n:K)+1)/256) :
    0 ≤ p.charge (y-1/2) := by
  have hl : (B.rat n 256).Holds ((n:K)/256) := by
    simpa only [Int.cast_ofNat,Int.cast_natCast] using
      B.rational (K:=K) n (d:=256) (by decide)
  have hu : (B.rat (n+1) 256).Holds (((n:K)+1)/256) := by
    simpa only [Int.cast_ofNat,Int.cast_natCast,Int.cast_add,Int.cast_one] using
      B.rational (K:=K) (n+1) (d:=256) (by decide)
  have hh : (B.rat 1 2).Holds ((1:K)/2) := by
    simpa using B.rational (K:=K) 1 (d:=2) (by decide)
  have hc : ((B.rat n 256).hull (B.rat (n+1) 256)).Holds y :=
    ⟨hl.hullL.1.trans h,h'.trans hu.hullR.2⟩
  have hz := p.SBSound (hc.sub hh)
  exact B.zero.compare hz (by simpa [intervalS,B.C,B.pt] using ok)

omit [IsStrictOrderedRing K] in
theorem locate {y : K} (n : Nat) (hl : 0 ≤ y) (hu : y ≤ ((n:K)+1)/256) :
    ∃ i : Nat, i ≤ n ∧ (i:K)/256 ≤ y ∧ y ≤ ((i:K)+1)/256 := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa using hl,hu⟩
  | succ n ih =>
    rcases le_total (((n:K)+1)/256) y with h|h
    · exact ⟨n+1,le_rfl, by simpa using h,hu⟩
    · obtain ⟨i,hi,h₁,h₂⟩ := ih h
      exact ⟨i,hi.trans (Nat.le_succ _),h₁,h₂⟩

theorem creditSound (p : Panel) :
    p.net.Holds (p.credit : K) := by
  have h₄ : (B.rat 1 4).Holds ((1:K)/4) := by
    simpa using B.rational (K:=K) 1 (d:=4) (by decide)
  have h₁ : (B.rat 1 12).Holds ((1:K)/12) := by
    simpa using B.rational (K:=K) 1 (d:=12) (by decide)
  have h₂ : (B.rat 1 80).Holds ((1:K)/80) := by
    simpa using B.rational (K:=K) 1 (d:=80) (by decide)
  have h₃ : (B.rat 1 448).Holds ((1:K)/448) := by
    simpa using B.rational (K:=K) 1 (d:=448) (by decide)
  exact ((B.point _).mul h₄).sub ((((B.point _).add ((B.point _).mul h₁)).add
    ((B.point _).mul h₂)).add ((B.point _).mul h₃))

structure Good (p : Panel) (K : Type*) [Field K] [LinearOrder K] : Prop where
  lo : 2 ≤ p.low
  mid : p.low < p.high
  hi : p.high ≤ 1000
  emin : (0:K) ≤ val p.η
  emax : (val p.η:K) ≤ 4
  Q : (0:K) ≤ val p.q0 ∧ (0:K) ≤ val p.q1 ∧ (0:K) ≤ val p.q2 ∧ (0:K) ≤ val p.q3
  Qcap : (val p.q0:K)+val p.q1+val p.q2+val p.q3 ≤ 1
  Bcap : p.b.weight ≤ 80*unit
  Acap : p.a.weight ≤ 5*unit
  paid : 55/100000 < (p.credit:K)
  pos : ∀ y : K, 0 ≤ y → y ≤ 1 → 0 ≤ p.charge (y-1/2)

theorem good {p : Panel} (ok : p.valid = true) : Good p K := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l,m⟩,u⟩,a⟩,b⟩,q₁⟩,q₂⟩,q₃⟩,q₄⟩,q₅⟩,wb⟩,wa⟩,credit⟩,sign⟩ := ok
  have nonneg {n : Int} (h : 0 ≤ n) : (0:K) ≤ val n := by simpa using val_mono (K:=K) h
  refine ⟨l,m,u,nonneg a,?_,⟨nonneg q₁,nonneg q₂,nonneg q₃,nonneg q₄⟩,?_,wb,wa,?_,?_⟩
  · exact (val_mono b).trans (by norm_num)
  · simpa only [val_add,val_unit] using val_mono (K:=K) q₅
  · have h : (B.rat 55 100000).Holds ((55:K)/100000) := by
      simpa using B.rational (K:=K) 55 (d:=100000) (by decide)
    exact h.compareLt (p.creditSound) credit
  · intro y hl hu
    obtain ⟨i,hi,h₁,h₂⟩ := locate 255 hl (by norm_num; exact hu)
    exact intervalSound (sign i (by omega)) h₁ h₂

end Panel
end Cert
