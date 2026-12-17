import FreeOrder.Certificate.CookSound

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache}

structure AtKnot (a : Sample) (p : Clock K) (log : K → K) (r : K) : Prop where
  v : a.v.Holds (p.v r)
  U : a.U.Holds (p.U r)
  phi : a.phi.Holds (φ p r)
  dphi : a.dphi.Holds (dφ p r)
  psi : a.psi.Holds (ψ p log r)
  sinc : a.sinc.Holds (sinc p r)
  th : a.th.Holds (th p r)

def Reliable (c : Cache) (p : Clock K) (log : K → K) :=
  ∀ i, i ≤ emax → AtKnot (row c i) p log (val (knot i))

theorem cacheSound (hp : Smooth p log) (ok : valid c = true) : Reliable c p log := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨hstart,hend⟩,hlink⟩,hcook⟩ := ok
  have he (i : Nat) (hi : i ≤ emax) : (row c i).exp.Holds (expP p (val (knot i))) := by
    induction i with
    | zero =>
      rw [knotValue,Nat.cast_zero,zero_div,expP,hp.start,div_one]
      exact one.enclosed hstart
    | succ i ih =>
      have h := hlink i hi
      simp only [link,Bool.and_eq_true] at h
      have h₀ := (ih (Nat.le_of_succ_le hi)).mul
        (hp.toRegular.pulseH.flip (by decide))
      have eq : expP p (val (knot (i+1))) =
          expP p (val (knot i))*(1/p.v step) := by
        rw [knotSucc,expP,hp.splice _ (knotNonneg i),expP]
        simp only [one_div,mul_inv_rev]
      rw [eq]
      exact h₀.enclosed h.1
  have hd (i : Nat) (hi : i ≤ emax) : Deals (row c i) p log (val (knot i)) := by
    have h := hcook i (Nat.lt_succ_of_le hi)
    simp only [cellOK,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,_⟩ := h
    obtain ⟨v,f,df,ψ,s,t⟩ := cookGood (U:=(row c i).U) hp hi (he i hi) h₀
    exact ⟨v.enclosed h₁,f.enclosed h₂,df.enclosed h₃,ψ.enclosed h₄,
      s.enclosed h₅,t.enclosed h₆⟩
  have hu (i : Nat) (hi : i ≤ emax) : (row c i).U.Holds (p.U (val (knot i))) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      apply Holds.enclosed _ hend
      exact ⟨(markH hp.toRegular emax (hd _ le_rfl).1).1.trans
        (hp.front _ (knotNonneg emax)),
        (hp.cap _ (knotNonneg emax)).trans (by change (3:K) ≤ val (3*unit);norm_num)⟩
    | of_succ i hi ih =>
      have h := hlink i hi
      simp only [link,Bool.and_eq_true] at h
      apply Holds.enclosed _ h.2
      have h₁ := markH hp.toRegular i (hd _ hi.le).1
      have h₂ := markH hp.toRegular (i+1) (hd _ hi).1
      have h₃ := one.sub hp.toRegular.pulseH
      have h₄ := hp.toRegular.pulseH.mul ih
      have h₅ := hp.recur _ (knotNonneg i)
      have h₆ := hp.upperStep _ (knotNonneg i)
      rw [← knotSucc i] at h₅ h₆
      exact ⟨((h₃.mul h₁.hullL).add h₄).1.trans h₅,
        h₆.trans ((h₃.mul h₂.hullR).add h₄).2⟩
  intro i hi
  obtain ⟨v,f,df,ψ,s,t⟩ := hd i hi
  exact ⟨v,hu i hi,f,df,ψ,s,t⟩

theorem indexBounds (x : Int) (hx : 0 ≤ x) :
    knot (index x) ≤ x ∧ x ≤ knot (index x + 1) := by
  have h₀ : 0 < segmentSize := by decide
  have he : (↑(index x):Int) = x/segmentSize := Int.toNat_of_nonneg (Int.ediv_nonneg hx h₀.le)
  have hl := Int.ediv_mul_le x h₀.ne'
  have hu := (Int.ediv_le_iff_le_mul h₀).mp (le_refl (x/segmentSize))
  simp only [knot,← show segmentSize = unit/(steps:Int) from rfl,
    Int.natCast_add,Int.natCast_one,he,add_mul,one_mul]
  exact ⟨hl,hu.le⟩

theorem indexStop {x : Int} (hx : x ≤ 24*unit) : index x+1 ≤ emax := by
  change (x/268435456).toNat+1 ≤ 131072
  change x ≤ 26388279066624 at hx
  omega

theorem indexLo {x : Int} (hx : 0 ≤ x) : (val (knot (index x)):K) ≤ val x :=
  val_mono (indexBounds x hx).1

theorem indexHi {x : Int} (hx : 0 ≤ x) : (val x:K) ≤ val (knot (index x+1)) :=
  val_mono (indexBounds x hx).2

theorem incSound {f : K → K} {a : B} {r : K} {q : Sample → B}
    (h : a.Holds r) (hl : 0 ≤ a.lo) (hu : a.hi ≤ 24*unit)
    (hf : Increasing f) (hq : ∀ i, i ≤ emax → (q (row c i)).Holds (f (val (knot i)))) :
    (inc c q a).Holds (f r) := by
  have hlo : a.lo ≤ a.hi := le_of_not_gt (fun hn => lt_irrefl r (h.compareLt h hn))
  have h₀ := (knotNonneg _).trans ((indexLo (K:=K) hl).trans h.1)
  exact ⟨(hq _ (Nat.le_of_succ_le (indexStop (hlo.trans hu)))).1.trans
    (hf _ _ (knotNonneg _) ((indexLo hl).trans h.1)),
    (hf _ _ h₀ (h.2.trans (indexHi (hl.trans hlo)))).trans (hq _ (indexStop hu)).2⟩

theorem decSound {f : K → K} {a : B} {r : K} {q : Sample → B}
    (h : a.Holds r) (hl : 0 ≤ a.lo) (hu : a.hi ≤ 24*unit)
    (hf : Decreasing f) (hq : ∀ i, i ≤ emax → (q (row c i)).Holds (f (val (knot i)))) :
    (dec c q a).Holds (f r) := by
  have hlo : a.lo ≤ a.hi := le_of_not_gt (fun hn => lt_irrefl r (h.compareLt h hn))
  have h₀ := (knotNonneg _).trans ((indexLo (K:=K) hl).trans h.1)
  exact ⟨(hq _ (indexStop hu)).1.trans
    (hf _ _ h₀ (h.2.trans (indexHi (hl.trans hlo)))),
    (hf _ _ (knotNonneg _) ((indexLo hl).trans h.1)).trans
      (hq _ (Nat.le_of_succ_le (indexStop (hlo.trans hu)))).2⟩
end Cert.Large
