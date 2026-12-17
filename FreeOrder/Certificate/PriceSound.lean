import FreeOrder.Certificate.PriceTab
import FreeOrder.Certificate.GridSound

namespace Cert

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open B

/-- Data for an exponential discount and a discounted future price. -/
structure Clock (K : Type*) where
  a : K
  v : K → K
  U : K → K

def mark (p : Clock K) (r : K) :=
  1 / (p.a+(1+r)*p.v r) - (3/8)*(1-(1+r)*p.v r)

def step : K := 1/4096

/-- These are the scalar analytic inputs to the discrete certificate. -/
structure Regular (p : Clock K) : Prop where
  lower : 3414889/10000000 ≤ p.a
  upper : p.a ≤ 3414891/10000000
  start : p.v 0 = 1
  pos : ∀ r, 0 ≤ r → 0 ≤ p.v r
  anti : ∀ r s, 0 ≤ r → r ≤ s → p.v s ≤ p.v r
  splice : ∀ r, 0 ≤ r → p.v (r+step) = p.v step * p.v r
  tail : ∀ r, 24 ≤ r → r*p.v r ≤ 24*p.v 24
  cLower : 1-step+step^2/2-step^3/6 ≤ p.v step
  cUpper : p.v step ≤ 1-step+step^2/2
  mono : ∀ r s, 0 ≤ r → r ≤ s → p.U r ≤ p.U s
  cap : ∀ r, 0 ≤ r → p.U r ≤ 3
  front : ∀ r, 0 ≤ r → mark p r ≤ p.U r
  recur : ∀ r, 0 ≤ r →
    (1-p.v step)*mark p r + p.v step*p.U (r+step) ≤ p.U r

variable {p : Clock K} {t : Table}

theorem Regular.alphaH (hp : Regular p) : alpha.Holds p.a := by
  have h₁ : (rat 3414889 10000000).Holds ((3414889:K)/10000000) := by
    simpa using rational (K:=K) 3414889 (d:=10000000) (by decide)
  have h₂ : (rat 3414891 10000000).Holds ((3414891:K)/10000000) := by
    simpa using rational (K:=K) 3414891 (d:=10000000) (by decide)
  exact ⟨h₁.1.trans hp.lower,hp.upper.trans h₂.2⟩

theorem Regular.pulseH (hp : Regular p) : pulse.Holds (p.v step) := by
  let d := (steps : Int)
  have h₁ := rational (K:=K) (6*d*d*d-6*d*d+3*d-1) (d:=6*d*d*d) (by norm_num [d,steps])
  have h₂ := rational (K:=K) (2*d*d-2*d+1) (d:=2*d*d) (by norm_num [d,steps])
  constructor
  · refine h₁.1.trans (le_trans ?_ hp.cLower)
    norm_num [d,steps,step]
  · refine hp.cUpper.trans (le_trans ?_ h₂.2)
    norm_num [d,steps,step]

theorem tauH : tau.Holds ((3:K)/8) := by
  simpa [tau] using rational (K:=K) 3 (d:=8) (by decide)

theorem knotValue (i : Nat) : (val (knot i) : K) = (i:K)/4096 := by
  norm_num [val,knot,unit,steps]
  ring

theorem knotNonneg (i : Nat) : 0 ≤ (val (knot i) : K) := by
  rw [knotValue]
  positivity

theorem knotSucc (i : Nat) : (val (knot (i+1)) : K) = val (knot i)+step := by
  rw [knotValue,knotValue,step,Nat.cast_add,Nat.cast_one,add_div]

theorem knotStop : (val (knot stop) : K) = 24 := by norm_num [knotValue,stop,steps]

theorem markH (hp : Regular p) (i : Nat) {b : B}
    (hv : b.Holds (p.v (val (knot i)))) :
    (price i b).Holds (mark p (val (knot i))) := by
  have hz := (one.add (point (K:=K) (knot i))).mul hv
  have h₀ := knotNonneg (K:=K) i
  have hv₀ := hp.pos _ h₀
  have hd : 1/16 ≤ p.a + (1+val (knot i))*p.v (val (knot i)) := by
    exact le_add_of_le_of_nonneg (le_trans (by norm_num) hp.lower) (by positivity)
  exact ((hp.alphaH.add hz).recip hd).sub (tauH.mul (one.sub hz))

theorem vH (hp : Regular p) (ht : tableOK t = true) (i : Nat) (hi : i ≤ stop) :
    (item t i).v.Holds (p.v (val (knot i))) := by
  simp only [tableOK,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ht
  induction i with
  | zero =>
    rw [knotValue,Nat.cast_zero,zero_div,hp.start]
    exact one.enclosed ht.1.1
  | succ i ih =>
    have linki := ht.2 i hi
    simp only [link,Bool.and_eq_true] at linki
    have h₀ := knotNonneg (K:=K) (i+1)
    have h := hp.pulseH.mul (ih (Nat.le_of_succ_le hi))
    rw [← hp.splice _ (knotNonneg i), ← knotSucc i] at h
    exact (h.pct (hp.pos _ h₀) ((hp.anti _ _ le_rfl h₀).trans_eq hp.start)).enclosed linki.1

theorem uH (hp : Regular p) (ht : tableOK t = true) (i : Nat) (hi : i ≤ stop) :
    val (item t i).u ≤ p.U (val (knot i)) := by
  have hv := vH hp ht
  simp only [tableOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ht
  induction hi using Nat.decreasingInduction with
  | self =>
    exact (val_mono ht.1.2).trans ((markH hp stop (hv stop le_rfl)).1.trans
      (hp.front _ (knotNonneg stop)))
  | of_succ i hi ih =>
    have l := ht.2 i hi
    simp only [link,Bool.and_eq_true,decide_eq_true_eq] at l
    have h₁ := (one.sub hp.pulseH).mul (markH hp i (hv i hi.le))
    have h₂ := hp.pulseH.mul (point (item t (i+1)).u)
    have h₃ := hp.pos step (by norm_num [step])
    rw [knotSucc] at ih
    exact (val_mono l.2).trans ((h₁.add h₂).1.trans
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ih h₃)).trans
        (hp.recur _ (knotNonneg i))))

/-- The upper test is omitted at 'stop', so no finite rank is left uncovered. -/
structure Band.Covers (b : Band) (r : K) : Prop where
  ordered : b.first ≤ b.last
  stopLe : b.last ≤ stop
  lo : val (knot b.first) ≤ r
  hi : r ≤ val (knot b.last) ∨ b.last = stop

variable {r : K} {b : Band}

theorem Band.Covers.start (h : b.Covers r) : 0 ≤ r :=
  (knotNonneg _).trans h.lo

omit [IsStrictOrderedRing K] in
theorem Band.Covers.cut (h : b.Covers r) {m : Nat} (hm : b.first ≤ m) (hu : m ≤ b.last) :
    (Band.mk b.first m).Covers r ∨ (Band.mk m b.last).Covers r := by
  rcases le_total r (val (knot m)) with h₀|h₀
  · exact Or.inl ⟨hm,hu.trans h.stopLe,h.lo,Or.inl h₀⟩
  · exact Or.inr ⟨hu,h.stopLe,h₀,h.hi⟩

theorem Band.Covers.discH (h : b.Covers r) (hp : Regular p) (ht : tableOK t = true) :
    (b.disc t).Holds (p.v r) := by
  constructor
  · change val (if b.last = stop then 0 else (item t b.last).v.lo) ≤ p.v r
    split
    · rw [val_zero]; exact hp.pos _ h.start
    · rename_i hn
      exact (vH hp ht b.last h.stopLe).1.trans
        (hp.anti _ _ h.start (h.hi.resolve_right hn))
  · exact (hp.anti _ _ (knotNonneg _) h.lo).trans
      (vH hp ht b.first (h.ordered.trans h.stopLe)).2

theorem Band.Covers.prodH (h : b.Covers r) (hp : Regular p) (ht : tableOK t = true) :
    (b.rank*b.disc t).Holds (r*p.v r) := by
  rcases le_or_gt r (val (knot b.last)) with hu|hu
  · exact Holds.mul (show b.rank.Holds r from ⟨h.lo,hu⟩) (h.discH hp ht)
  have he : b.last = stop := by
    rcases h.hi with h'|h'
    · exact False.elim (hu.not_ge h')
    · exact h'
  have hs : (val (knot b.last):K) = 24 := by rw [he,knotStop]
  have lm : val (knot b.first) ≤ (24:K) := by
    rw [← knotStop,knotValue,knotValue]
    gcongr
    exact h.ordered.trans h.stopLe
  rw [hs] at hu
  have h₂ : b.Covers (24:K) := ⟨h.ordered,h.stopLe,lm,Or.inr he⟩
  have hL : b.rank.Holds (val (knot b.first):K) := ⟨le_rfl,lm.trans_eq hs.symm⟩
  have hR : b.rank.Holds (24:K) := ⟨lm,hs.ge⟩
  exact ⟨(hL.mul (h.discH hp ht)).1.trans
    (mul_le_mul_of_nonneg_right h.lo (hp.pos r h.start)),
    (hp.tail _ hu.le).trans (hR.mul (h₂.discH hp ht)).2⟩

theorem Band.Covers.avgH (h : b.Covers r) (hp : Regular p) (ht : tableOK t = true) :
    (b.avg t).Holds (p.U r) := by
  exact ⟨(uH hp ht b.first (h.ordered.trans h.stopLe)).trans
    (hp.mono _ _ (knotNonneg _) h.lo),
    (hp.cap _ h.start).trans (by change (3:K) ≤ val (3*unit); norm_num)⟩

omit [IsStrictOrderedRing K] in
theorem segment (n : Nat) (h : (Band.mk 0 (n+1)).Covers r) :
    ∃ i, i < n+1 ∧ (Band.mk i (i+1)).Covers r := by
  induction n with
  | zero => exact ⟨0,Nat.zero_lt_succ _,h⟩
  | succ n ih =>
    rcases h.cut (m:=n+1) (Nat.zero_le _) (Nat.le_succ _) with hl|hr
    · obtain ⟨i,hi,hc⟩ := ih hl
      exact ⟨i,hi.trans (Nat.lt_succ_self _),hc⟩
    · exact ⟨n+1,Nat.lt_succ_self _,hr⟩

theorem fullBand (hr : 0 ≤ r) : (Band.mk 0 stop).Covers r := by
  refine ⟨Nat.zero_le _, le_rfl, ?_, Or.inr rfl⟩
  change val (knot 0) ≤ r
  simpa only [knotValue, Nat.cast_zero,zero_div] using hr

theorem Regular.inverseH (hp : Regular p) (hr : 0 ≤ r) {V R : B}
    (hv : V.Holds (p.v r)) (hrv : R.Holds (r*p.v r)) :
    (alpha+(V+R)).recip.Holds (1/(p.a+(p.v r+r*p.v r))) := by
  have hv₀ := hp.pos r hr
  exact (hp.alphaH.add (hv.add hrv)).recip
    (le_add_of_le_of_nonneg (le_trans (by norm_num) hp.lower) (by positivity))

theorem twoH : (C 2).Holds (2:K) := by simpa using integer (K:=K) 2

theorem slopesSound (hp : Regular p) (ht : tableOK t = true)
    (hs : slopesOK t = true) (hr : 0 ≤ r) :
    let H := 1/(p.a+(1+r)*p.v r)
    p.v r*(H^2-3/8)+2*(r*p.v r)^2*H^3 ≤ 64/100 := by
  intro H
  obtain ⟨i,hi,hc⟩ := segment (stop-1) (r:=r) (fullBand hr)
  simp only [slopesOK,List.all_eq_true,List.mem_range] at hs
  have he : (rat 64 100).Holds ((64:K)/100) := by
    simpa using rational (K:=K) 64 (d:=100) (by decide)
  have hv := hc.discH hp ht
  have hrv := hc.prodH hp ht
  have hh := hp.inverseH hr hv hrv
  have hg := (hv.mul ((hh.mul hh).sub tauH)).add
    ((twoH.mul (hrv.mul hrv)).mul ((hh.mul hh).mul hh))
  have hk := hg.compare he (of_decide_eq_true (hs i hi))
  unfold H
  simpa only [pow_succ,pow_zero,one_mul,add_mul] using hk

end Cert
