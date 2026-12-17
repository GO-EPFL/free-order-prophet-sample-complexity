import FreeOrder.FullInfo.SourceRoute
import FreeOrder.FullInfo.PackedReads

/-! Compute the logarithms in parallel, then use unrestricted integer
arithmetic for the remaining fields at large exponents. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large
namespace AuxPage

def tail (p : AuxPage) : AuxPage :=
  ⟨p.key/base,p.phiL/base,p.phiU/base,p.dphiL/base,p.dphiU/base,p.psiL/base,p.psiU/base,
    p.sincL/base,p.sincU/base,p.thL/base,p.thU/base⟩

def High (p : AuxPage) (v : Sample) : Prop :=
  v.phi = p.phi.head ∧ v.dphi = p.dphi.head ∧ v.psi = p.psi.head ∧
  v.sinc = p.sinc.head ∧ v.th = p.th.head

def checkHead (p : AuxPage) (v : Sample) : Bool :=
  Oracle.Same v.phi p.phi.head && Oracle.Same v.dphi p.dphi.head &&
  Oracle.Same v.psi p.psi.head && Oracle.Same v.sinc p.sinc.head && Oracle.Same v.th p.th.head

theorem checked_head {p : AuxPage} {v : Sample} (h : p.checkHead v = true) : p.High v := by
  simp only [checkHead,Bool.and_eq_true] at h
  exact ⟨Oracle.same_sound h.1.1.1.1,Oracle.same_sound h.1.1.1.2,Oracle.same_sound h.1.1.2,
    Oracle.same_sound h.1.2,Oracle.same_sound h.2⟩

theorem extend {n : Nat} {s : Source} {f : Sample → B}
    (h : f (row make (lane s.keys 0)) = s.head)
    (ht : (Source.mk (s.keys/base) (s.lo/base) (s.hi/base)).Valid n f) :
    s.Valid (n+1) f := by
  constructor
  · intro i hi
    cases i with
    | zero => exact congrArg B.lo h
    | succ j =>
      simp only [signed,lane_next]
      exact ht.1 j (by omega)
  · intro i hi
    cases i with
    | zero => exact congrArg B.hi h
    | succ j =>
      simp only [signed,lane_next]
      exact ht.2 j (by omega)

theorem cons {p : AuxPage} {n : Nat} (h : p.High (row make (lane p.key 0)))
    (ht : p.tail.Valid n) : p.Valid (n+1) :=
  ⟨extend h.1 ht.phi,extend h.2.1 ht.dphi,extend h.2.2.1 ht.psi,
    extend h.2.2.2.1 ht.sinc,extend h.2.2.2.2 ht.th⟩

def wideCook (i : Nat) (e u log : B) : Sample :=
  let h := pt (knot i)
  let v := e.flip.pct
  if i = 0 then ⟨e,v,u,Cert.Large.half,rat 1 6,C 0,C 1,Cert.Large.half⟩
  else
    let ih := h.flip
    let sinc := ((C 1-v)*ih).pct
    let th := sinc*(C 1+v).flip
    let f := (e-C 1-h)*ih*ih
    let df := ((C 1+(h-two)*f)*ih).meet ⟨(rat 1 3*f).lo, ((rat 1 3+h)*f).hi⟩
    let L := h*f
    let psi := if 0 < L.lo then
      (((C 1+L)*(h-log)*L.flip)-C 1).meet ⟨0,(Cert.Large.half*L).hi⟩
      else ⟨0,(Cert.Large.half*L).hi⟩
    ⟨e,v,u,f,df,psi,sinc,th⟩

theorem same_sinc (i : Nat) (e u log : B) :
    (wideCook i e u log).sinc = (cook i e u).sinc := by
  by_cases h : i = 0 <;> simp only [wideCook,cook,h,if_true,if_false]

theorem recover (i : Nat) (e u : B) :
    wideCook i e u (logBound (cook i e u).sinc) = cook i e u := by
  by_cases h : i = 0 <;> simp only [wideCook,cook,h,if_true,if_false]

def strip (d : Columns) : Columns :=
  ⟨d.keys/base,d.low/base,d.high/base,d.lower/base,d.upper/base⟩
def scan : Nat → Columns → AuxPage → Nat → Nat → Bool
  | 0,_,_,_,_ => true
  | n+1,d,p,l,u =>
    let j := d.keys % base
    let a := wideCook j (Sparse.interval (d.low % base) (d.high % base))
      (Sparse.interval (d.lower % base) (d.upper % base)) ⟨signed l 0,signed u 0⟩
    (p.key % base == j) && p.checkHead a && scan n (strip d) p.tail (l/base) (u/base)

theorem scan_valid {n : Nat} {p : AuxPage} {d : Columns} {l u : Nat}
    (hd : d.Valid n) (h : scan n d p l u = true)
    (hl : ∀ i < n, logBound (p.sinc.asInterval.get i) = B.mk (signed l i) (signed u i)) :
    p.Valid n := by
  induction n generalizing d p l u with
  | zero =>
    constructor <;> constructor <;> intro i hi <;> omega
  | succ n ih =>
    rw [scan] at h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hk,hv⟩ := Bool.and_eq_true_iff.mp h₁
    refine cons ?_ (ih (Source.tail_valid hd) h₂ ?_)
    · obtain ⟨he,hu,hi⟩ := hd 0 (by omega)
      simp only [lane_zero] at he hu hi
      rw [lane_zero,beq_iff_eq.mp hk,LargeSegments.sample_at hi,he,hu]
      have hs := (checked_head hv).2.2.2.1
      rw [same_sinc] at hs
      have hh := hl 0 (by omega)
      change logBound p.sinc.head = _ at hh
      rw [← hs] at hh
      rw [← hh,recover] at hv
      exact checked_head hv
    intro i hi
    have he := hl (i+1) (by omega)
    simp only [Interval.get,Number.get,Source.asInterval,sinc,signed,lane_next] at he
    exact he

def highCheck (p : AuxPage) (start n : Nat) (r : Recips) (l u : Nat) : Bool :=
  let z := logarithm n p.sinc.asInterval r
  z.ok && (z.l.bits == l) && (z.u.bits == u) &&
  match extract start n with
  | none => false
  | some d => scan n d p l u

theorem high_sound {n start l u : Nat} {p : AuxPage} {r : Recips}
    (h : p.highCheck start n r l u = true) : p.Valid n := by
  simp only [highCheck,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hok,rfl⟩,rfl⟩,he⟩ := h
  split at he
  · contradiction
  · rename_i d hd
    apply scan_valid (extract_sound hd) he
    intro i hi
    have hlog := logarithm_correct (Interval.represents n p.sinc.asInterval) r
    obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp hok
    exact (B.mk.injEq _ _ _ _).mpr ⟨(hlog.1 hl i hi).symm,(hlog.2 hu i hi).symm⟩
end AuxPage
end FreeOrder.FullInfo.Packed
