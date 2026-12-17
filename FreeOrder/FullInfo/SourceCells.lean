import FreeOrder.FullInfo.CheckedSource

/-! Extract the five auxiliary columns with the same key vector.
This fallback uses scalar fixed-point arithmetic, including on high
knots whose exponential does not fit in the signed packed format. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.Large

structure AuxPage where
  key : Nat
  phiL : Nat
  phiU : Nat
  dphiL : Nat
  dphiU : Nat
  psiL : Nat
  psiU : Nat
  sincL : Nat
  sincU : Nat
  thL : Nat
  thU : Nat

namespace AuxPage

def phi (p : AuxPage) : Source := ⟨p.key,p.phiL,p.phiU⟩
def dphi (p : AuxPage) : Source := ⟨p.key,p.dphiL,p.dphiU⟩
def psi (p : AuxPage) : Source := ⟨p.key,p.psiL,p.psiU⟩
def sinc (p : AuxPage) : Source := ⟨p.key,p.sincL,p.sincU⟩
def th (p : AuxPage) : Source := ⟨p.key,p.thL,p.thU⟩

structure Valid (p : AuxPage) (n : Nat) : Prop where
  phi : p.phi.Valid n Sample.phi
  dphi : p.dphi.Valid n Sample.dphi
  psi : p.psi.Valid n Sample.psi
  sinc : p.sinc.Valid n Sample.sinc
  th : p.th.Valid n Sample.th

def test (p : AuxPage) (n : Nat) (keys : Nat) (v : Cell) :=
  v.ok && Source.eqWords n (asSource keys v.phi) p.phi &&
  Source.eqWords n (asSource keys v.dphi) p.dphi &&
  Source.eqWords n (asSource keys v.psi) p.psi &&
  Source.eqWords n (asSource keys v.sinc) p.sinc &&
  Source.eqWords n (asSource keys v.th) p.th

theorem checked {n k : Nat} {p : AuxPage} {v : Cell}
    (hv : v.Valid n (fun i => row make (lane k i))) (h : p.test n k v = true) : p.Valid n := by
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hok,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩ := h
  obtain ⟨a,b,c,d,e⟩ := Cell.sources hv hok
  exact ⟨a.rewrite h1,b.rewrite h2,c.rewrite h3,d.rewrite h4,e.rewrite h5⟩

def verify (p : AuxPage) (start n lo hi a b : Nat) (r : Cell.Seeds) : Bool :=
  match extract start n with
  | none => false
  | some d => discountOK d n lo hi a b && p.test n d.keys (d.compute n lo hi r)

theorem sound {p : AuxPage} {start n lo hi a b : Nat} {r : Cell.Seeds}
    (h : p.verify start n lo hi a b r = true) : p.Valid n := by
  unfold verify at h
  split at h
  · contradiction
  · rename_i d hd
    obtain ⟨hv,hcheck⟩ := Bool.and_eq_true_iff.mp h
    exact checked (Columns.compute_correct (extract_sound hd) hv r) hcheck

end AuxPage

namespace Source

def tail (s : Source) := s.drop 1
def head (s : Source) : B := ⟨signed s.lo 0,signed s.hi 0⟩

def scalarCheck (field : Sample → B) : Nat → Columns → Source → Bool
  | 0,_,_ => true
  | n+1,d,s =>
    let j := d.keys % base
    let v := cook j (Sparse.interval (d.low % base) (d.high % base))
      (Sparse.interval (d.lower % base) (d.upper % base))
    (s.keys % base == j) && Oracle.Same (field v) s.head &&
      scalarCheck field n ⟨d.keys/base,d.low/base,d.high/base,d.lower/base,d.upper/base⟩ s.tail

theorem tail_valid {n : Nat} {d : Columns} (h : d.Valid (n+1)) :
    (Columns.mk (d.keys/base) (d.low/base) (d.high/base) (d.lower/base) (d.upper/base)).Valid n := by
  intro i hi
  have hv := h (i+1) (by omega)
  simpa only [lane_next] using hv

theorem scalar_sound {n : Nat} {d : Columns} {s : Source} {f : Sample → B}
    (hd : d.Valid n) (h : scalarCheck f n d s = true) : s.Valid n f := by
  induction n generalizing d s with
  | zero => exact ⟨fun _ h => False.elim (by omega),fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    rw [scalarCheck] at h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hk,hv⟩ := Bool.and_eq_true_iff.mp hl
    have ht := ih (tail_valid hd) hr
    have h0 : f (row make (lane s.keys 0)) = s.head := by
      obtain ⟨he,hu,hi⟩ := hd 0 (by omega)
      simp only [lane_zero] at he hu hi
      rw [lane_zero,beq_iff_eq.mp hk,LargeSegments.sample_at hi,he,hu]
      exact Oracle.same_sound hv
    constructor
    · intro j hj
      cases j with
      | zero => exact congrArg B.lo h0
      | succ j =>
        have hh := ht.1 j (by omega)
        simpa only [tail,drop,signed,lane_right] using hh
    · intro j hj
      cases j with
      | zero => exact congrArg B.hi h0
      | succ j =>
        have hh := ht.2 j (by omega)
        simpa only [tail,drop,signed,lane_right] using hh

def singleTest (start n : Nat) (field : Sample → B) (s : Source) : Bool :=
  match extract start n with
  | some d => scalarCheck field n d s
  | none => false

theorem single {start n : Nat} {s : Source} {f : Sample → B} (h : singleTest start n f s = true) :
    s.Valid n f := by
  unfold singleTest at h
  split at h
  · rename_i d hd
    exact scalar_sound (extract_sound hd) h
  · contradiction
end Source
end FreeOrder.FullInfo.Packed
