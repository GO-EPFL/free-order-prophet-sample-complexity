import FreeOrder.FullInfo.SourceCells

/-! Lookup from precomputed sources, using only the low lanes of an
extracted run. Duplicate keys are expanded by the certified copy mask. -/
namespace FreeOrder.FullInfo.Packed.Source
open Cert Cert.Large
variable {f : Sample → B} {n m i : Nat} {s u : Source}

def slice (s : Source) (i m : Nat) : Source :=
  ⟨(s.keys >>> (128*i)) % base^m,(s.lo >>> (128*i)) % base^m,(s.hi >>> (128*i)) % base^m⟩

theorem Valid.slice (hs : s.Valid n f) (h : i+m ≤ n) : (s.slice i m).Valid m f := by
  apply (hs.drop h).rewrite
  simp only [eqWords,Source.drop,Source.slice,wordEqual,Nat.mod_mod,beq_self_eq_true,Bool.and_self]

def route (s : Source) (n : Nat) (v : Source) (flags : Nat) (p q : List Stage)
    (out : Source) :=
  s.copyFrom n v flags p && q.all (Stage.ok n) && eqWords n (v.permute q) out

theorem Valid.route {flags : Nat} {p q : List Stage} {v : Source}
    (hs : s.Valid n f) (h : s.route n v flags p q u = true) : u.Valid n f := by
  simp only [Source.route,Bool.and_eq_true] at h
  exact ((hs.copyFrom h.1.1).permute h.1.2).rewrite h.2

theorem Valid.sliceTo (hs : s.Valid n f) (h : i+m ≤ n)
    (he : eqWords m (s.drop i) u = true) : u.Valid m f :=
  (hs.drop h).rewrite he

theorem Valid.ordered {stages : List Stage} (hs : s.Valid n f)
    (h : (stages.all (Stage.ok n) && eqWords n (s.permute stages) u) = true) :
    u.Valid n f := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact (hs.permute a).rewrite b

end FreeOrder.FullInfo.Packed.Source
