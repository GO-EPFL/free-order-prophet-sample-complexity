import FreeOrder.FullInfo.PackedCook

/-! Certification of the auxiliary table fields from a block of two
exponential columns. Values near an endpoint need only be generated
when the corresponding field is actually queried. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle LargeSegments

variable {n : Nat} {d : Columns}

def unsigned (n x : Nat) : Number := ⟨bias n x,bounded n 60 x⟩
theorem unsigned_correct (n x : Nat) :
    Number.Models n (unsigned n x) (fun j => (lane x j:Int)) := fun h _ hi => bias_get hi h

def natCoords (n x y : Nat) : Interval := ⟨unsigned n x,unsigned n y⟩

theorem natCoords_correct (n x y : Nat) :
    Interval.Represents n (natCoords n x y) (fun i => Sparse.interval (lane x i) (lane y i)) :=
  pairEnds (unsigned_correct n x) (unsigned_correct n y)

def knots (n : Nat) (d : Columns) := unsigned n (d.keys * 268435456)

theorem knots_correct (h : d.Valid n) :
    Number.Models n (knots n d) (fun i => knot (lane d.keys i)) := by
  intro H i hi
  refine (unsigned_correct n (d.keys*268435456) H i hi).trans ?_
  dsimp only
  rw [lane_scalar]
  · rw [Int.natCast_mul]
    rfl
  intro j hj
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (h j (Nat.lt_of_le_of_lt hj hi)).2.2)
    (by decide +kernel)

def Columns.compute (d : Columns) (n l u : Nat) (r : Cell.Seeds) :=
  cell n (knots n d) (natCoords n d.low d.high) (natCoords n l u) r

theorem Cell.Valid.change {c : Cell} {f g : Nat → Sample}
    (hc : c.Valid n f) (hh : ∀ i < n, f i = g i) : c.Valid n g := by
  constructor
  · exact hc.phi.change (fun i hi => congrArg Sample.phi (hh i hi))
  · exact hc.dphi.change (fun i hi => congrArg Sample.dphi (hh i hi))
  · exact hc.psi.change (fun i hi => congrArg Sample.psi (hh i hi))
  · exact hc.sinc.change (fun i hi => congrArg Sample.sinc (hh i hi))
  · exact hc.th.change (fun i hi => congrArg Sample.th (hh i hi))

theorem Columns.compute_abstract {l u : Nat} {x : Nat → Sample}
    (hk : Number.Models n (knots n d) (fun i => knot (lane d.keys i)))
    (he : ∀ i < n, (x i).exp = Sparse.interval (lane d.low i) (lane d.high i))
    (hv : ∀ i < n, (x i).v = Sparse.interval (lane l i) (lane u i))
    (hd : ∀ i < n, (x i).v = (x i).exp.flip.pct)
    (hh : ∀ i < n, x i = cook (lane d.keys i) (x i).exp (x i).U) (r : Cell.Seeds) :
    (d.compute n l u r).Valid n x := by
  have he' : Interval.Represents n (natCoords n d.low d.high) (fun i => (x i).exp) :=
    (natCoords_correct n _ _).change (fun i hi => (he i hi).symm)
  have hd' : Interval.Represents n (natCoords n l u) (fun i => (x i).exp.flip.pct) :=
    (natCoords_correct n _ _).change (fun i hi => (hv i hi).symm.trans (hd i hi))
  exact (cell_correct (t:=fun i => (x i).U) hk he' hd' r).change (fun i hi => (hh i hi).symm)

def Columns.Accurate (x : Nat → Sample) (d : Columns) (n : Nat) :=
  ∀ i < n, let k := lane d.keys i
           (x k).exp = Sparse.interval (lane d.low i) (lane d.high i) ∧
           (x k).U = Sparse.interval (lane d.lower i) (lane d.upper i) ∧ k ≤ emax

theorem Columns.compute_rows {l u : Nat} (x : Nat → Sample)
    (hk : Number.Models n (knots n d) (fun i => knot (lane d.keys i)))
    (h : d.Accurate x n)
    (hv : ∀ i < n, (x (lane d.keys i)).v = Sparse.interval (lane l i) (lane u i))
    (hd : ∀ {i : Nat}, i ≤ emax → (x i).v = (x i).exp.flip.pct)
    (hh : ∀ {i : Nat}, i ≤ emax → x i = cook i (x i).exp (x i).U)
    (r : Cell.Seeds) : (d.compute n l u r).Valid n (fun i => x (lane d.keys i)) :=
  compute_abstract (x:=fun i => x (lane d.keys i)) hk (fun i hi => (h i hi).1) hv
    (fun i hi => hd (h i hi).2.2) (fun i hi => hh (h i hi).2.2) r

theorem Columns.compute_correct {l u a b : Nat} (h : d.Valid n)
    (hv : discountOK d n l u a b = true) (r : Cell.Seeds) :
    (d.compute n l u r).Valid n (fun i => row make (lane d.keys i)) :=
  compute_rows (row make) (knots_correct h) h (fun _ hi => discount_get h hv hi)
    sample_v sample_at r

def asSource (keys : Nat) (v : Interval) := Source.mk keys v.l.bits v.u.bits

theorem asSource_correct {keys : Nat} {v : Interval} {f : Sample → B}
    (hv : Interval.Represents n v (fun i => f (row make (lane keys i))))
    (h : v.ok = true) : (asSource keys v).Valid n f := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨fun i hi => (hv.1 hl i hi).symm,fun i hi => (hv.2 hu i hi).symm⟩

def Cell.ok (v : Cell) :=
  v.phi.ok && v.dphi.ok && v.psi.ok && v.sinc.ok && v.th.ok

theorem Cell.sources_aux {k : Nat} {c : Cell} {x : Nat → Sample}
    (hv : c.Valid n (fun i => x (lane k i))) (h : c.ok = true)
    (hs : ∀ {v : Interval} {f : Sample → B},
      Interval.Represents n v (fun i => f (x (lane k i))) →
      v.ok = true → (asSource k v).Valid n f) :
    (asSource k c.phi).Valid n Sample.phi ∧ (asSource k c.dphi).Valid n Sample.dphi ∧
    (asSource k c.psi).Valid n Sample.psi ∧ (asSource k c.sinc).Valid n Sample.sinc ∧
    (asSource k c.th).Valid n Sample.th := by
  simp only [Cell.ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  exact ⟨hs hv.phi h1,hs hv.dphi h2,hs hv.psi h3,hs hv.sinc h4,hs hv.th h5⟩

theorem Cell.sources {k : Nat} {c : Cell} (hv : c.Valid n (fun i => row make (lane k i)))
    (h : c.ok = true) :
    (asSource k c.phi).Valid n Sample.phi ∧ (asSource k c.dphi).Valid n Sample.dphi ∧
    (asSource k c.psi).Valid n Sample.psi ∧ (asSource k c.sinc).Valid n Sample.sinc ∧
    (asSource k c.th).Valid n Sample.th :=
  sources_aux (x:=row make) hv h asSource_correct

end FreeOrder.FullInfo.Packed
