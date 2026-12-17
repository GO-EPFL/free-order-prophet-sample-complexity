import FreeOrder.Certificate.HornerSound

namespace Cert

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Panel

variable {t : Four K} {X Y U L w e : K} {x y h l m b : A}

theorem polySound (p : Panel) (ht : Inside t)
    (hx : A.At t x X) (hy : A.At t y Y) (hh : A.At t h U) (hl : A.At t l L)
    (hw : A.At t m w) (he : A.At t b e) (pre : Bool) :
    let a := p.poly x y h l m b pre
    let g := p.gradient X Y U L w e pre
    A.At t a.1 g.1 ∧ A.At t a.2 g.2 := by
  let u : Four A := ⟨x-A.scalar (unit/2), y-A.scalar (unit/2),
    h-A.scalar (unit/8), l-A.scalar (unit/2)⟩
  let v := center X Y U L
  have hu : ∀ i, A.At t (u.atD i) (v.atD i) := by
    intro i
    cases i
    · exact hx.sub halfAS
    · exact hy.sub halfAS
    · exact hh.sub eighthAS
    · exact hl.sub halfAS
  obtain ⟨b₀,b'⟩ := Horner.jetSound ht p.b hu
  obtain ⟨a₀,a'⟩ := Horner.jetSound ht p.a hu
  have hd := b₀.add ((A.one.sub hl).mul (hl.mul (b' .l) ht) ht)
  have c₀ := hd.neg.sub ((A.one.sub hx).mul (hx.mul (b' .x) ht) ht)
  have c₁ := hd.add ((A.one.sub hh).mul (hh.mul (b' .h) ht) ht)
  have h₆ := he.times 6
  rw [Int.cast_ofNat] at h₆
  have mid := c₀.sub ((h₆.mul ((A.one.sub hx).mul (A.one.sub hx) ht) ht).mul
    (a₀.add (hx.mul (a' .x) ht)) ht)
  have fin := ((mid.add (hw.mul (b' .y) ht)).add
    (hx.mul (a₀.add (hy.mul (a' .y) ht)) ht)).sub (p.SSound ht (hy.sub halfAS))
  have hl₀ : L*(1-L)*p.b.partialD v .l = (1-L)*(L*p.b.partialD v .l) := by ring
  have hx₀ : X*(1-X)*p.b.partialD v .x = (1-X)*(X*p.b.partialD v .x) := by ring
  have hu₀ : U*(1-U)*p.b.partialD v .h = (1-U)*(U*p.b.partialD v .h) := by ring
  cases pre
  · simp only [gradient,hl₀,hx₀,hu₀,pow_two,v,Bool.false_eq_true,if_false] at *
    exact ⟨mid,c₁⟩
  · simp only [gradient,hl₀,hx₀,hu₀,pow_two,v,if_true] at *
    exact ⟨fin,c₁⟩

theorem control (p : Panel) (hx : 0 ≤ X) (hx' : X ≤ 1) (hy : 0 ≤ Y) (hy' : Y ≤ 1)
    (hu : 0 ≤ U) (hu' : U ≤ 1) (hl : 0 ≤ L) (hl' : L ≤ 1)
    (hb : p.b.weight ≤ 80*unit) (ha : p.a.weight ≤ 5*unit) :
    let v := center X Y U L
    |p.b.value v| ≤ 80 ∧ |p.a.value v| ≤ 5 := by
  intro v
  have hv : ∀ i, |v.atD i| ≤ 1 := by
    intro i
    cases i <;> apply abs_le.mpr <;> simp only [v,Four.atD,center] <;> constructor <;> linarith
  exact ⟨(p.b.valueBound v hv).trans
    ((val_mono hb).trans (by rw [val_times];norm_num)),
    (p.a.valueBound v hv).trans ((val_mono ha).trans (by rw [val_times];norm_num))⟩

end Panel
end Cert
