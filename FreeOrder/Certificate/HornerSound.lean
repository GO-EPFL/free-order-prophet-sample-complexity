import FreeOrder.Certificate.AffLifts

namespace Cert

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Horner

def value (v : Four K) : Horner → K
  | .num n => val n
  | .arm d p q => value v p + v.atD d * value v q

/-- Partial derivative in the indicated coordinate. -/
def partialD (v : Four K) (i : Dir) : Horner → K
  | .num _ => 0
  | .arm d p q =>
    let z := partialD v i p + v.atD d * partialD v i q
    if d = i then z + q.value v else z

theorem valueBound (f : Horner) (v : Four K) (h : ∀ i, |v.atD i| ≤ 1) :
    |f.value v| ≤ val f.weight := by
  induction f with
  | num n => simp only [value,weight,absVal,le_rfl]
  | arm d p q hp hq =>
    rw [value,weight,val_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add hp ((mul_le_of_le_one_left (abs_nonneg _) (h d)).trans hq)

variable {t : Four K} {x y z : K} {a b c : A}

theorem fmaSound (ha : A.At t a x) (hb : A.At t b y) (hc : A.At t c z)
    (ht : Inside t) : A.At t (fma a b c) (y+x*z) := by
  unfold fma
  split
  · rename_i hz
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hz
    rcases hz with ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩
    simp only [A.At,A.lin,h₀,h₁,h₂,h₃,h₄,h₅,val_zero,zero_mul,add_zero,sub_zero,
      abs_nonpos_iff] at hc
    rwa [hc,mul_zero,add_zero]
  · exact hb.add (ha.mul hc ht)

theorem jetSound (ht : Inside t) (f : Horner) {u : Four A} {v : Four K}
    (hv : ∀ i, A.At t (u.atD i) (v.atD i)) :
    A.At t (f.jet u).main (f.value v) ∧
    (∀ i, A.At t ((f.jet u).grad.atD i) (f.partialD v i)) := by
  induction f with
  | num n =>
    exact ⟨A.scalarAt _,fun i => by cases i <;> exact A.zero⟩
  | arm d p q hp hq =>
    refine ⟨hp.1.add ((hv d).mul hq.1 ht),?_⟩
    intro i
    have h := fmaSound (hv d) (hp.2 i) (hq.2 i) ht
    have aux : A.At t
        (if d = i then fma (u.atD d) ((p.jet u).grad.atD i) ((q.jet u).grad.atD i)
          + (q.jet u).main else fma (u.atD d) ((p.jet u).grad.atD i) ((q.jet u).grad.atD i))
        ((Horner.arm d p q).partialD v i) := by
      rw [partialD]
      split
      · exact h.add hq.1
      · exact h
    cases i <;> exact aux

end Horner

theorem halfAS {t : Four K} : A.At t (A.scalar (unit/2)) (1/2:K) := by
  have he : (val (unit/2):K) = 1/2 := by norm_num [val,unit]
  rw [← he]
  exact A.scalarAt _

theorem eighthAS {t : Four K} : A.At t (A.scalar (unit/8)) (1/8:K) := by
  have he : (val (unit/8):K) = 1/8 := by norm_num [val,unit]
  rw [← he]
  exact A.scalarAt _

namespace Panel

def center (x y u l : K) : Four K := ⟨x-1/2,y-1/2,u-1/8,l-1/2⟩

def charge (p : Panel) (z : K) :=
  val p.c0+z*(val p.c1+z*(val p.c2+z*(val p.c3+z*(val p.c4+z*(val p.c5+z*val p.c6)))))

def pen (p : Panel) (y : K) := val p.q0+y*(val p.q1+y*(val p.q2+y*val p.q3))
def penD (p : Panel) (y : K) := val p.q1+y*(2*val p.q2+y*(3*val p.q3))

def gradient (p : Panel) (X Y U L w e : K) (pre : Bool) : K × K :=
  let v := center X Y U L
  let D := p.b.value v+L*(1-L)*p.b.partialD v .l
  let D₁ := D+U*(1-U)*p.b.partialD v .h
  let R := -D-X*(1-X)*p.b.partialD v .x
    - 6*e*(1-X)^2*(p.a.value v+X*p.a.partialD v .x)
  let D₀ := if pre then
      R+w*p.b.partialD v .y+X*(p.a.value v+Y*p.a.partialD v .y)-p.charge (Y-1/2)
    else R
  (D₀,D₁)

variable {t : Four K} {z : K} {y : A} {b : B}
open A in
theorem qSound (p : Panel) (ht : Inside t) (h : At t y z) :
    At t (p.q y) (p.pen z) :=
  (scalarAt _).add (h.mul ((scalarAt _).add
    (h.mul ((scalarAt _).add (h.mul (scalarAt _) ht)) ht)) ht)

theorem qBSound (p : Panel) (h : b.Holds z) :
    (p.qB b).Holds (p.pen z) :=
  (B.point _).add (h.mul ((B.point _).add (h.mul ((B.point _).add (h.mul (B.point _))))))

theorem qDSound (p : Panel) (h : b.Holds z) :
    (p.qD b).Holds (p.penD z) := by
  have a : (B.pt (2*p.q2)).Holds (2*val p.q2:K) := by
    simpa only [A.int_multiple,Int.cast_ofNat] using B.point (K:=K) (2*p.q2)
  have c : (B.pt (3*p.q3)).Holds (3*val p.q3:K) := by
    simpa only [A.int_multiple,Int.cast_ofNat] using B.point (K:=K) (3*p.q3)
  exact (B.point _).add (h.mul (a.add (h.mul c)))

theorem SBSound (p : Panel) (h : b.Holds z) : (p.SB b).Holds (p.charge z) := by
  unfold SB charge
  repeat' first | apply B.Holds.add | apply B.Holds.mul | exact h | exact B.point _

theorem SSound (p : Panel) (ht : Inside t) (h : A.At t y z) :
    A.At t (p.S y) (p.charge z) := by
  unfold S charge
  dsimp only
  repeat' first | apply A.At.add | apply A.At.mul | exact h | exact ht | exact A.scalarAt _
end Panel
end Cert
