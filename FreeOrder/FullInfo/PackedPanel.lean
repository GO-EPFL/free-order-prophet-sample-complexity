import FreeOrder.FullInfo.PackedHorner
/-! Whole-panel compilation from signed affine operations. The checker
carries a Boolean with each batch, so no range or rounding premise is
lost during composition. -/
namespace FreeOrder.FullInfo.Packed
open Cert
structure Batch where
  v : Aff
  ok : Bool

namespace Batch
def projectAt (r : Batch) (i : Nat) := r.v.get i

def literal (n : Nat) (x : Int) : Batch := ⟨scalar n x,constOK x⟩
def add (n : Nat) (a b : Batch) : Batch :=
  ⟨Aff.add n a.v b.v,a.ok && b.ok && Aff.addOK n a.v b.v⟩
def sub (n : Nat) (a b : Batch) : Batch :=
  ⟨Aff.sub n a.v b.v,a.ok && b.ok && Aff.subOK n a.v b.v⟩
def mul (n : Nat) (a b : Batch) : Batch :=
  ⟨Aff.mul n a.v b.v,a.ok && b.ok && Aff.mulOK n a.v b.v⟩
def neg (n : Nat) (a : Batch) := sub n (literal n 0) a
def times6 (n : Nat) (a : Batch) : Batch :=
  let d := add n a a
  let e := add n d a
  add n e e

def Models (n : Nat) (a : Batch) (f : Nat → A) :=
  a.ok = true → ∀ i < n, a.projectAt i = f i

variable {n : Nat} {a b : Batch} {f g : Nat → A}
theorem self (n : Nat) (a : Batch) : Models n a a.projectAt := fun _ _ _ => rfl
theorem lit (n : Nat) (x : Int) : Models n (literal n x) (fun _ => A.scalar x) :=
  fun h _ hi => scalar_get hi h
theorem Models.add (h : Models n a f) (k : Models n b g) :
    Models n (add n a b) (fun i => f i + g i) := by
  intro H i hi
  simp only [Batch.add,Bool.and_eq_true] at H
  dsimp only
  rw [← h H.1.1 i hi, ← k H.1.2 i hi]
  exact Aff.add_get hi H.2
theorem Models.sub (h : Models n a f) (k : Models n b g) :
    Models n (sub n a b) (fun i => f i - g i) := by
  intro H i hi
  simp only [Batch.sub,Bool.and_eq_true] at H
  dsimp only
  rw [← h H.1.1 i hi, ← k H.1.2 i hi]
  exact Aff.sub_get hi H.2
theorem Models.mul (h : Models n a f) (k : Models n b g) :
    Models n (mul n a b) (fun i => f i * g i) := by
  intro H i hi
  simp only [Batch.mul,Bool.and_eq_true] at H
  dsimp only
  rw [← h H.1.1 i hi, ← k H.1.2 i hi]
  exact Aff.mul_get hi H.2

theorem Models.neg (h : Models n a f) : Models n (neg n a) (fun i => -f i) := by
  intro H i hi
  refine (((lit n 0).sub h) H i hi).trans ?_
  change A.sub (A.scalar 0) (f i) = A.neg (f i)
  simp [A.sub,A.scalar,A.neg]

theorem Models.times6 (h : Models n a f) : Models n (times6 n a) (fun i => A.times 6 (f i)) := by
  intro H i hi
  have hu := (h.add h).add h
  refine ((hu.add hu) H i hi).trans ?_
  change A.add (A.add (A.add (f i) (f i)) (f i))
    (A.add (A.add (f i) (f i)) (f i)) = _
  simp only [A.add,A.times,mag, A.mk.injEq]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by split <;> omega⟩

def powers (n : Nat) (p : Panel) (x : Batch) : Batch :=
  let c := literal n
  let step := fun k a => add n (c k) (mul n x a)
  step p.c0 (step p.c1 (step p.c2 (step p.c3 (step p.c4 (step p.c5 (c p.c6))))))

theorem Models.powers (h : Models n a f) (p : Panel) :
    Models n (powers n p a) (fun i => p.S (f i)) :=
  (lit n p.c0).add (h.mul ((lit n p.c1).add (h.mul ((lit n p.c2).add
    (h.mul ((lit n p.c3).add (h.mul ((lit n p.c4).add
    (h.mul ((lit n p.c5).add (h.mul (lit n p.c6))))))))))))

def component (f : Jet → Aff) (j : Jet) : Batch := ⟨f j,j.valid⟩

theorem component_get {v : Four Aff} {t : Horner} (f : Jet → Aff) (g : Horner.Jet → A)
    (h : ∀ a : Jet, ∀ i, (f a).get i = g (a.get i)) :
    Models n (component f (evaluate n v t)) (fun i => g (t.jet (project v i))) := by
  intro h₁ i hi
  exact (h _ i).trans (congrArg g (evaluate_get v t hi h₁))

def center (n : Nat) (X Y H L : Batch) : Four Aff :=
  let h := literal n (unit/2)
  ⟨(sub n X h).v,(sub n Y h).v,(sub n H (literal n (unit/8))).v,(sub n L h).v⟩

def centerOK (n : Nat) (X Y H L : Batch) : Bool :=
  let h := literal n (unit/2)
  (sub n X h).ok && (sub n Y h).ok && (sub n H (literal n (unit/8))).ok && (sub n L h).ok

theorem center_get {X Y H L : Batch} (h : centerOK n X Y H L = true) (i : Nat) (hi : i < n) :
    project (center n X Y H L) i =
      let a := A.scalar (unit/2)
      ⟨X.projectAt i-a,Y.projectAt i-a,H.projectAt i-A.scalar (unit/8),L.projectAt i-a⟩ := by
  simp only [centerOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx,hy⟩,hh⟩,hl⟩ := h
  have he {a b c d e f g h : A} (x : a = e) (y : b = f) (z : c = g) (w : d = h) :
      Four.mk a b c d = Four.mk e f g h := by rw [x,y,z,w]
  exact he (((self n X).sub (lit n (unit/2))) hx i hi)
    (((self n Y).sub (lit n (unit/2))) hy i hi)
    (((self n H).sub (lit n (unit/8))) hh i hi)
    (((self n L).sub (lit n (unit/2))) hl i hi)

structure Pair where
  base : Batch
  part : Batch
  guardTest : Bool

def Pair.ok (p : Pair) := p.guardTest && p.base.ok && p.part.ok

def panel (n : Nat) (p : Panel) (X Y H L w e : Batch) (pre : Bool) : Pair :=
  let v := center n X Y H L
  let b := evaluate n v p.b
  let a := evaluate n v p.a
  let B := component Jet.main b
  let A := component Jet.main a
  let bl := component (fun j => j.grad.l) b
  let bx := component (fun j => j.grad.x) b
  let bh := component (fun j => j.grad.h) b
  let by' := component (fun j => j.grad.y) b
  let ax := component (fun j => j.grad.x) a
  let ay := component (fun j => j.grad.y) a
  let z := literal n unit
  let mid := add n B (mul n (sub n z L) (mul n L bl))
  let c0 := sub n (neg n mid) (mul n (sub n z X) (mul n X bx))
  let c1 := add n mid (mul n (sub n z H) (mul n H bh))
  let m := sub n c0 (mul n (mul n (times6 n e) (mul n (sub n z X) (sub n z X))) (add n A (mul n X ax)))
  let f := if pre then
      sub n (add n (add n m (mul n w by')) (mul n X (add n A (mul n Y ay))))
        (powers n p (sub n Y (literal n (unit/2))))
    else m
  ⟨f,c1,centerOK n X Y H L⟩

theorem panel_get {p : Panel} {X Y H L w e : Batch} {pre : Bool}
    (h : (panel n p X Y H L w e pre).ok = true) (i : Nat) (hi : i < n) :
    ((panel n p X Y H L w e pre).base.projectAt i,
      (panel n p X Y H L w e pre).part.projectAt i) =
      p.poly (X.projectAt i) (Y.projectAt i) (H.projectAt i) (L.projectAt i)
        (w.projectAt i) (e.projectAt i) pre := by
  let v := center n X Y H L
  have hB := component_get (n:=n) (v:=v) (t:=p.b) Jet.main Horner.Jet.main (fun _ _ => rfl)
  have hA := component_get (n:=n) (v:=v) (t:=p.a) Jet.main Horner.Jet.main (fun _ _ => rfl)
  have bl := component_get (n:=n) (v:=v) (t:=p.b) (fun j => j.grad.l) (fun j => j.grad.l) (fun _ _ => rfl)
  have bx := component_get (n:=n) (v:=v) (t:=p.b) (fun j => j.grad.x) (fun j => j.grad.x) (fun _ _ => rfl)
  have bh := component_get (n:=n) (v:=v) (t:=p.b) (fun j => j.grad.h) (fun j => j.grad.h) (fun _ _ => rfl)
  have by' := component_get (n:=n) (v:=v) (t:=p.b) (fun j => j.grad.y) (fun j => j.grad.y) (fun _ _ => rfl)
  have ax := component_get (n:=n) (v:=v) (t:=p.a) (fun j => j.grad.x) (fun j => j.grad.x) (fun _ _ => rfl)
  have ay := component_get (n:=n) (v:=v) (t:=p.a) (fun j => j.grad.y) (fun j => j.grad.y) (fun _ _ => rfl)
  have hx := self n X
  have hy := self n Y
  have hh := self n H
  have hl := self n L
  have hu := self n w
  have he := self n e
  have z := lit n unit
  have mid := hB.add ((z.sub hl).mul (hl.mul bl))
  have c0 := mid.neg.sub ((z.sub hx).mul (hx.mul bx))
  have c1 := mid.add ((z.sub hh).mul (hh.mul bh))
  have m := c0.sub ((he.times6.mul ((z.sub hx).mul (z.sub hx))).mul (hA.add (hx.mul ax)))
  have f := ((m.add (hu.mul by')).add (hx.mul (hA.add (hy.mul ay)))).sub
    ((hy.sub (lit n (unit/2))).powers p)
  simp only [Pair.ok,Bool.and_eq_true] at h
  have hv := center_get (X:=X) (Y:=Y) (H:=H) (L:=L) h.1.1 i hi
  have hc := c1 h.2 i hi
  change project v i = _ at hv
  dsimp only at hc
  rw [hv] at hc
  cases pre
  · have hs := m h.1.2 i hi
    dsimp only at hs
    rw [hv] at hs
    exact Prod.ext hs hc
  · have hs := f h.1.2 i hi
    dsimp only at hs
    rw [hv] at hs
    exact Prod.ext hs hc

end Batch
end FreeOrder.FullInfo.Packed
