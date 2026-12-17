import FreeOrder.FullInfo.PackedCross

/-! Rows near the end of the grid may have high intermediate values of
the exponential profile. Perform only those products with unbounded
integer arithmetic and pack the results again. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle
namespace Wide

def encode (x : Int) := (x+offset).toNat

def fits (x : Int) := 0 ≤ x+offset && encode x < base

theorem encode_sound {x : Int} (h : fits x = true) :
    encode x < base ∧ (encode x : Int)-offset = x := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.2,by unfold encode;omega⟩

def pack (f : Nat → Int) : Nat → Nat → Number
  | 0,_ => ⟨0,true⟩
  | n+1,i =>
    let b := pack f n (i+1)
    ⟨cons (encode (f i)) b.bits,fits (f i) && b.ok⟩

theorem pack_correct (f : Nat → Int) (n i : Nat) :
    Number.Models n (pack f n i) (fun j => f (i+j)) := by
  induction n generalizing i with
  | zero => intro _ _ h;omega
  | succ n ih =>
    intro h j hj
    rw [pack] at h ⊢
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hl,he⟩ := encode_sound ha
    cases j with
    | zero =>
      change signed (cons _ _) 0 = f i
      rw [signed,cons_head hl,he]
    | succ j =>
      change signed (cons _ _) (j+1) = f (i+(j+1))
      rw [signed,cons_tail hl,show i+(j+1)=i+1+j by omega]
      exact ih (i+1) hb j (by omega)

def pair (n : Nat) (f : Nat → B) :=
  Interval.mk (pack (fun i => (f i).lo) n 0) (pack (fun i => (f i).hi) n 0)

theorem pair_correct (n : Nat) (f : Nat → B) : Interval.Represents n (pair n f) f := by
  have h := pairEnds (pack_correct (fun i => (f i).lo) n 0) (pack_correct (fun i => (f i).hi) n 0)
  exact h.change (fun i _ => by simp)

def mul (n : Nat) (a b : Interval) :=
  Interval.guarded (a.ok && b.ok) (pair n (fun i => a.get i*b.get i))

variable {n : Nat} {a b : Interval} {f g : Nat → B}
theorem mul_correct (ha : Interval.Represents n a f) (hb : Interval.Represents n b g) :
    Interval.Represents n (mul n a b) (fun i => f i*g i) := by
  refine Interval.protectedBy ?_
  intro H
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp H
  exact (pair_correct n (fun i => a.get i*b.get i)).change
    (fun i hi => by rw [ha.models h1 i hi,hb.models h2 i hi])

def phi (n : Nat) (x : Number) (r : PhiRead) :=
  Interval.guarded (Number.fractional n x).ok (pair n (fun i =>
    r.p.asInterval.get i + pt ((Number.fractional n x).get i) *
      ((r.d.l.asInterval.get i).hull (r.d.u.asInterval.get i))))

theorem phi_correct {r : PhiRead} {x : Number} {z : Nat → Int}
    (hr : r.Valid n) (hx : Number.Models n x z) (h : r.hit n x = true) :
    Interval.Represents n (phi n x r) (fun i => evalfPoint table (z i)) := by
  simp only [PhiRead.hit,Endpoints.across,Bool.and_eq_true] at h
  have h1 := hr.1.atIndex hx h.1
  have h2 := hr.2.1.atIndex hx h.2.1
  have h3 := hr.2.2.atNext hx h.2.2
  refine Interval.protectedBy ?_
  intro hb
  refine (pair_correct _ _).change ?_
  intro i hi
  rw [h1.models rfl i hi,h2.models rfl i hi,h3.models rfl i hi,hx.fractional hb i hi]
  rfl

def range (n : Nat) (x : Interval) (r : PhiRange) :=
  Interval.mk (phi n x.l r.l).l (phi n x.u r.u).u

theorem range_correct {r : PhiRange} (hr : r.Valid n) (ha : Interval.Represents n a f)
    (h : r.hit n a = true) :
    Interval.Represents n (range n a r) (fun i => Oracle.fRange table (f i)) := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
  exact joinEnds (phi_correct hr.1 ha.1 hl) (phi_correct hr.2 ha.2 hu)

end Wide
end FreeOrder.FullInfo.Packed
