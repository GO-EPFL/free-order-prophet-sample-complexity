import FreeOrder.FullInfo.PackedIndirect
namespace FreeOrder.FullInfo.Packed
open Cert
namespace Interval

def orderedPositive (n : Nat) (a : Interval) :=
  Number.test n (Number.lit n 0) a.l && Number.test n a.l a.u

theorem Represents.orderedPositive {n : Nat} {a : Interval} {f : Nat → B}
    (h : Represents n a f) (ha : orderedPositive n a = true) :
    ∀ i < n, 0 ≤ (f i).lo ∧ Sparse.Ordered (f i) := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp ha
  exact fun i hi => ⟨(Number.literal n 0).test h.1 hl i hi,h.1.test h.2 hu i hi⟩

def guarded (q : Bool) (a : Interval) :=
  Interval.mk ⟨a.l.bits,q && a.l.ok⟩ ⟨a.u.bits,q && a.u.ok⟩

theorem protectedBy {n : Nat} {a : Interval} {f : Nat → B} {q : Bool}
    (h : q = true → Represents n a f) : Represents n (guarded q a) f :=
  ⟨fun H => (h (Bool.and_eq_true_iff.mp H).1).1 (Bool.and_eq_true_iff.mp H).2,
   fun H => (h (Bool.and_eq_true_iff.mp H).1).2 (Bool.and_eq_true_iff.mp H).2⟩

def posMul (n : Nat) (a b : Interval) :=
  guarded (orderedPositive n a && orderedPositive n b)
    ⟨Number.mul n a.l b.l,upperMul n a.u b.u⟩

theorem Represents.posMul {n : Nat} {a b : Interval} {f g : Nat → B}
    (h : Represents n a f) (k : Represents n b g) :
    Represents n (posMul n a b) (fun i => f i * g i) := by
  refine protectedBy ?_
  intro hok
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hok
  have hpair {l u : Number} {x y : Nat → Int} (hl : Number.Models n l x) (hu : Number.Models n u y) :
      Represents n ⟨l,u⟩ (fun i => ⟨x i,y i⟩) := ⟨hl,hu⟩
  refine (hpair (h.1.mul k.1) (h.2.neg.mul k.2).neg).change ?_
  intro i hi
  obtain ⟨ha₀,ha₁⟩ := h.orderedPositive ha i hi
  obtain ⟨hb₀,hb₁⟩ := k.orderedPositive hb i hi
  rw [Int.neg_mul]
  exact (B.mk.injEq _ _ _ _).mpr
    ⟨(Sparse.mulLo ha₁ hb₁ ha₀ hb₀).symm,(Sparse.mulHi ha₁ hb₁ ha₀ hb₀).symm⟩
end Interval
end FreeOrder.FullInfo.Packed
