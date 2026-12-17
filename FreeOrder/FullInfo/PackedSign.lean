import FreeOrder.FullInfo.PackedIntervals
import FreeOrder.FullInfo.PanelReduction

/-! Terminal affine sign inequalities require two evaluations of the same
combination, at the endpoints of the survival interval. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.Large

def field (a : Batch) (f : Aff → Nat) : Number := ⟨f a.v,a.ok⟩

def upper (n : Nat) (a : Batch) : Number :=
  Number.add n (field a Aff.c)
    ⟨Aff.radius n a.v,a.ok && Aff.radiusOK n a.v⟩

theorem upper_correct {n : Nat} {a : Batch} {f : Nat → A} (h : Batch.Models n a f) :
    Number.Models n (upper n a) (fun i => (f i).box.hi) := by
  have hc : Number.Models n (field a Aff.c) (fun i => (f i).c) :=
    fun hv i hi => congrArg A.c (h hv i hi)
  have hr : Number.Models n ⟨Aff.radius n a.v,a.ok && Aff.radiusOK n a.v⟩ (fun i => (f i).rad) := by
    intro hv i hi
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hv
    exact (Aff.radius_get hi hb).trans (congrArg A.rad (h ha i hi))
  exact hc.add hr

def scalarVec (n : Nat) (z : Number) : Batch :=
  let e := zeroVec n
  ⟨⟨z.bits,e,e,e,e,e⟩,z.ok⟩

theorem scalarVec_correct {n : Nat} {z : Number} {f : Nat → Int} (h : Number.Models n z f) :
    Batch.Models n (scalarVec n z) (fun i => A.scalar (f i)) := by
  intro hv i hi
  have hz : signed (zeroVec n) i = 0 := valAt_get (a:=0) hi (by decide +kernel)
  simp only [Batch.projectAt,scalarVec,Aff.get,hz,A.scalar]
  exact A.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr
    ⟨h hv i hi,rfl,rfl,rfl,rfl,rfl⟩

theorem scalar_mul_aff (z : Int) (a : A) : (A.scalar z) * a = A.scale z a := by
  change A.mul (A.scalar z) a = _
  simp [A.mul,A.scale,A.scalar,A.rad,show mag 0 = 0 by rfl]

def combination (n : Nat) (x y : Batch) (b : Interval) : Number :=
  Number.hi n (upper n (Batch.add n x (Batch.mul n (scalarVec n b.l) y)))
    (upper n (Batch.add n x (Batch.mul n (scalarVec n b.u) y)))

theorem combination_correct {n : Nat} {x y : Batch} {b : Interval} {f g : Nat → A} {h : Nat → B}
    (hx : Batch.Models n x f) (hy : Batch.Models n y g) (hb : Interval.Represents n b h) :
    Number.Models n (combination n x y b) (fun i => combo (f i) (g i) (h i)) := by
  have hlo := upper_correct (hx.add ((scalarVec_correct hb.1).mul hy))
  have hhi := upper_correct (hx.add ((scalarVec_correct hb.2).mul hy))
  simpa only [scalar_mul_aff,combo,combination] using hlo.hi hhi

def verifyCombo (n : Nat) (x y : Batch) (b : Interval) :=
  Number.test n (combination n x y b) (Number.lit n 0)

theorem verifyCombo_sound {n : Nat} {x y : Batch} {b : Interval}
    (h : verifyCombo n x y b = true) : ∀ i < n,
    combo (x.projectAt i) (y.projectAt i) (b.get i) ≤ 0 := by
  exact (combination_correct (Batch.self n x) (Batch.self n y)
    (Interval.represents n b)).test (Number.literal n 0) h

/-- The four modes of bounding the base and first-order residuals
can be selected independently for different batches. -/
structure Final where
  base : Batch
  part : Batch
  z : Batch
  h : Batch
  survival : Interval
  lag : Batch
  pay : Batch
  basic : Number

def Final.check (n : Nat) (a : Final) : Bool :=
  let q := Batch.mul n a.h a.z
  let b := combination n a.part q a.survival
  (verifyCombo n a.base a.z a.survival ||
    verifyCombo n a.base (Batch.sub n a.z a.lag) a.survival) &&
  (Number.test n b (Number.lit n 0) || Number.test n b a.basic ||
    verifyCombo n (Batch.sub n a.part a.pay) q a.survival)

def Final.matches (a : Final) (i : Nat) (p : Panel) (j : Kind) (s : Local) : Prop :=
  let x := Oracle.evalvars Oracle.table j s
  let y := Oracle.evalsetup Oracle.table p j s x
  a.base.projectAt i = y.base ∧ a.part.projectAt i = y.part ∧ a.z.projectAt i = y.Z ∧
    a.h.projectAt i = x.h ∧ a.survival.get i = y.σ ∧
    a.lag.projectAt i = Oracle.evallag Oracle.table j s x ∧
    a.pay.projectAt i = Oracle.evalpay Oracle.table j s x ∧
    a.basic.get i = Oracle.evalbasic Oracle.table j s

theorem Final.check_sound {n i : Nat} {a : Final} {p : Panel} {j : Kind} {s : Local}
    (h : a.check n = true) (hi : i < n) (hmatch : a.matches i p j s) :
    Oracle.evalpass Oracle.table p j s = true := by
  obtain ⟨hb,hp,hz,hh,hs,hl,hy,hd⟩ := hmatch
  let x := Oracle.evalvars Oracle.table j s
  let y := Oracle.evalsetup Oracle.table p j s x
  have hg := Interval.represents n a.survival
  have hq := (Batch.self n a.h).mul (Batch.self n a.z)
  have hdirect := combination_correct (Batch.self n a.part) hq hg
  simp only [check,Bool.and_eq_true,Bool.or_eq_true] at h
  change (Oracle.evalR0 Oracle.table j s x y && Oracle.evalR1 Oracle.table j s x y) = true
  rw [Oracle.evalR0,Oracle.evalR1,Bool.and_eq_true]
  constructor
  · rcases h.1 with hm|hm
    · apply Bool.or_eq_true_iff.mpr
      left
      have hv := verifyCombo_sound hm i hi
      rw [hb,hz,hs] at hv
      exact decide_eq_true hv
    · have hm' := combination_correct (Batch.self n a.base)
        ((Batch.self n a.z).sub (Batch.self n a.lag)) hg
      have hv := hm'.test (Number.literal n 0) hm i hi
      rw [hb,hz,hl,hs] at hv
      exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true hv))
  · rcases h.2 with (hm|hm)|hm
    · have hv := hdirect.test (Number.literal n 0) hm i hi
      rw [hp,hh,hz,hs] at hv
      exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl (decide_eq_true hv))))
    · have hv := hdirect.test (Number.self n _) hm i hi
      rw [hp,hh,hz,hs,hd] at hv
      exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr (decide_eq_true hv))))
    · have hm' := combination_correct ((Batch.self n a.part).sub (Batch.self n a.pay)) hq hg
      have hv := hm'.test (Number.literal n 0) hm i hi
      rw [hp,hy,hh,hz,hs] at hv
      exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true hv))

end FreeOrder.FullInfo.Packed
