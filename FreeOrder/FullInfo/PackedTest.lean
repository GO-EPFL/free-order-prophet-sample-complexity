import FreeOrder.FullInfo.PackedSurvival

/-! Four packed residuals suffice when neither the basic nor the refined
payment bound is used. The optional bounds are checked independently and
need only be supplied for the batches where they are used. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

structure Residual where
  base : Batch
  part : Batch
  z : Batch
  h : Batch
  survival : Interval

def fixedVars (j : Kind) (s : Local) := evalvars table j s
def fixedTest (p : Panel) (j : Kind) (s : Local) := evalsetup table p j s (fixedVars j s)

structure Residual.Models (d : Residual) (n : Nat) (s : Nat → Local) (p : Panel) (j : Kind) : Prop where
  base : Batch.Models n d.base (fun i => (fixedTest p j (s i)).base)
  part : Batch.Models n d.part (fun i => (fixedTest p j (s i)).part)
  z : Batch.Models n d.z (fun i => (fixedTest p j (s i)).Z)
  h : Batch.Models n d.h (fun i => (fixedVars j (s i)).h)
  survival : Interval.Represents n d.survival (fun i => (fixedTest p j (s i)).σ)

def State.residual (v : State) (n : Nat) (d : LocalData) (p : Panel) (j : Kind)
    (w : Hints) (r : Correction.Seeds) (z : Batch) (σ : Interval) : Residual :=
  let b := v.storagePair d n j p w r
  let loss := if j.pre then Batch.literal n 0
    else Batch.scale n tau.lo ((v.ofCorrection d).vi n r)
  let base := Batch.sub n (Batch.add n b.1 (Batch.scale n p.η v.v)) loss
  ⟨base,Batch.add n (Batch.mul n v.h base) b.2,z,v.h,σ⟩

variable {n : Nat} {s : Nat → Local} {p : Panel} {j : Kind} {d : LocalData}
    {v : State} {w : Hints} {q : Residual}

theorem State.residual_correct {z : Batch} {σ : Interval} (hd : d.Valid n s j)
    (hv : v.Models n (fun i => fixedVars j (s i)))
    (h : InputsOK (d.inputs n j w) = true) (hp : ((d.inputs n j w).eval n p j.pre).ok = true)
    (r : Correction.Seeds)
    (hz : Batch.Models n z (fun i => evalZ table j (s i) (fixedVars j (s i))))
    (hs : Interval.Represents n σ (fun i => evalsurvival table j (s i))) :
    (v.residual n d p j w r z σ).Models n s p j := by
  obtain ⟨h1,h2⟩ := State.storage_correct hd hv h hp r
  have hvi := (hv.ofCorrection hd).vi r
  have hl : Batch.Models n (if j.pre then Batch.literal n 0
      else Batch.scale n tau.lo ((v.ofCorrection d).vi n r))
      (fun i => if j.pre then A.C 0 else A.scale tau.lo
        ((fixedVars j (s i)).v*(fixedVars j (s i)).a.inverse (s i).box.a)) := by
    cases j with
    | small | long => exact Batch.lit n 0
    | post => exact hvi.scale tau.lo
  have hb := (h1.add (hv.v.scale p.η)).sub hl
  exact ⟨hb,(hv.h.mul hb).add h2,hz,hv.h,hs⟩

def Residual.first (n : Nat) (q : Residual) := verifyCombo n q.base q.z q.survival
def Residual.second (n : Nat) (q : Residual) :=
  verifyCombo n q.part (Batch.mul n q.h q.z) q.survival
def Residual.delayed (n : Nat) (q : Residual) (l : Batch) :=
  verifyCombo n q.base (Batch.sub n q.z l) q.survival
def Residual.simple (n : Nat) (q : Residual) (b : Number) :=
  Number.test n (combination n q.part (Batch.mul n q.h q.z) q.survival) b
def Residual.refined (n : Nat) (q : Residual) (u : Batch) :=
  verifyCombo n (Batch.sub n q.part u) (Batch.mul n q.h q.z) q.survival

def First (s : Nat → Local) (n : Nat) (p : Panel) (j : Kind) :=
  ∀ i < n, evalR0 table j (s i) (fixedVars j (s i)) (fixedTest p j (s i)) = true
def Second (s : Nat → Local) (n : Nat) (p : Panel) (j : Kind) :=
  ∀ i < n, evalR1 table j (s i) (fixedVars j (s i)) (fixedTest p j (s i)) = true

theorem Residual.Models.first (h : q.Models n s p j) (ht : q.first n = true) :
    First s n p j := by
  intro i hi
  have he := (combination_correct h.base h.z h.survival).test (Number.literal n 0) ht
  exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (he i hi)))

theorem Residual.Models.second (h : q.Models n s p j) (ht : q.second n = true) :
    Second s n p j := by
  intro i hi
  have he := (combination_correct h.part (h.h.mul h.z) h.survival).test (Number.literal n 0) ht
  exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (he i hi)))))

theorem Residual.Models.delayed {l : Batch} (h : q.Models n s p j)
    (hl : Batch.Models n l (fun i => evallag table j (s i) (fixedVars j (s i))))
    (ht : q.delayed n l = true) : First s n p j := by
  intro i hi
  have he := (combination_correct h.base (h.z.sub hl) h.survival).test (Number.literal n 0) ht
  exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (he i hi)))

theorem Residual.Models.simple {b : Number} (h : q.Models n s p j)
    (hb : Number.Models n b (fun i => evalbasic table j (s i)))
    (ht : q.simple n b = true) : Second s n p j := by
  intro i hi
  have he := (combination_correct h.part (h.h.mul h.z) h.survival).test hb ht
  exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (he i hi)))))

theorem Residual.Models.refined {u : Batch} (h : q.Models n s p j)
    (hu : Batch.Models n u (fun i => evalpay table j (s i) (fixedVars j (s i))))
    (ht : q.refined n u = true) : Second s n p j := by
  intro i hi
  have he := (combination_correct (h.part.sub hu) (h.h.mul h.z) h.survival).test (Number.literal n 0) ht
  exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (he i hi)))

theorem passed (ha : First s n p j) (hb : Second s n p j) :
    ∀ i < n, evalpass table p j (s i) = true :=
  fun i hi => Bool.and_eq_true_iff.mpr ⟨ha i hi,hb i hi⟩

theorem Residual.Models.direct (h : q.Models n s p j) (ht : (q.first n && q.second n) = true) :
    ∀ i < n, evalpass table p j (s i) = true :=
  passed (h.first (Bool.and_eq_true_iff.mp ht).1) (h.second (Bool.and_eq_true_iff.mp ht).2)

end FreeOrder.FullInfo.Packed
