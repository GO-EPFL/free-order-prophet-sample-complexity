import FreeOrder.FullInfo.PackedInputs

/-! A standalone Boolean test for all leaves certified without the
payment term. Select the delayed alternative only on batches which
use it. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

structure SurvivalRead where
  price : Endpoints
  centerPrice : Endpoints
  lower : Source
  upper : Source
  wide : Recips
  mLow : Recips
  mHigh : Recips

def SurvivalRead.Valid (a : SurvivalRead) (n : Nat) :=
  a.price.Valid n Sample.U ∧ a.centerPrice.Valid n Sample.U ∧
  a.lower.Valid n Sample.v ∧ a.upper.Valid n Sample.v

def SurvivalRead.weight (a : SurvivalRead) (n : Nat) (q : Region) :=
  weightRange n q.F a.mLow a.mHigh

def SurvivalRead.low (a : SurvivalRead) (n : Nat) (j : Kind) (q : Region) :=
  (exponent n j q.box.a q.more.W (a.weight n q)).u

def SurvivalRead.high (a : SurvivalRead) (n : Nat) (j : Kind) (q : Region) :=
  let b := minRate n q.v a.price.rising a.wide
  Number.hi n (Number.lit n 0) (exponent n j q.box.a q.more.W b.point).l

def SurvivalRead.test (a : SurvivalRead) (n : Nat) (j : Kind) (q : Region) :=
  a.price.across n q.box.r && a.centerPrice.across n (Interval.center n q.box.r).point &&
    a.lower.hit n (a.low n j q) && a.upper.hit n (a.high n j q)

def SurvivalRead.eval (a : SurvivalRead) (n : Nat) (j : Kind) (q : Region) :=
  Interval.mk (interpolate n (a.low n j q) a.lower.asInterval).l
    (interpolate n (a.high n j q) a.upper.asInterval).u

variable {n depth : Nat} {p : Panel} {j : Kind} {q : Region} {s : Nat → Local}

theorem SurvivalRead.Valid.sound {a : SurvivalRead} (h : a.Valid n)
    (hq : q.Valid n s) (ht : a.test n j q = true) :
    Interval.Represents n (a.eval n j q) (fun i => evalsurvival table j (s i)) ∧
    Interval.Represents n a.centerPrice.rising (fun i => evalinc table Sample.U (pt (s i).box.r.mid)) := by
  simp only [test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hp,hc⟩,hl⟩,hu⟩ := ht
  have hv := (h.1.across hq.box.r hp).1
  have hm := weightRange_correct hq.F a.mLow a.mHigh
  have hmin := minRate_correct hq.v hv a.wide
  have he := (exponent_correct hq.more.W hq.box.a hm j).2
  have he' := (Number.literal n 0).hi (exponent_correct hq.more.W hq.box.a hmin.point j).1
  exact ⟨joinEnds (h.2.2.1.point he hl).1 (h.2.2.2.point he' hu).1,
    (h.2.1.across (hq.box.r.1.midpoint hq.box.r.2).point hc).1⟩

structure MainRead where
  input : InputsRead
  survival : SurvivalRead
  w : Hints
  h : Batch.InverseHint
  extra : Batch.InverseHint
  correction : Correction.Seeds

def MainRead.Valid (a : MainRead) (n : Nat) := a.input.Valid n ∧ a.survival.Valid n

def MainRead.state (a : MainRead) (n : Nat) (j : Kind) (q : Region) :=
  (a.input.eval n q).state n j a.w a.h

def MainRead.test (a : MainRead) (n : Nat) (p : Panel) (j : Kind) (q : Region) :=
  let d := a.input.eval n q
  let u := d.inputs n j a.w
  a.input.test n q && a.survival.test n j q && InputsOK u && (u.eval n p j.pre).ok

def MainRead.eval (a : MainRead) (n : Nat) (p : Panel) (j : Kind) (q : Region) :=
  let d := a.input.eval n q
  let v := a.state n j q
  let z := v.slope n d j a.extra (a.survival.weight n q) a.survival.centerPrice.rising
  v.residual n d p j a.w a.correction z (a.survival.eval n j q)

theorem MainRead.Valid.sound {a : MainRead} (h : a.Valid n) (hq : q.Valid n s)
    (ht : a.test n p j q = true) :
    (a.input.eval n q).Valid n s j ∧
    (a.state n j q).Models n (fun i => fixedVars j (s i)) ∧
    (a.eval n p j q).Models n s p j := by
  simp only [test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hi,hσ⟩,hu⟩,hp⟩ := ht
  have hd := h.1.sound hq hi j
  have hv := LocalData.state_correct hd a.w a.h
  obtain ⟨hs,hc⟩ := h.2.sound hq hσ
  have hm := weightRange_correct hq.F a.survival.mLow a.survival.mHigh
  have hz := hv.slope hd a.extra hm hc
  exact ⟨hd,hv,State.residual_correct hd hv hu hp a.correction hz hs⟩

structure DelayRead where
  psi : PsiAffine
  inv : Batch.InverseHint

def DelayRead.Valid (a : Option DelayRead) (n : Nat) :=
  ∀ t, a = some t → t.psi.Valid n

def firstTest (a : Option DelayRead) (n : Nat) (j : Kind) (q : Region) (v : State) (y : Residual) :=
  match a with
  | none => y.first n
  | some t => t.psi.test n v.h q.h && y.delayed n (v.delay n j t.inv q.more.L (t.psi.eval n v.h q.h))

theorem firstTest_correct {a : Option DelayRead} {v : State} {y : Residual}
    (h : DelayRead.Valid a n) (hq : q.Valid n s)
    (hv : v.Models n (fun i => fixedVars j (s i))) (hy : y.Models n s p j)
    (ht : firstTest a n j q v y = true) : First s n p j := by
  cases a with
  | none => exact hy.first ht
  | some t =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
    have hp := (h t rfl).sound hv.h hq.h ha
    exact hy.delayed (hv.delay t.inv hq.more.L hp) hb

structure LeafData where
  region : ContractData
  main : MainRead
  delay : Option DelayRead

def LeafData.Valid (a : LeafData) (n : Nat) :=
  a.region.Valid n ∧ a.main.Valid n ∧ DelayRead.Valid a.delay n

def LeafData.test (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) :=
  let q := a.region.eval n j u
  let v := a.main.state n j q
  let y := a.main.eval n p j q
  a.region.test n u && a.main.test n p j q && firstTest a.delay n j q v y

def LeafData.direct (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) :=
  a.test n p j u && (a.main.eval n p j (a.region.eval n j u)).second n

def rows (u : Cubes) (j : Kind) (i : Nat) := evalregion table j (u.get i)

theorem LeafData.Valid.sound {a : LeafData} {u : Cubes}
    (h : a.Valid n) (ht : a.test n p j u = true) :
    let q := a.region.eval n j u
    q.Valid n (rows u j) ∧ (a.main.input.eval n q).Valid n (rows u j) j ∧
    (a.main.state n j q).Models n (fun i => fixedVars j (rows u j i)) ∧
    (a.main.eval n p j q).Models n (rows u j) p j ∧ First (rows u j) n p j := by
  simp only [test,Bool.and_eq_true] at ht
  obtain ⟨⟨hr,hm⟩,hf⟩ := ht
  have hq := h.1.eval (u.valid n) hr j
  obtain ⟨hd,hv,hy⟩ := h.2.1.sound hq hm
  exact ⟨hq,hd,hv,hy,firstTest_correct h.2.2 hq hv hy hf⟩

theorem LeafData.Valid.direct {a : LeafData} {u : Cubes}
    (h : a.Valid n) (ht : a.direct n p j u = true) : Solved p j (depth+1) n u := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨_,_,_,hy,hf⟩ := h.sound ha
  exact Solved.of_pass (passed hf (hy.second hb))

end FreeOrder.FullInfo.Packed
