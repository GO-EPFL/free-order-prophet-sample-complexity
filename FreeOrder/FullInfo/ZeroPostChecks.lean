import FreeOrder.FullInfo.ZeroPostInv

/-! The storage charge divides by the weight, which can be as small
as 1/500. Reuse the certified panel, survival and sign calculations
with the stable inverse in the storage terms. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle
namespace Correction
open Batch

variable {n : Nat} {d : Correction} {s : Nat → Local} {x : Nat → Vars}
def safeVi (n : Nat) (d : Correction) (r : Seeds) := Batch.mul n d.v (Batch.stableInverse n d.a d.sa r.a)

def safeCorrection1 (n : Nat) (d : Correction) (p : Panel) (r : Seeds) :=
  let g := d.floorArg n
  let t := Number.lo n d.sw.l g.l
  let o := Number.lit n 1
  let b := Batch.literal n unit
  let y := Batch.choose n o t d.w b
  let q := Interval.choose n o t d.sw (Interval.lit n (C 1))
  let u := Batch.mul n (Batch.sub n b d.Y) (Batch.inverse n y q r.w)
  let f := Batch.mul n (Batch.mul n (Batch.polyQ n p d.Y) (d.safeVi n r)) (Batch.sub n b (Batch.mul n u u))
  Batch.choose n o t f (d.inactive n p r)

def safeFinish (n : Nat) (d : Correction) (p : Panel) (j : Kind) (r : Seeds) (b c : Batch) :=
  if j.pre then (Batch.sub n b (d.correction0 n p r),Batch.sub n c (d.safeCorrection1 n p r))
  else
    let q := Batch.mul n (Batch.polyQ n p d.Y) (d.safeVi n r)
    (Batch.add n b (Batch.add n q q),Batch.sub n c q)

theorem Good.safeVi (h : d.Good n s x) (r : Seeds) :
    Models n (d.safeVi n r) (fun i => (x i).v*(x i).a.inverse (s i).box.a) :=
  h.v.mul (h.a.stableInverse h.sa r.a)

theorem Good.safeCorrection1 (h : d.Good n s x) (p : Panel) (r : Seeds) :
    Models n (d.safeCorrection1 n p r) (fun i =>
      if 0 < (s i).w.lo && 0 < (G (s i)).lo then
        let u := (A.C 1-(x i).Y)*(x i).w.inverse (s i).w
        p.q (x i).Y*((x i).v*(x i).a.inverse (s i).box.a)*(A.C 1-u*u)
      else A.ball (p.qB (s i).Y*((s i).v*(s i).box.a.flip)*(C 1-(C 1-R (s i)).sec).pct)) := by
  have ht := h.sw.1.lo h.floorArg.1
  have ho := Number.literal n 1
  have hb := lit n unit
  have hy := h.w.choose hb ho ht
  have hq := h.sw.choose (Interval.constant n (C 1)) ho ht
  have hu := (hb.sub h.Y).mul (hy.inverse hq r.w)
  have hf := ((h.Y.polyQ p).mul (h.safeVi r)).mul (hb.sub (hu.mul hu))
  have he := hf.choose (h.inactive p r) ho ht
  intro H i hi
  refine (he H i hi).trans ?_
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  by_cases hl : 1 ≤ min (s i).w.lo (G (s i)).lo
  · simp only [if_pos hl,if_pos (show 0 < (s i).w.lo ∧ 0 < (G (s i)).lo by omega)]
    rfl
  · rw [if_neg hl,if_neg (by omega)]

theorem Good.safeFinish {b c : Batch} {f g : Nat → A} (h : d.Good n s x) (p : Panel)
    (j : Kind) (r : Seeds) (hb : Models n b f) (hc : Models n c g) :
    Models n (d.safeFinish n p j r b c).1 (fun i => (residualPart p j (s i) (x i) (f i,g i)).1) ∧
    Models n (d.safeFinish n p j r b c).2 (fun i => (residualPart p j (s i) (x i) (f i,g i)).2) := by
  have hq := (h.Y.polyQ p).mul (h.safeVi r)
  cases j with
  | small | long => exact ⟨hb.sub (h.correction0 p r),hc.sub (h.safeCorrection1 p r)⟩
  | post => exact ⟨hb.add hq.twice,hc.sub hq⟩

end Correction

variable {n depth : Nat} {s : Nat → Local} {j : Kind} {d : LocalData} {v : State} {q : Region} {p : Panel} {w : Hints} {u : Cubes} {a : LeafData}
def State.safeStorage (v : State) (d : LocalData) (n : Nat) (j : Kind) (p : Panel)
    (w : Hints) (r : Correction.Seeds) :=
  let u := (d.inputs n j w).eval n p j.pre
  (v.ofCorrection d).safeFinish n p j r u.base u.part

theorem State.safeStorage_correct {v : State} {p : Panel} {w : Hints}
    (hd : d.Valid n s j) (hv : v.Models n (fun i => evalvars table j (s i)))
    (h : InputsOK (d.inputs n j w) = true) (hp : ((d.inputs n j w).eval n p j.pre).ok = true)
    (r : Correction.Seeds) :
    Batch.Models n (v.safeStorage d n j p w r).1
      (fun i => (storage p j (s i) (evalvars table j (s i))).1) ∧
    Batch.Models n (v.safeStorage d n j p w r).2
      (fun i => (storage p j (s i) (evalvars table j (s i))).2) := by
  obtain ⟨h1,h2⟩ := LocalData.poly_correct hd h hp
  exact (hv.ofCorrection hd).safeFinish p j r h1 h2

def State.safeResidual (v : State) (n : Nat) (d : LocalData) (p : Panel) (j : Kind)
    (w : Hints) (r : Correction.Seeds) (z : Batch) (σ : Interval) : Residual :=
  let b := v.safeStorage d n j p w r
  let loss := if j.pre then Batch.literal n 0
    else Batch.scale n tau.lo ((v.ofCorrection d).safeVi n r)
  let base := Batch.sub n (Batch.add n b.1 (Batch.scale n p.η v.v)) loss
  ⟨base,Batch.add n (Batch.mul n v.h base) b.2,z,v.h,σ⟩

theorem State.safeResidual_correct {z : Batch} {σ : Interval} (hd : d.Valid n s j)
    (hv : v.Models n (fun i => fixedVars j (s i)))
    (h : InputsOK (d.inputs n j w) = true) (hp : ((d.inputs n j w).eval n p j.pre).ok = true)
    (r : Correction.Seeds)
    (hz : Batch.Models n z (fun i => evalZ table j (s i) (fixedVars j (s i))))
    (hs : Interval.Represents n σ (fun i => evalsurvival table j (s i))) :
    (v.safeResidual n d p j w r z σ).Models n s p j := by
  obtain ⟨h1,h2⟩ := State.safeStorage_correct hd hv h hp r
  have hvi := (hv.ofCorrection hd).safeVi r
  have hl : Batch.Models n (if j.pre then Batch.literal n 0
      else Batch.scale n tau.lo ((v.ofCorrection d).safeVi n r))
      (fun i => if j.pre then A.C 0 else A.scale tau.lo
        ((fixedVars j (s i)).v*(fixedVars j (s i)).a.inverse (s i).box.a)) := by
    cases j with
    | small | long => exact Batch.lit n 0
    | post => exact hvi.scale tau.lo
  have hb := (h1.add (hv.v.scale p.η)).sub hl
  exact ⟨hb,(hv.h.mul hb).add h2,hz,hv.h,hs⟩

def MainRead.safeEval (a : MainRead) (n : Nat) (p : Panel) (j : Kind) (q : Region) :=
  let d := a.input.eval n q
  let v := a.state n j q
  let z := v.slope n d j a.extra (a.survival.weight n q) a.survival.centerPrice.rising
  v.safeResidual n d p j a.w a.correction z (a.survival.eval n j q)

theorem MainRead.Valid.safeSound {a : MainRead} (h : a.Valid n) (hq : q.Valid n s)
    (ht : a.test n p j q = true) :
    (a.input.eval n q).Valid n s j ∧
    (a.state n j q).Models n (fun i => fixedVars j (s i)) ∧
    (a.safeEval n p j q).Models n s p j := by
  simp only [MainRead.test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hi,hσ⟩,hu⟩,hp⟩ := ht
  have hd := h.1.sound hq hi j
  have hv := LocalData.state_correct hd a.w a.h
  obtain ⟨hs,hc⟩ := h.2.sound hq hσ
  have hm := weightRange_correct hq.F a.survival.mLow a.survival.mHigh
  have hz := hv.slope hd a.extra hm hc
  exact ⟨hd,hv,State.safeResidual_correct hd hv hu hp a.correction hz hs⟩

namespace Safe
def LeafData.test (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) :=
  let q := a.region.eval n j u
  let v := a.main.state n j q
  let y := a.main.safeEval n p j q
  a.region.test n u && a.main.test n p j q && firstTest a.delay n j q v y

def LeafData.direct (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) :=
  LeafData.test a n p j u && (a.main.safeEval n p j (a.region.eval n j u)).second n

theorem sound {a : LeafData} {u : Cubes}
    (h : a.Valid n) (ht : LeafData.test a n p j u = true) :
    let q := a.region.eval n j u
    q.Valid n (rows u j) ∧ (a.main.input.eval n q).Valid n (rows u j) j ∧
    (a.main.state n j q).Models n (fun i => fixedVars j (rows u j i)) ∧
    (a.main.safeEval n p j q).Models n (rows u j) p j ∧ First (rows u j) n p j := by
  simp only [LeafData.test,Bool.and_eq_true] at ht
  obtain ⟨⟨hr,hm⟩,hf⟩ := ht
  have hq := h.1.eval (u.valid n) hr j
  obtain ⟨hd,hv,hy⟩ := h.2.1.safeSound hq hm
  exact ⟨hq,hd,hv,hy,firstTest_correct h.2.2 hq hv hy hf⟩

theorem direct {a : LeafData} {u : Cubes}
    (h : a.Valid n) (ht : LeafData.direct a n p j u = true) : Solved p j (depth+1) n u := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨_,_,_,hy,hf⟩ := sound h ha
  exact Solved.of_pass (passed hf (hy.second hb))

def LeafData.basic (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) (b : BasicRead) :=
  let q := a.region.eval n j u
  let d := a.main.input.eval n q
  let m := a.main.survival.weight n q
  let y := a.main.safeEval n p j q
  LeafData.test a n p j u && b.test n j q d m && y.simple n (b.eval n j q d m)

def LeafData.refined (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) (b : RefinedRead) :=
  let q := a.region.eval n j u
  let d := a.main.input.eval n q
  let v := a.main.state n j q
  let y := a.main.safeEval n p j q
  LeafData.test a n p j u && b.test n j q v d && y.refined n (b.eval n j q v d)

theorem basic {b : BasicRead} (h : a.Valid n) (hb : b.Valid n)
    (ht : LeafData.basic a n p j u b = true) : Solved p j (depth+1) n u := by
  simp only [LeafData.basic,Bool.and_eq_true] at ht
  obtain ⟨⟨ha,hb'⟩,hc⟩ := ht
  obtain ⟨hq,hd,_,hy,hf⟩ := sound h ha
  have hm := weightRange_correct hq.F a.main.survival.mLow a.main.survival.mHigh
  exact Solved.of_pass (passed hf (hy.simple (hb.sound hq hd hm hb') hc))

theorem refined {b : RefinedRead} (h : a.Valid n) (hb : b.Valid n)
    (ht : LeafData.refined a n p j u b = true) : Solved p j (depth+1) n u := by
  simp only [LeafData.refined,Bool.and_eq_true] at ht
  obtain ⟨⟨ha,hb'⟩,hc⟩ := ht
  obtain ⟨hq,hd,hv,hy,hf⟩ := sound h ha
  exact Solved.of_pass (passed hf (hy.refined (hb.sound hq hd hv hb') hc))

def Wide.direct (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) :=
  let q := Packed.Wide.eval a.region n j u
  let v := a.main.state n j q
  let y := a.main.safeEval n p j q
  a.region.test n u && a.main.test n p j q && firstTest a.delay n j q v y && y.second n

theorem Wide.direct_correct {b : LeafData}
    (h : b.Valid n) (ht : Wide.direct b n p j u = true) : Solved p j (depth+1) n u := by
  simp only [Wide.direct,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hr,hm⟩,hf⟩,hb⟩ := ht
  have hq := Packed.Wide.eval_correct h.1 (u.valid n) hr j
  obtain ⟨_,hv,hy⟩ := h.2.1.safeSound hq hm
  exact Solved.of_pass (passed (firstTest_correct h.2.2 hq hv hy hf) (hy.second hb))

end Safe
end FreeOrder.FullInfo.Packed
