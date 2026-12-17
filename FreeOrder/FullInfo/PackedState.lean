import FreeOrder.FullInfo.PackedResidual
import FreeOrder.FullInfo.PackedIndirect

/-! All twelve affine variables used in a leaf. The panel checker
uses a separate collection of four squashed variables. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

structure State where
  r : Batch
  a : Batch
  k : Batch
  h : Batch
  w : Batch
  Y : Batch
  e : Batch
  v : Batch
  F : Batch
  H : Batch
  P : Batch
  ph : Batch

structure State.Models (d : State) (n : Nat) (x : Nat → Vars) : Prop where
  r : Batch.Models n d.r (fun i => (x i).r)
  a : Batch.Models n d.a (fun i => (x i).a)
  k : Batch.Models n d.k (fun i => (x i).k)
  h : Batch.Models n d.h (fun i => (x i).h)
  w : Batch.Models n d.w (fun i => (x i).w)
  Y : Batch.Models n d.Y (fun i => (x i).Y)
  e : Batch.Models n d.e (fun i => (x i).e)
  v : Batch.Models n d.v (fun i => (x i).v)
  F : Batch.Models n d.F (fun i => (x i).F)
  H : Batch.Models n d.H (fun i => (x i).H)
  P : Batch.Models n d.P (fun i => (x i).P)
  ph : Batch.Models n d.ph (fun i => (x i).ph)

def LocalData.state (d : LocalData) (n : Nat) (j : Kind) (w : Hints) (ih : Batch.InverseHint) : State :=
  let u := d.inputs n j w
  let r := Interval.varX n d.r
  let a := Interval.varY n d.a
  let k := Interval.varZ n d.k
  let h := Batch.thin n (Batch.mul n a k) d.sH
  let v := Batch.approximate n r d.expMid (Interval.neg n d.sV)
  let F := Batch.approximate n r d.cdfMid (Interval.mul n d.r d.sV)
  let H := Batch.inverse n (Batch.sub n
    (Batch.add n (Batch.literal n unit) (Interval.ball n (Interval.lit n alpha))) F)
    (Interval.sub n (Interval.lit n (C 1+alpha)) d.sF) ih
  let P := Batch.add n H (Batch.scale n tau.lo (Batch.sub n u.Y F))
  ⟨r,a,k,h,u.w,u.Y,u.e,v,F,H,P,d.phi⟩

variable {n : Nat} {d : LocalData} {s : Nat → Local} {j : Kind} {x : Nat → Vars}

theorem LocalData.state_correct (hd : d.Valid n s j) (w : Hints) (ih : Batch.InverseHint) :
    (d.state n j w ih).Models n (fun i => evalvars table j (s i)) := by
  obtain ⟨hr,ha,hk,hu,hh,hv,hw,hy,he,hf,hexp,hcdf,hphi⟩ := hd
  have hH := (ha.varY.mul hk.varZ).thin hh
  have hV := hr.varX.approximate hexp hv.neg
  have hW := (hV.mul hk.varZ).thin hw
  have hF := hr.varX.approximate hcdf (hr.mul hv)
  have hInv := (((Batch.lit n unit).add (Interval.constant n alpha).ball).sub hF).inverse
    ((Interval.constant n (C 1+alpha)).sub hf) ih
  have hY : Batch.Models n (d.inputs n j w).Y (fun i => (evalvars table j (s i)).Y) := by
    cases j with
    | small => exact (hu.varU.mul hk.varZ).thin hy
    | long => exact hu.varU
    | post => exact Batch.lit n unit
  have hE : Batch.Models n (d.inputs n j w).e (fun i => (evalvars table j (s i)).e) := by
    cases j with
    | small => exact hu.varU
    | long | post => exact (hY.mul (hk.varZ.inverse hk w.k)).thin he
  exact ⟨hr.varX,ha.varY,hk.varZ,hH,hW,hY,hE,hV,hF,hInv,
    hInv.add ((hY.sub hF).scale tau.lo),hphi⟩

def State.ofCorrection (v : State) (d : LocalData) : Correction :=
  ⟨v.Y,v.v,v.a,v.w,d.sY,d.sV,d.a,d.sW⟩

theorem State.Models.ofCorrection {v : State} (hv : v.Models n x) (hd : d.Valid n s j) :
    (v.ofCorrection d).Good n s x := by
  obtain ⟨_,ha,_,_,_,hsv,hw,hy,_⟩ := hd
  exact ⟨hv.Y,hv.v,hv.a,hv.w,hy,hsv,ha,hw⟩

def expandedPoly (p : Panel) (j : Kind) (s : Local) (x : Vars) :=
  p.poly ((A.times 6 x.v).squash (C 6*s.v)) x.Y (x.h.squash s.h) (x.w.squash s.w) x.w x.e j.pre

theorem LocalData.poly_correct {p : Panel} {w : Hints}
    (hd : d.Valid n s j) (h : InputsOK (d.inputs n j w) = true)
    (hp : ((d.inputs n j w).eval n p j.pre).ok = true) :
    Batch.Models n ((d.inputs n j w).eval n p j.pre).base
      (fun i => (expandedPoly p j (s i) (evalvars table j (s i))).1) ∧
    Batch.Models n ((d.inputs n j w).eval n p j.pre).part
      (fun i => (expandedPoly p j (s i) (evalvars table j (s i))).2) := by
  have he (i : Nat) (hi : i < n) :
      (((d.inputs n j w).eval n p j.pre).base.projectAt i,
       ((d.inputs n j w).eval n p j.pre).part.projectAt i) =
      expandedPoly p j (s i) (evalvars table j (s i)) := by
    obtain ⟨hX,hY,hH,hL,hw,he⟩ := match_inputs hd w hi h
    unfold Inputs.eval at hp ⊢
    rw [Batch.panel_get hp i hi,hX,hY,hH,hL,hw,he]
    rfl
  exact ⟨fun _ i hi => congrArg Prod.fst (he i hi),fun _ i hi => congrArg Prod.snd (he i hi)⟩

def State.storagePair (v : State) (d : LocalData) (n : Nat) (j : Kind) (p : Panel)
    (w : Hints) (r : Correction.Seeds) :=
  let u := (d.inputs n j w).eval n p j.pre
  (v.ofCorrection d).finish n p j r u.base u.part

theorem State.storage_correct {v : State} {p : Panel} {w : Hints}
    (hd : d.Valid n s j) (hv : v.Models n (fun i => evalvars table j (s i)))
    (h : InputsOK (d.inputs n j w) = true) (hp : ((d.inputs n j w).eval n p j.pre).ok = true)
    (r : Correction.Seeds) :
    Batch.Models n (v.storagePair d n j p w r).1
      (fun i => (storage p j (s i) (evalvars table j (s i))).1) ∧
    Batch.Models n (v.storagePair d n j p w r).2
      (fun i => (storage p j (s i) (evalvars table j (s i))).2) := by
  obtain ⟨h1,h2⟩ := LocalData.poly_correct hd h hp
  exact (hv.ofCorrection hd).finish p j r h1 h2

end FreeOrder.FullInfo.Packed
