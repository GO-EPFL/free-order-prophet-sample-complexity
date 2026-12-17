import FreeOrder.FullInfo.PackedBridge
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

structure LocalData where
  r : Interval
  a : Interval
  k : Interval
  u : Interval
  sH : Interval
  sV : Interval
  sW : Interval
  sY : Interval
  sE : Interval
  sF : Interval
  expMid : Interval
  cdfMid : Interval
  phi : Batch

def LocalData.Valid (d : LocalData) (n : Nat) (s : Nat → Local) (j : Kind) : Prop :=
  Interval.Represents n d.r (fun i => (s i).box.r) ∧
  Interval.Represents n d.a (fun i => (s i).box.a) ∧
  Interval.Represents n d.k (fun i => (s i).box.k) ∧
  Interval.Represents n d.u (fun i => (s i).box.b) ∧
  Interval.Represents n d.sH (fun i => (s i).h) ∧
  Interval.Represents n d.sV (fun i => (s i).v) ∧
  Interval.Represents n d.sW (fun i => (s i).w) ∧
  Interval.Represents n d.sY (fun i => (s i).Y) ∧
  Interval.Represents n d.sE (fun i => (s i).e) ∧
  Interval.Represents n d.sF (fun i => (s i).F) ∧
  Interval.Represents n d.expMid (fun i => evalvPoint table (s i).box.r.mid) ∧
  Interval.Represents n d.cdfMid (fun i => evalFPoint table (s i).box.r.mid) ∧
  Batch.Models n d.phi (fun i => (evalvars table j (s i)).ph)

structure Hints where
  k : Batch.InverseHint
  h : Batch.InverseHint
  x : Batch.InverseHint
  a : Batch.InverseHint
  l : Batch.InverseHint

def LocalData.inputs (d : LocalData) (n : Nat) (j : Kind) (w : Hints) : Inputs :=
  let r := Interval.varX n d.r
  let a := Interval.varY n d.a
  let k := Interval.varZ n d.k
  let u := Interval.varU n d.u
  let h := Batch.thin n (Batch.mul n a k) d.sH
  let v := Batch.approximate n r d.expMid (Interval.neg n d.sV)
  let b := Batch.thin n (Batch.mul n v k) d.sW
  let Y := if j = .small then Batch.thin n (Batch.mul n u k) d.sY else
    if j.pre then u else Batch.literal n unit
  let e := if j = .small then u else
    Batch.thin n (Batch.mul n Y (Batch.inverse n k d.k w.k)) d.sE
  let X := Batch.squash n (Batch.times6 n v) (Interval.mul n (Interval.lit n (C 6)) d.sV) w.x
  ⟨X,Y,Batch.squash n h d.sH w.h,Batch.squash n b d.sW w.l,b,e⟩

def InputsOK (u : Inputs) : Bool :=
  u.X.ok && u.Y.ok && u.H.ok && u.L.ok && u.w.ok && u.e.ok

theorem LocalData.match_inputs {n i : Nat} {d : LocalData} {s : Nat → Local} {j : Kind}
    (hd : d.Valid n s j) (w : Hints) (hi : i < n) (h : InputsOK (d.inputs n j w) = true) :
    (d.inputs n j w).matchRow i (s i) j := by
  obtain ⟨hr,ha,hk,hu,hh,hv,hb,hy,he,_,hexp,_,_⟩ := hd
  have hH := (ha.varY.mul hk.varZ).thin hh
  have hV := hr.varX.approximate hexp hv.neg
  have hW := (hV.mul hk.varZ).thin hb
  have hX := hV.times6.squash ((Interval.constant n (C 6)).mul hv) w.x
  have hHS := hH.squash hh w.h
  have hWS := hW.squash hb w.l
  simp only [InputsOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  refine ⟨hX h1 i hi,?_,hHS h3 i hi,hWS h4 i hi,hW h5 i hi,?_⟩
  · cases j with
    | small => exact (hu.varU.mul hk.varZ).thin hy h2 i hi
    | long => exact hu.varU h2 i hi
    | post => exact Batch.lit n unit h2 i hi
  · cases j with
    | small => exact hu.varU h6 i hi
    | long => exact (hu.varU.mul (hk.varZ.inverse hk w.k)).thin he h6 i hi
    | post => exact ((Batch.lit n unit).mul (hk.varZ.inverse hk w.k)).thin he h6 i hi

theorem LocalData.leaf {n i : Nat} {d : LocalData} {s : Nat → Local} {j : Kind}
    {p : Panel} (hd : d.Valid n s j) (w : Hints) (hi : i < n)
    (h : InputsOK (d.inputs n j w) = true)
    (hp : ((d.inputs n j w).eval n p j.pre).ok = true)
    (hv : shortened p j (s i) (((d.inputs n j w).eval n p j.pre).base.projectAt i,
      ((d.inputs n j w).eval n p j.pre).part.projectAt i) = true) :
    evalpass table p j (s i) = true :=
  batch_leaf hp hi (match_inputs hd w hi h) hv

end FreeOrder.FullInfo.Packed
