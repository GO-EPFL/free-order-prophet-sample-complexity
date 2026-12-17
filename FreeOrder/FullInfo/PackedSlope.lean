import FreeOrder.FullInfo.PackedState
/-! The time derivative and the second bound from delaying the offer.
All arguments supplied by the scalar table are kept explicit. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

variable {n : Nat} {d : LocalData} {s : Nat → Local} {j : Kind} {x : Nat → Vars}
  {v : State}

def State.extraPart (n : Nat) (v : State) (d : LocalData) (j : Kind) (r : Batch.InverseHint) :=
  let one := Batch.literal n unit
  if j.pre then
    let sw := Interval.add n d.sY d.sW
    let o := Number.lit n unit
    let u := Number.lit n 1
    let hm := Interval.lit n Cert.Large.half
    let a := Batch.add n v.Y (Batch.scale n Cert.Large.half.lo v.w)
    let q := Batch.sub n one v.Y
    let inv := Batch.inverse n (Batch.choose n u d.sW.l v.w one) (Interval.safe n d.sW) r
    let b := Batch.sub n one (Batch.scale n Cert.Large.half.lo (Batch.mul n (Batch.mul n q q) inv))
    let m := Interval.minimum n d.sW (Interval.sub n (Interval.lit n (C 1)) d.sY)
    let h := Interval.add n d.sY (Interval.mul n hm m)
    let f := Interval.add n d.sY (Interval.mul n hm d.sW)
    let z := Interval.ball n ⟨h.l,Number.lo n o f.u⟩
    Batch.choose n sw.u o a (Batch.choose n o sw.l (Batch.choose n u d.sW.l b z) z)
  else one

theorem State.Models.extraPart (hv : v.Models n x) (hd : d.Valid n s j) (r : Batch.InverseHint) :
    Batch.Models n (v.extraPart n d j r) (fun i => extra j (s i) (x i)) := by
  obtain ⟨_,_,_,_,_,_,hw,hy,_⟩ := hd
  have one := Batch.lit n unit
  have sw := hy.add hw
  have o := Number.literal n unit
  have u := Number.literal n 1
  have hm := Interval.constant n Cert.Large.half
  have a := hv.Y.add (hv.w.scale Cert.Large.half.lo)
  have q := one.sub hv.Y
  have inv := (hv.w.choose one u hw.1).inverse hw.safe r
  have b := one.sub (((q.mul q).mul inv).scale Cert.Large.half.lo)
  have m := hw.minimum ((Interval.constant n (C 1)).sub hy)
  have he := hy.add (hm.mul m)
  have hf := hy.add (hm.mul hw)
  have hball {a b : Number} {f g : Nat → Int} (ha : Number.Models n a f) (hb : Number.Models n b g) :
      Batch.Models n (Interval.ball n ⟨a,b⟩) (fun i => A.ball ⟨f i,g i⟩) :=
    Interval.Represents.ball (f:=fun i => ⟨f i,g i⟩) ⟨ha,hb⟩
  have z := hball he.1 (o.lo hf.2)
  have hfull := a.choose ((b.choose z u hw.1).choose z o sw.1) sw.2 o
  by_cases hj : j.pre = true
  · rw [State.extraPart,if_pos hj]
    intro H i hi
    refine (hfull H i hi).trans ?_
    simp only [extra,hj,ite_true,Bool.and_eq_true,decide_eq_true_eq]
    by_cases hl : 1 ≤ (s i).w.lo
    · simp only [if_pos hl,show 0 < (s i).w.lo by omega,and_true]
      rfl
    · simp only [if_neg hl,show ¬0 < (s i).w.lo by omega,and_false,ite_false,ite_self]
  · rw [State.extraPart,if_neg hj]
    intro H i hi
    refine (one H i hi).trans ?_
    dsimp only
    rw [extra,if_neg hj]
    rfl

def State.slope (n : Nat) (v : State) (d : LocalData) (j : Kind)
    (r : Batch.InverseHint) (m u : Interval) :=
  let mul := Batch.mul n
  let sub := Batch.sub n
  let add := Batch.add n
  let t := Batch.scale n tau.lo
  let dm := mul (mul v.r v.v) (sub (mul v.H v.H) (Batch.literal n tau.lo))
  let f := Interval.mul n d.expMid u
  let t0 := Batch.approximate n v.r f (Interval.neg n (Interval.mul n d.sV m))
  let T := add t0 (t (mul v.v (v.extraPart n d j r)))
  let inc := if j.pre then t v.w else Batch.literal n 0
  let Q := Batch.positive n (sub (add dm inc) (mul (mul (mul v.P v.P) v.v) v.h))
  sub Q (mul v.P T)

theorem State.Models.slope {m u : Interval} (hv : v.Models n (fun i => evalvars table j (s i)))
    (hd : d.Valid n s j) (r : Batch.InverseHint)
    (hm : Interval.Represents n m (fun i => MRange (s i).F))
    (hu : Interval.Represents n u (fun i => evalinc table Sample.U (pt (s i).box.r.mid))) :
    Batch.Models n (v.slope n d j r m u) (fun i => evalZ table j (s i) (evalvars table j (s i))) := by
  have he := hv.extraPart hd r
  obtain ⟨_,_,_,_,_,hs,_,_,_,_,hexp,_⟩ := hd
  have dm := (hv.r.mul hv.v).mul ((hv.H.mul hv.H).sub (Batch.lit n tau.lo))
  have tm := hv.r.approximate (hexp.mul hu) (hs.mul hm).neg
  have ht := tm.add ((hv.v.mul he).scale tau.lo)
  have hq := ((hv.P.mul hv.P).mul hv.v).mul hv.h
  cases j with
  | small | long => exact ((dm.add (hv.w.scale tau.lo)).sub hq).positive.sub (hv.P.mul ht)
  | post => exact ((dm.add (Batch.lit n 0)).sub hq).positive.sub (hv.P.mul ht)

def State.delay (n : Nat) (v : State) (j : Kind) (r : Batch.InverseHint) (l : Interval) (psi : Batch) :=
  let mul := Batch.mul n
  let sub := Batch.sub n
  let add := Batch.add n
  let arg := sub v.r psi
  let L := Batch.thin n (mul v.h v.ph) l
  let z0 := sub (add (Batch.literal n unit) (Interval.ball n (Interval.lit n alpha))) v.F
  let z1 := add z0 (mul (mul v.v L) arg)
  let hs := Batch.inverse n z1 (Interval.maximum n (Batch.box n z1) (Interval.lit n (rat 1 4))) r
  let g := sub (mul v.H hs) (Batch.literal n tau.lo)
  let t := mul (mul (mul g v.v) v.ph) arg
  let z := if j.pre then Batch.scale n tau.lo (mul v.w v.ph) else Batch.literal n 0
  sub (add t z) (mul (mul (mul v.P v.P) v.v) L)

theorem State.Models.delay {l : Interval} {psi : Batch} (hv : v.Models n x)
    (r : Batch.InverseHint) (hl : Interval.Represents n l (fun i => (s i).L))
    (hp : Batch.Models n psi (fun i => evalpsiLinear table (x i).h (s i).h)) :
    Batch.Models n (v.delay n j r l psi) (fun i => evallag table j (s i) (x i)) := by
  have arg := hv.r.sub hp
  have hL := (hv.h.mul hv.ph).thin hl
  have z0 := ((Batch.lit n unit).add (Interval.constant n alpha).ball).sub hv.F
  have z1 := z0.add ((hv.v.mul hL).mul arg)
  have hs := z1.inverse (z1.box.maximum (Interval.constant n (rat 1 4))) r
  have hg := (hv.H.mul hs).sub (Batch.lit n tau.lo)
  have ht := ((hg.mul hv.v).mul hv.ph).mul arg
  have hq := ((hv.P.mul hv.P).mul hv.v).mul hL
  cases j with
  | small | long => exact (ht.add ((hv.w.mul hv.ph).scale tau.lo)).sub hq
  | post => exact (ht.add (Batch.lit n 0)).sub hq

end FreeOrder.FullInfo.Packed
