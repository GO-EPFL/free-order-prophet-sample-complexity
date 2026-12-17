import FreeOrder.FullInfo.PackedReads

/-! A contraction certificate for one homogeneous batch. Each supplied
table column is already certified in the order of its requesting rows. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

structure ContractData where
  atR : Endpoints
  low : CutRead
  high : CutRead
  inv : Recips
  atGap : Endpoints
  phi : PhiRange
  sinc : Endpoints
  th : Endpoints
  w : ClosureHints

structure ContractData.Valid (a : ContractData) (n : Nat) : Prop where
  atR : a.atR.Valid n Sample.v
  low : a.low.Valid n
  high : a.high.Valid n
  atGap : a.atGap.Valid n Sample.v
  phi : a.phi.Valid n
  sinc : a.sinc.Valid n Sample.sinc
  th : a.th.Valid n Sample.th

namespace ContractData

def lower (a : ContractData) (n : Nat) (u : Cubes) :=
  let v := a.atR.discount n u.r
  (Interval.add n (Interval.sub n (Interval.lit n (C 1)) u.a) (Interval.mul n v v)).u

def upper (a : ContractData) (n : Nat) (u : Cubes) :=
  let v := a.atR.discount n u.r
  (Interval.add n u.a (Interval.mul n v v)).u

def middle (a : ContractData) (n : Nat) (u : Cubes) :=
  contract n u (a.atR.discount n u.r)
    (Cutoff.answer n (a.lower n u) a.low.k) (Cutoff.answer n (a.upper n u) a.high.k) a.inv

def fields (a : ContractData) (n : Nat) (u : Cubes) : Fields :=
  let z := a.middle n u
  ⟨a.atR.discount n u.r,a.atR.coord n u.r,a.atGap.discount n z.R,a.atGap.coord n z.R,
    a.phi.eval n z.h,a.sinc.falling,a.th.falling⟩

def test (a : ContractData) (n : Nat) (u : Cubes) :=
  let z := a.middle n u
  a.atR.same n u.r && a.low.hit n (a.lower n u) && a.high.hit n (a.upper n u) &&
    a.atGap.same n z.R && a.phi.hit n z.h && a.sinc.across n z.h && a.th.across n z.h

def eval (a : ContractData) (n : Nat) (j : Kind) (u : Cubes) :=
  close n j u (a.middle n u) (a.fields n u) a.w

variable {n depth : Nat} {a : ContractData} {u : Cubes} {f : Nat → Cube}
    {p : Panel} {j : Kind}

theorem Valid.eval (h : a.Valid n) (hu : u.Valid n f) (ht : a.test n u = true) (j : Kind) :
    (a.eval n j u).Valid n (fun i => evalregion table j (f i)) := by
  simp only [test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨hr,hl⟩,hu'⟩,hg⟩,hp⟩,hs⟩,ht⟩ := ht
  obtain ⟨hv,hF⟩ := h.atR.same hu.r hr
  have hq := hv.mul hv
  have low := h.low.sound (((Interval.constant n (C 1)).sub hu.a).add hq).2 hl
  have high := h.high.sound (hu.a.add hq).2 hu'
  have hm : (a.middle n u).Valid n table f := contract_correct hu hv low high a.inv
  obtain ⟨hz,hFz⟩ := h.atGap.same hm.R hg
  have hf : (a.fields n u).Valid n table f := ⟨hv,hF,hz,hFz,h.phi.sound hm.h hp,
    (h.sinc.across hm.h hs).2,(h.th.across hm.h ht).2⟩
  exact close_correct hu hm hf a.w j

def empty (a : ContractData) (n : Nat) (j : Kind) (u : Cubes) :=
  a.test n u && (a.eval n j u).empty n

theorem Valid.empty (h : a.Valid n) (ht : a.empty n j u = true) :
    Solved p j (depth+1) n u := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
  exact Solved.of_empty (h.eval (u.valid n) ha j) hb

def branch (a : ContractData) (n : Nat) (j : Kind) (u : Cubes) (d : Coord) (x y : Number) :=
  a.test n u && branchesOK n (a.eval n j u).box j d x y

def children (a : ContractData) (n : Nat) (j : Kind) (u : Cubes) (d : Coord) :=
  halves n (a.eval n j u).box d

theorem Valid.branch {d : Coord} {x y : Number}
    (h : a.Valid n) (ht : a.branch n j u d x y = true)
    (hl : Solved p j depth n (a.children n j u d).1)
    (hr : Solved p j depth n (a.children n j u d).2) :
    Solved p j (depth+1) n u := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
  exact Solved.pair (h.eval (u.valid n) ha j).box hb hl hr

def branchTo (a : ContractData) (n : Nat) (j : Kind) (u : Cubes) (d : Coord)
    (x y : Number) (left right : Cubes) :=
  let pair := a.children n j u d
  a.branch n j u d x y && left.equal n pair.1 && right.equal n pair.2

theorem Valid.branchTo {d : Coord} {x y : Number} {left right : Cubes}
    (h : a.Valid n) (ht : a.branchTo n j u d x y left right = true)
    (hl : Solved p j depth n left) (hr : Solved p j depth n right) :
    Solved p j (depth+1) n u := by
  simp only [ContractData.branchTo,Bool.and_eq_true] at ht
  exact h.branch ht.1.1 (hl.replace ht.1.2) (hr.replace ht.2)

end ContractData
end FreeOrder.FullInfo.Packed
