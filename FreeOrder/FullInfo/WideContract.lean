import FreeOrder.FullInfo.WideProduct
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle
namespace Wide

def close (n : Nat) (j : Kind) (u : Cubes) (z : Contracted) (b : Fields)
    (r : ClosureHints) : Region :=
  let k := z.k
  let m := Interval.mul n
  let L := Wide.mul n z.h b.f
  let D := floorD n u.a b.z r.r r.t r.first
  let s := Interval.sub n b.sinc b.v
  let rootB := Newton.value n (m k b.th).u r.second
  let zero := Number.lit n 0
  let upper := Number.lo n (Number.lit n unit) s.u
  let q := Wide.mul n z.w L
  let range := Interval.mk (Number.hi n zero (Number.add n D q.l))
    (Number.lo n (m k s).u (Number.sub n rootB z.w.l))
  let foot := Interval.mk (Number.hi n zero (Wide.mul n b.v L).l) upper
  let i := Interval.meet n u.b foot
  let bound := Interval.meet n i (m range (Interval.recip n k r.k.l r.k.u))
  let a := if j = .small then Interval.choose n (Number.lit n 1) k.l bound i
    else Interval.meet n u.b range
  let W := if j = .small then Interval.meet n (Interval.enclosure n (m k a)) range else a
  let Y := if j.pre then W else Interval.lit n (C 1)
  let e := if j = .small then a else
    Interval.meet n (m Y (Interval.flip n k r.k.l r.k.u)) ⟨zero,upper⟩
  let d := Interval.meet n (Interval.sub n W q) ⟨D,W.u⟩
  ⟨⟨u.r,u.a,k,a⟩,b.v,b.F,z.h,z.w,Y,e,⟨z.R,b.z,b.Fz,L,d,W⟩⟩

variable {n : Nat} {j : Kind} {u : Cubes} {z : Contracted} {b : Fields}
    {f : Nat → Cube} {c : Nat → Sample}

theorem close_correct (hu : u.Valid n f) (hz : z.Valid n c f) (hb : b.Valid n c f)
    (r : ClosureHints) (j : Kind) :
    (close n j u z b r).Valid n (fun i => evalregion c j (f i)) := by
  have hL := Wide.mul_correct hz.h hb.phiBounds
  have hD := floorD_correct hu.a hb.z r.r r.t r.first
  have hs := hb.sinc.sub hb.v
  have hm := Newton.value_correct (hz.k.mul hb.th).2 r.second
  have h0 := Number.literal n 0
  have upper := (Number.literal n unit).lo hs.2
  have hq := Wide.mul_correct hz.w hL
  have hrange := pairEnds (h0.hi (hD.add hq.1)) ((hz.k.mul hs).2.lo (hm.sub hz.w.1))
  have hfoot := pairEnds (h0.hi (Wide.mul_correct hb.v hL).1) upper
  have ha := chooseSmall j (close_small hz.k (hu.b.meet hfoot) hrange r.k) (hu.b.meet hrange)
  have hW := chooseSmall j ((hz.k.mul ha).enclosure.meet hrange) ha
  have hY := choosePre j hW (Interval.constant n (C 1))
  have he := chooseSmall j ha ((hY.mul (hz.k.flip r.k.l r.k.u)).meet (pairEnds h0 upper))
  have hd := (hW.sub hq).meet (pairEnds hD hW.2)
  exact ⟨⟨hu.r,hu.a,hz.k,ha⟩,hb.v,hb.F,hz.h,hz.w,hY,he,⟨hz.R,hb.z,hb.Fz,hL,hd,hW⟩⟩

def fields (a : ContractData) (n : Nat) (u : Cubes) : Fields :=
  let z := a.middle n u
  ⟨a.atR.discount n u.r,a.atR.coord n u.r,a.atGap.discount n z.R,a.atGap.coord n z.R,
    Wide.range n z.h a.phi,a.sinc.falling,a.th.falling⟩

def eval (a : ContractData) (n : Nat) (j : Kind) (u : Cubes) :=
  close n j u (a.middle n u) (fields a n u) a.w

variable {depth : Nat} {a : ContractData} {p : Panel}

theorem eval_correct (h : a.Valid n) (hu : u.Valid n f) (ht : a.test n u = true) (j : Kind) :
    (Wide.eval a n j u).Valid n (fun i => evalregion table j (f i)) := by
  simp only [ContractData.test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨hr,hl⟩,hu'⟩,hg⟩,hp⟩,hs⟩,ht⟩ := ht
  obtain ⟨hv,hF⟩ := h.atR.same hu.r hr
  have hq := hv.mul hv
  have low := h.low.sound (((Interval.constant n (C 1)).sub hu.a).add hq).2 hl
  have high := h.high.sound (hu.a.add hq).2 hu'
  have hm : (a.middle n u).Valid n table f := contract_correct hu hv low high a.inv
  obtain ⟨hz,hFz⟩ := h.atGap.same hm.R hg
  have hf : (fields a n u).Valid n table f := ⟨hv,hF,hz,hFz,Wide.range_correct h.phi hm.h hp,
    (h.sinc.across hm.h hs).2,(h.th.across hm.h ht).2⟩
  exact close_correct hu hm hf a.w j

def empty (a : ContractData) (n : Nat) (j : Kind) (u : Cubes) :=
  a.test n u && (Wide.eval a n j u).empty n

theorem empty_correct (h : a.Valid n) (ht : Wide.empty a n j u = true) :
    Solved p j (depth+1) n u := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
  exact Solved.of_empty (eval_correct h (u.valid n) ha j) hb

def branch (a : ContractData) (n : Nat) (j : Kind) (u : Cubes) (d : Coord) (x y : Number) :=
  a.test n u && branchesOK n (Wide.eval a n j u).box j d x y

def children (a : ContractData) (n : Nat) (j : Kind) (u : Cubes) (d : Coord) :=
  halves n (Wide.eval a n j u).box d

theorem branch_correct {d : Coord} {x y : Number}
    (h : a.Valid n) (ht : Wide.branch a n j u d x y = true)
    (hl : Solved p j depth n (Wide.children a n j u d).1)
    (hr : Solved p j depth n (Wide.children a n j u d).2) :
    Solved p j (depth+1) n u := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
  exact Solved.pair (eval_correct h (u.valid n) ha j).box hb hl hr

def branchTo (a : ContractData) (n : Nat) (j : Kind) (u : Cubes) (d : Coord)
    (x y : Number) (left right : Cubes) :=
  let pair := Wide.children a n j u d
  Wide.branch a n j u d x y && left.equal n pair.1 && right.equal n pair.2

theorem branchTo_correct {d : Coord} {x y : Number} {left right : Cubes}
    (h : a.Valid n) (ht : Wide.branchTo a n j u d x y left right = true)
    (hl : Solved p j depth n left) (hr : Solved p j depth n right) :
    Solved p j (depth+1) n u := by
  simp only [Wide.branchTo,Bool.and_eq_true] at ht
  exact branch_correct h ht.1.1 (hl.replace ht.1.2) (hr.replace ht.2)

def direct (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) :=
  let q := eval a.region n j u
  let v := a.main.state n j q
  let y := a.main.eval n p j q
  a.region.test n u && a.main.test n p j q && firstTest a.delay n j q v y && y.second n

theorem direct_correct {b : LeafData}
    (h : b.Valid n) (ht : direct b n p j u = true) : Solved p j (depth+1) n u := by
  simp only [direct,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hr,hm⟩,hf⟩,hb⟩ := ht
  have hq := eval_correct h.1 (u.valid n) hr j
  obtain ⟨_,hv,hy⟩ := h.2.1.sound hq hm
  exact Solved.of_pass (passed (firstTest_correct h.2.2 hq hv hy hf) (hy.second hb))

def tiny (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) :=
  let q := eval a.region n j u
  let v := a.main.state n j q
  let y := Tiny.mainEval a.main n p j q
  j.pre && a.region.test n u && Tiny.clear n q && a.main.test n p j q &&
    firstTest a.delay n j q v y && y.second n

theorem tiny_correct {b : LeafData}
    (h : b.Valid n) (ht : tiny b n p j u = true) : Solved p j (depth+1) n u := by
  simp only [tiny,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨hj,hr⟩,hc⟩,hm⟩,hf⟩,hb⟩ := ht
  have hq := eval_correct h.1 (u.valid n) hr j
  obtain ⟨_,hv,hy⟩ := Tiny.main_correct h.2.1 hq hj hc hm
  exact Solved.of_pass (passed (firstTest_correct h.2.2 hq hv hy hf) (hy.second hb))

def crossing (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) :=
  let q := eval a.region n j u
  let v := a.main.state n j q
  let y := Crossing.mainEval a.main n p j q
  j.pre && a.region.test n u && Crossing.clear n q && a.main.test n p j q &&
    firstTest a.delay n j q v y && y.second n

theorem crossing_correct {b : LeafData}
    (h : b.Valid n) (ht : crossing b n p j u = true) : Solved p j (depth+1) n u := by
  simp only [crossing,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨hj,hr⟩,hc⟩,hm⟩,hf⟩,hb⟩ := ht
  have hq := eval_correct h.1 (u.valid n) hr j
  obtain ⟨_,hv,hy⟩ := Crossing.main_correct h.2.1 hq hj hc hm
  exact Solved.of_pass (passed (firstTest_correct h.2.2 hq hv hy hf) (hy.second hb))

end Wide
end FreeOrder.FullInfo.Packed
