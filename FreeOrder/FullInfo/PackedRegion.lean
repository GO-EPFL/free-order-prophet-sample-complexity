import FreeOrder.FullInfo.PackedDomain

/-! Complete the domain contractions for the three kinds of subtrees.
The resulting boxes may be used either for subdivision or for terminal
residual checks. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

structure Fields where
  v : Interval
  F : Interval
  z : Interval
  Fz : Interval
  f : Interval
  sinc : Interval
  th : Interval

structure Fields.Valid (a : Fields) (n : Nat) (c : Nat → Sample) (f : Nat → Cube) : Prop where
  v : Interval.Represents n a.v (fun i => RegionV c (f i))
  F : Interval.Represents n a.F (fun i => Oracle.FRange c (f i).r)
  z : Interval.Represents n a.z (fun i => evalvRange c (RegionR c (f i)))
  Fz : Interval.Represents n a.Fz (fun i => Oracle.FRange c (RegionR c (f i)))
  phiBounds : Interval.Represents n a.f (fun i => Oracle.fRange c (RegionH c (f i)))
  sinc : Interval.Represents n a.sinc (fun i => Oracle.dec c Sample.sinc (RegionH c (f i)))
  th : Interval.Represents n a.th (fun i => Oracle.dec c Sample.th (RegionH c (f i)))

structure Region where
  box : Cubes
  v : Interval
  F : Interval
  h : Interval
  w : Interval
  Y : Interval
  e : Interval
  more : Extra

structure Region.Valid (d : Region) (n : Nat) (s : Nat → Local) : Prop where
  box : d.box.Valid n (fun i => (s i).box)
  v : Interval.Represents n d.v (fun i => (s i).v)
  F : Interval.Represents n d.F (fun i => (s i).F)
  h : Interval.Represents n d.h (fun i => (s i).h)
  w : Interval.Represents n d.w (fun i => (s i).w)
  Y : Interval.Represents n d.Y (fun i => (s i).Y)
  e : Interval.Represents n d.e (fun i => (s i).e)
  more : d.more.Valid n s

structure ClosureHints where
  r : Recips
  t : Recips
  k : Recips
  first : Number
  second : Number

def close (n : Nat) (j : Kind) (u : Cubes) (z : Contracted) (b : Fields)
    (r : ClosureHints) : Region :=
  let k := z.k
  let m := Interval.mul n
  let L := m z.h b.f
  let D := floorD n u.a b.z r.r r.t r.first
  let s := Interval.sub n b.sinc b.v
  let rootB := Newton.value n (m k b.th).u r.second
  let zero := Number.lit n 0
  let upper := Number.lo n (Number.lit n unit) s.u
  let q := m z.w L
  let range := Interval.mk (Number.hi n zero (Number.add n D q.l))
    (Number.lo n (m k s).u (Number.sub n rootB z.w.l))
  let foot := Interval.mk (Number.hi n zero (m b.v L).l) upper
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

theorem close_small {k i v : Interval} {x y g : Nat → B}
    (hk : Interval.Represents n k x) (hi : Interval.Represents n i y)
    (hv : Interval.Represents n v g) (r : Recips) :
    Interval.Represents n (Interval.choose n (Number.lit n 1) k.l
      (Interval.meet n i (Interval.mul n v (Interval.recip n k r.l r.u))) i)
      (fun m => if 0 < (x m).lo then (y m).meet (g m*(x m).flip) else y m) := by
  refine ((hi.meet (hv.mul (hk.recip r.l r.u))).choose hi (Number.literal n 1) hk.1).change ?_
  intro m _
  simp only [B.recip]
  by_cases h : 0 < (x m).lo
  · rw [if_pos (show 1 ≤ (x m).lo from h),if_pos h,if_pos h]
  · rw [if_neg (show ¬1 ≤ (x m).lo from h),if_neg h]

theorem chooseSmall {x y : Interval} {f g : Nat → B}
    (j : Kind) (hx : Interval.Represents n x f) (hy : Interval.Represents n y g) :
    Interval.Represents n (if j = .small then x else y)
      (fun i => if j = .small then f i else g i) := by
  cases j with
  | small => exact hx
  | long | post => exact hy

theorem choosePre {x y : Interval} {f g : Nat → B}
    (j : Kind) (hx : Interval.Represents n x f) (hy : Interval.Represents n y g) :
    Interval.Represents n (if j.pre then x else y)
      (fun i => if j.pre then f i else g i) := by
  cases j with
  | small | long => exact hx
  | post => exact hy

theorem close_correct (hu : u.Valid n f) (hz : z.Valid n c f) (hb : b.Valid n c f)
    (r : ClosureHints) (j : Kind) :
    (close n j u z b r).Valid n (fun i => evalregion c j (f i)) := by
  have hL := hz.h.mul hb.phiBounds
  have hD := floorD_correct hu.a hb.z r.r r.t r.first
  have hs := hb.sinc.sub hb.v
  have hm := Newton.value_correct (hz.k.mul hb.th).2 r.second
  have h0 := Number.literal n 0
  have upper := (Number.literal n unit).lo hs.2
  have hq := hz.w.mul hL
  have hrange := pairEnds (h0.hi (hD.add hq.1)) ((hz.k.mul hs).2.lo (hm.sub hz.w.1))
  have hfoot := pairEnds (h0.hi (hb.v.mul hL).1) upper
  have ha := chooseSmall j (close_small hz.k (hu.b.meet hfoot) hrange r.k) (hu.b.meet hrange)
  have hW := chooseSmall j ((hz.k.mul ha).enclosure.meet hrange) ha
  have hY := choosePre j hW (Interval.constant n (C 1))
  have he := chooseSmall j ha ((hY.mul (hz.k.flip r.k.l r.k.u)).meet (pairEnds h0 upper))
  have hd := (hW.sub hq).meet (pairEnds hD hW.2)
  exact ⟨⟨hu.r,hu.a,hz.k,ha⟩,hb.v,hb.F,hz.h,hz.w,hY,he,⟨hz.R,hb.z,hb.Fz,hL,hd,hW⟩⟩

def Region.data (q : Region) (exp cdf : Interval) (phi : Batch) : LocalData :=
  ⟨q.box.r,q.box.a,q.box.k,q.box.b,q.h,q.v,q.w,q.Y,q.e,q.F,exp,cdf,phi⟩

theorem Region.Valid.data {q : Region} {s : Nat → Local} {exp cdf : Interval} {phi : Batch}
    (hq : q.Valid n s)
    (he : Interval.Represents n exp (fun i => evalvPoint table (s i).box.r.mid))
    (hf : Interval.Represents n cdf (fun i => evalFPoint table (s i).box.r.mid))
    (hp : Batch.Models n phi (fun i => (evalvars table j (s i)).ph)) :
    (q.data exp cdf phi).Valid n s j :=
  ⟨hq.box.r,hq.box.a,hq.box.k,hq.box.b,hq.h,hq.v,hq.w,hq.Y,hq.e,hq.F,he,hf,hp⟩

end FreeOrder.FullInfo.Packed
