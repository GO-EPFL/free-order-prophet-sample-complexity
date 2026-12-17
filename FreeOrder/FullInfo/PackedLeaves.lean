import FreeOrder.FullInfo.PackedGaps

/-! Terminal batches with a nonzero payment. The enclosing Boolean test
also checks both survival exponents, the polynomial evaluation, and the
selected alternative for the first sign inequality. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle
variable {n depth : Nat} {q : Region} {s : Nat → Local} {d : LocalData} {j : Kind}
    {p : Panel} {v : State} {x : Nat → Vars} {a : LeafData} {u : Cubes}

structure BasicRead where
  prob : Endpoints
  arg : Endpoints
  gap : BasicGap
  invH : Recips
  invV : Recips

def BasicRead.Valid (a : BasicRead) (n : Nat) :=
  a.prob.Valid n Sample.v ∧ a.arg.Valid n Sample.v

def BasicRead.probability (a : BasicRead) (n : Nat) (q : Region) :=
  Interval.sub n (Interval.lit n (C 1)) (a.prob.discount n q.h)

def BasicRead.test (a : BasicRead) (n : Nat) (j : Kind) (q : Region) (d : LocalData) (m : Interval) :=
  let h := a.probability n q
  a.prob.same n q.h && a.arg.same n (basicArg n d q.more m) &&
    a.gap.test n j d q.more && Number.test n (Number.lit n 1) (Number.lo n h.u d.sV.u)

def BasicRead.eval (a : BasicRead) (n : Nat) (j : Kind) (q : Region) (d : LocalData) (m : Interval) :=
  let h := a.probability n q
  let arg := basicArg n d q.more m
  basicBound n d (a.arg.discount n arg) (a.gap.eval n j d q.more) h a.invH a.invV

theorem BasicRead.Valid.sound {b : BasicRead} {m : Interval}
    (h : b.Valid n) (hq : q.Valid n s) (hd : d.Valid n s j)
    (hm : Interval.Represents n m (fun i => MRange (s i).F))
    (ht : b.test n j q d m = true) :
    Number.Models n (b.eval n j q d m) (fun i => evalbasic table j (s i)) := by
  simp only [test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hp,ha⟩,hg⟩,hv⟩ := ht
  have hprop := (Interval.constant n (C 1)).sub (h.1.same hq.h hp).1
  have hu := (h.2.same (basicArg_correct hd hq.more hm) ha).1
  exact basicBound_correct hd hu (BasicGap.sound hd hq.more hg) hprop hv b.invH b.invV

structure RefinedRead where
  prob : Endpoints
  arg : AffineRead
  atH : AffineRead
  gap : RefinedGap
  inv : AffineHint

def RefinedRead.Valid (a : RefinedRead) (n : Nat) :=
  a.prob.Valid n Sample.v ∧ a.arg.Valid n ∧ a.atH.Valid n ∧ a.gap.Valid n

def RefinedRead.probability (a : RefinedRead) (n : Nat) (q : Region) :=
  Interval.sub n (Interval.lit n (C 1)) (a.prob.discount n q.h)

def RefinedRead.test (a : RefinedRead) (n : Nat) (j : Kind) (q : Region) (v : State) (d : LocalData) :=
  let h := a.probability n q
  let z := payArg n j v q.more
  a.prob.same n q.h && a.arg.test n z (Interval.positive n (Batch.box n z)) &&
    a.atH.test n v.h q.h && a.gap.test n j v d q.more &&
    Number.test n (Number.lit n 1) (Number.lo n h.l d.sV.l)

def RefinedRead.eval (a : RefinedRead) (n : Nat) (j : Kind) (q : Region) (v : State) (d : LocalData) :=
  let h := a.probability n q
  let z := payArg n j v q.more
  let u := a.arg.disc n z (Interval.positive n (Batch.box n z))
  let t := a.atH.disc n v.h q.h
  payment n v d u t (a.gap.eval n j v d q.more) h a.inv

theorem RefinedRead.Valid.sound {b : RefinedRead}
    (h : b.Valid n) (hq : q.Valid n s) (hd : d.Valid n s j) (hv : v.Models n x)
    (ht : b.test n j q v d = true) :
    Batch.Models n (b.eval n j q v d) (fun i => evalpay table j (s i) (x i)) := by
  simp only [test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨hp,ha⟩,hh⟩,hg⟩,hw⟩ := ht
  have hprop := (Interval.constant n (C 1)).sub (h.1.same hq.h hp).1
  have hz := payArg_correct hv hq.more j
  have hu := (h.2.1.sound hz hz.box.positive ha).1
  have ht' := (h.2.2.1.sound hv.h hq.h hh).1
  have hg' := h.2.2.2.sound hv hd hq.more hg
  exact payment_correct hv hd hu ht' hg' hprop hw b.inv

def LeafData.basic (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) (b : BasicRead) :=
  let q := a.region.eval n j u
  let d := a.main.input.eval n q
  let m := a.main.survival.weight n q
  let y := a.main.eval n p j q
  a.test n p j u && b.test n j q d m && y.simple n (b.eval n j q d m)

def LeafData.refined (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) (b : RefinedRead) :=
  let q := a.region.eval n j u
  let d := a.main.input.eval n q
  let v := a.main.state n j q
  let y := a.main.eval n p j q
  a.test n p j u && b.test n j q v d && y.refined n (b.eval n j q v d)

theorem LeafData.Valid.basic {b : BasicRead} (h : a.Valid n) (hb : b.Valid n)
    (ht : a.basic n p j u b = true) : Solved p j (depth+1) n u := by
  simp only [LeafData.basic,Bool.and_eq_true] at ht
  obtain ⟨⟨ha,hb'⟩,hc⟩ := ht
  obtain ⟨hq,hd,_,hy,hf⟩ := h.sound ha
  have hm := weightRange_correct hq.F a.main.survival.mLow a.main.survival.mHigh
  exact Solved.of_pass (passed hf (hy.simple (hb.sound hq hd hm hb') hc))

theorem LeafData.Valid.refined {b : RefinedRead} (h : a.Valid n) (hb : b.Valid n)
    (ht : a.refined n p j u b = true) : Solved p j (depth+1) n u := by
  simp only [LeafData.refined,Bool.and_eq_true] at ht
  obtain ⟨⟨ha,hb'⟩,hc⟩ := ht
  obtain ⟨hq,hd,hv,hy,hf⟩ := h.sound ha
  exact Solved.of_pass (passed hf (hy.refined (hb.sound hq hd hv hb') hc))

end FreeOrder.FullInfo.Packed
