import FreeOrder.FullInfo.ZeroPostChecks

/-! A basic payment may involve a reciprocal too large for a packed
intermediate value. Calculate the last expression in each lane before
packing its lower endpoint. No prior upper bound on the reciprocal is needed. -/
namespace FreeOrder.FullInfo.Packed.ExactPayment
open Cert Cert.B Cert.Large Oracle
variable {n depth : Nat} {s : Nat → Local} {j : Kind} {d : LocalData} {q : Region}
    {p : Panel} {a : LeafData} {u : Cubes}

def pay (a v h g w : B) :=
  let i := (pt h.hi).flip
  (a*(pt v.hi).flip*w*g.pos*i*i).lo

def charge (n : Nat) (d : LocalData) (w g h : Interval) :=
  let z := Wide.pack (fun i => pay (d.a.get i) (d.sV.get i) (h.get i) (g.get i) (w.get i)) n 0
  Number.mk z.bits (d.a.ok && d.sV.ok && h.ok && g.ok && w.ok && z.ok)

theorem charge_correct {w g h : Interval} (hd : d.Valid n s j)
    (hw : Interval.Represents n w (fun i => evalvRange table (basicArgAt (s i))))
    (hg : Interval.Represents n g (fun i => gapB j (s i)))
    (hh : Interval.Represents n h (fun i => probabilityAt (s i)))
    (ht : Number.test n (Number.lit n 1) (Number.lo n h.u d.sV.u) = true) :
    Number.Models n (charge n d w g h) (fun i => evalbasic table j (s i)) := by
  obtain ⟨_,ha,_,_,_,hv,_⟩ := hd
  have htest := (Number.literal n 1).test (hh.2.lo hv.2) ht
  intro H i hi
  simp only [charge,Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := H
  refine (Wide.pack_correct _ n 0 h6 i hi).trans ?_
  have hpos := htest i hi
  have hp : 0 < (probabilityAt (s i)).hi ∧ 0 < (s i).v.hi := Int.le_min.mp hpos
  unfold probabilityAt at hp
  simp only [Nat.zero_add,ha.models h1 i hi,hv.models h2 i hi,hh.models h3 i hi,
    hg.models h4 i hi,hw.models h5 i hi,evalbasic,probabilityAt,Bool.and_eq_true,
    decide_eq_true_eq,hp.1,hp.2,and_self,ite_true]
  rfl

def evaluate (a : BasicRead) (n : Nat) (j : Kind) (q : Region) (d : LocalData) (m : Interval) :=
  let h := a.probability n q
  let arg := basicArg n d q.more m
  charge n d (a.arg.discount n arg) (a.gap.eval n j d q.more) h

theorem evaluate_correct {b : BasicRead} {m : Interval}
    (h : b.Valid n) (hq : q.Valid n s) (hd : d.Valid n s j)
    (hm : Interval.Represents n m (fun i => MRange (s i).F))
    (ht : b.test n j q d m = true) :
    Number.Models n (evaluate b n j q d m) (fun i => evalbasic table j (s i)) := by
  simp only [BasicRead.test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hp,ha⟩,hg⟩,hv⟩ := ht
  exact charge_correct hd (h.2.same (basicArg_correct hd hq.more hm) ha).1
    (BasicGap.sound hd hq.more hg)
    ((Interval.constant n (C 1)).sub (h.1.same hq.h hp).1) hv

def tiny (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) (b : BasicRead) :=
  let q := a.region.eval n j u
  let d := a.main.input.eval n q
  let m := a.main.survival.weight n q
  let y := Tiny.mainEval a.main n p j q
  Tiny.test a n p j u && b.test n j q d m && y.simple n (evaluate b n j q d m)

theorem tiny_sound {b : BasicRead} (h : a.Valid n) (hb : b.Valid n)
    (ht : tiny a n p j u b = true) : Solved p j (depth+1) n u := by
  simp only [tiny,Bool.and_eq_true] at ht
  obtain ⟨⟨ha,hb'⟩,hc⟩ := ht
  obtain ⟨hq,hd,hy,hf⟩ := Tiny.sound h ha
  have hm := weightRange_correct hq.F a.main.survival.mLow a.main.survival.mHigh
  exact Solved.of_pass (passed hf (hy.simple (evaluate_correct hb hq hd hm hb') hc))

def basic (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) (b : BasicRead) :=
  let q := a.region.eval n j u
  let d := a.main.input.eval n q
  let m := a.main.survival.weight n q
  let y := a.main.safeEval n p j q
  Safe.LeafData.test a n p j u && b.test n j q d m && y.simple n (evaluate b n j q d m)

theorem basic_sound {b : BasicRead} (h : a.Valid n) (hb : b.Valid n)
    (ht : basic a n p j u b = true) : Solved p j (depth+1) n u := by
  simp only [basic,Bool.and_eq_true] at ht
  obtain ⟨⟨ha,hb'⟩,hc⟩ := ht
  obtain ⟨hq,hd,_,hy,hf⟩ := Safe.sound h ha
  have hm := weightRange_correct hq.F a.main.survival.mLow a.main.survival.mHigh
  exact Solved.of_pass (passed hf (hy.simple (evaluate_correct hb hq hd hm hb') hc))

end FreeOrder.FullInfo.Packed.ExactPayment
