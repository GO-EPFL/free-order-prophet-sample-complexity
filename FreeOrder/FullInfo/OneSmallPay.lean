import FreeOrder.FullInfo.WideContract

/-! Only the lower endpoint of the payment is needed. Its last
multiplication may produce values above the signed arithmetic range.
Use the unbounded product here and check the final comparison directly. -/
namespace FreeOrder.FullInfo.Packed.OneSmall
open Cert Cert.B Cert.Large Oracle
variable {n depth : Nat} {s : Nat → Local} {j : Kind} {d : LocalData} {q : Region}
    {p : Panel} {a : LeafData} {u : Cubes}

def basicBound (n : Nat) (d : LocalData) (u g h : Interval) (r t : Recips) :=
  let i := Interval.flip n h.u.point r.l r.u
  let v := Interval.flip n d.sV.u.point t.l t.u
  let m := Interval.mul n
  (Wide.mul n (m (m (m (m d.a v) u) (Interval.positive n g)) i) i).l



theorem basicBound_correct {u g h : Interval} (hd : d.Valid n s j)
    (hu : Interval.Represents n u (fun i => evalvRange table (basicArgAt (s i))))
    (hg : Interval.Represents n g (fun i => gapB j (s i)))
    (hh : Interval.Represents n h (fun i => probabilityAt (s i)))
    (ht : Number.test n (Number.lit n 1) (Number.lo n h.u d.sV.u) = true)
    (r t : Recips) : Number.Models n (basicBound n d u g h r t) (fun i => evalbasic table j (s i)) := by
  obtain ⟨_,ha,_,_,_,hv,_⟩ := hd
  have htest := (Number.literal n 1).test (hh.2.lo hv.2) ht
  have inv := hh.2.point.flip r.l r.u
  have z := Wide.mul_correct ((((ha.mul (hv.2.point.flip t.l t.u)).mul hu).mul hg.positive).mul inv) inv
  intro H i hi
  refine (z.1 H i hi).trans ?_
  have hpos := htest i hi
  have hw : 0 < (probabilityAt (s i)).hi ∧ 0 < (s i).v.hi := Int.le_min.mp hpos
  unfold probabilityAt at hw
  simp only [evalbasic,probabilityAt,Bool.and_eq_true,decide_eq_true_eq,hw.1,hw.2,and_self,ite_true]
  rfl

def evaluate (a : BasicRead) (n : Nat) (j : Kind) (q : Region) (d : LocalData) (m : Interval) :=
  let h := a.probability n q
  let arg := basicArg n d q.more m
  basicBound n d (a.arg.discount n arg) (a.gap.eval n j d q.more) h a.invH a.invV

theorem evaluate_correct {b : BasicRead} {m : Interval}
    (h : b.Valid n) (hq : q.Valid n s) (hd : d.Valid n s j)
    (hm : Interval.Represents n m (fun i => MRange (s i).F))
    (ht : b.test n j q d m = true) :
    Number.Models n (evaluate b n j q d m) (fun i => evalbasic table j (s i)) := by
  simp only [BasicRead.test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hp,ha⟩,hg⟩,hv⟩ := ht
  have hprop := (Interval.constant n (C 1)).sub (h.1.same hq.h hp).1
  have hu := (h.2.same (basicArg_correct hd hq.more hm) ha).1
  exact basicBound_correct hd hu (BasicGap.sound hd hq.more hg) hprop hv b.invH b.invV

def basic (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) (b : BasicRead) :=
  let q := a.region.eval n j u
  let d := a.main.input.eval n q
  let m := a.main.survival.weight n q
  let y := Tiny.mainEval a.main n p j q
  Tiny.test a n p j u && b.test n j q d m && y.simple n (evaluate b n j q d m)

theorem basic_sound {b : BasicRead} (h : a.Valid n) (hb : b.Valid n)
    (ht : basic a n p j u b = true) : Solved p j (depth+1) n u := by
  simp only [basic,Bool.and_eq_true] at ht
  obtain ⟨⟨ha,hb'⟩,hc⟩ := ht
  obtain ⟨hq,hd,hy,hf⟩ := Tiny.sound h ha
  have hm := weightRange_correct hq.F a.main.survival.mLow a.main.survival.mHigh
  exact Solved.of_pass (passed hf (hy.simple (evaluate_correct hb hq hd hm hb') hc))

end FreeOrder.FullInfo.Packed.OneSmall
