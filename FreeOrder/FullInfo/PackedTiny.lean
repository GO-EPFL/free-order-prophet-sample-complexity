import FreeOrder.FullInfo.PackedLeaves

/-! A cheap alternative for rows with a vanishing weight. The first
branch of the extra term and both storage corrections can be tested
without dividing by that weight. All scalar identities below concern
the original integer arithmetic, including its rounding. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

namespace Tiny

theorem zero_times (x : B) : C 0*x = C 0 := by
  change B.mul (C 0) x = _
  simp [B.mul,C,pt]

theorem times_zero (x : B) : x*C 0 = C 0 := by
  change B.mul x (C 0) = _
  simp [B.mul,C,pt]

theorem neutral (x : A) : x-A.ball (C 0) = x := by
  change A.sub x (A.ball (C 0)) = _
  simp [A.sub,A.ball,C,pt,mid,radius]

def clearAt (s : Local) := (s.Y+s.w).hi ≤ unit ∧ (s.Y+s.w).lo ≤ unit

theorem G_zero {s : Local} (h : clearAt s) : Correction.G s = C 0 := by
  unfold clearAt at h
  change (B.mk (max 0 ((s.Y+s.w).lo-unit)) (max 0 ((s.Y+s.w).hi-unit))) = B.mk 0 0
  exact (B.mk.injEq _ _ _ _).mpr ⟨by omega,by omega⟩

theorem residual_eq {j : Kind} {s : Local} (hj : j.pre = true) (h : clearAt s)
    (p : Panel) (x : Vars) (b : A × A) : residualPart p j s x b = b := by
  have hg := G_zero h
  unfold Correction.G at hg
  simp only [residualPart,hj,ite_true,hg,show (C 0).hi ≤ 0 by decide +kernel,
    show ¬ 0 < (C 0).lo by decide +kernel,Bool.and_eq_true,decide_eq_true_eq,and_false,
    ite_false,times_zero,zero_times]
  have hc : (C 1-(C 1-C 0).sec).pct = C 0 := by rfl
  rw [hc,times_zero,neutral,neutral]

theorem storage_eq {j : Kind} {s : Local} (hj : j.pre = true) (h : clearAt s)
    (p : Panel) (x : Vars) : storage p j s x = expandedPoly p j s x :=
  residual_eq hj h p x _

theorem extra_eq {j : Kind} {s : Local} (hj : j.pre = true) (h : clearAt s) (x : Vars) :
    extra j s x = x.Y + A.scale Cert.Large.half.lo x.w := by
  simp only [extra,hj,h.1,ite_true]

def clear (n : Nat) (q : Region) :=
  let a := Interval.add n q.Y q.w
  Number.test n (Number.hi n a.l a.u) (Number.lit n unit)

variable {n : Nat} {s : Nat → Local} {q : Region} {d : LocalData} {j : Kind}
    {v : State} {p : Panel} {w : Hints} {x : Nat → Vars}

theorem clear_sound (hq : q.Valid n s) (h : clear n q = true) :
    ∀ i < n, clearAt (s i) := by
  have ha := hq.Y.add hq.w
  have hh := (ha.1.hi ha.2).test (Number.literal n unit) h
  intro i hi
  exact And.symm (Int.max_le.mp (hh i hi))

def slope (n : Nat) (v : State) (d : LocalData) (m u : Interval) :=
  let mul := Batch.mul n
  let sub := Batch.sub n
  let add := Batch.add n
  let t := Batch.scale n tau.lo
  let dm := mul (mul v.r v.v) (sub (mul v.H v.H) (Batch.literal n tau.lo))
  let f := Interval.mul n d.expMid u
  let t0 := Batch.approximate n v.r f (Interval.neg n (Interval.mul n d.sV m))
  let e := add v.Y (Batch.scale n Cert.Large.half.lo v.w)
  let T := add t0 (t (mul v.v e))
  let Q := Batch.positive n (sub (add dm (t v.w)) (mul (mul (mul v.P v.P) v.v) v.h))
  sub Q (mul v.P T)

theorem slope_correct {m u : Interval} (hj : j.pre = true) (h : ∀ i < n, clearAt (s i))
    (hv : v.Models n (fun i => fixedVars j (s i))) (hd : d.Valid n s j)
    (hm : Interval.Represents n m (fun i => MRange (s i).F))
    (hu : Interval.Represents n u (fun i => evalinc table Sample.U (pt (s i).box.r.mid))) :
    Batch.Models n (slope n v d m u) (fun i => evalZ table j (s i) (fixedVars j (s i))) := by
  obtain ⟨_,_,_,_,_,hs,_,_,_,_,hexp,_⟩ := hd
  have dm := (hv.r.mul hv.v).mul ((hv.H.mul hv.H).sub (Batch.lit n tau.lo))
  have tm := hv.r.approximate (hexp.mul hu) (hs.mul hm).neg
  have he := hv.Y.add (hv.w.scale Cert.Large.half.lo)
  have ht := tm.add ((hv.v.mul he).scale tau.lo)
  have hq := ((hv.P.mul hv.P).mul hv.v).mul hv.h
  refine (((dm.add (hv.w.scale tau.lo)).sub hq).positive.sub (hv.P.mul ht)).change ?_
  intro i hi
  simp only [evalZ,extra_eq hj (h i hi),hj,ite_true]
  rfl

def residual (n : Nat) (v : State) (d : LocalData) (p : Panel) (j : Kind) (w : Hints)
    (z : Batch) (σ : Interval) : Residual :=
  let b := (d.inputs n j w).eval n p j.pre
  let base := Batch.add n b.base (Batch.scale n p.η v.v)
  ⟨base,Batch.add n (Batch.mul n v.h base) b.part,z,v.h,σ⟩

theorem residual_correct {z : Batch} {σ : Interval} (hj : j.pre = true)
    (hc : ∀ i < n, clearAt (s i)) (hd : d.Valid n s j) (hv : v.Models n (fun i => fixedVars j (s i)))
    (h : InputsOK (d.inputs n j w) = true) (hp : ((d.inputs n j w).eval n p j.pre).ok = true)
    (hz : Batch.Models n z (fun i => evalZ table j (s i) (fixedVars j (s i))))
    (hs : Interval.Represents n σ (fun i => evalsurvival table j (s i))) :
    (residual n v d p j w z σ).Models n s p j := by
  obtain ⟨h1,h2⟩ := LocalData.poly_correct hd h hp
  have hb := h1.add (hv.v.scale p.η)
  have hm := (hv.h.mul hb).add h2
  have h0 (a : A) : a-A.C 0 = a := neutral a
  refine ⟨hb.change ?_,hm.change ?_,hz,hv.h,hs⟩
  · intro i hi
    simp only [fixedTest,evalsetup,storage_eq hj (hc i hi),hj,ite_true,h0]
    rfl
  · intro i hi
    simp only [fixedTest,evalsetup,storage_eq hj (hc i hi),hj,ite_true,h0]
    rfl

def mainEval (a : MainRead) (n : Nat) (p : Panel) (j : Kind) (q : Region) :=
  let d := a.input.eval n q
  let v := a.state n j q
  let z := slope n v d (a.survival.weight n q) a.survival.centerPrice.rising
  residual n v d p j a.w z (a.survival.eval n j q)

theorem main_correct {a : MainRead} (h : a.Valid n) (hq : q.Valid n s)
    (hj : j.pre = true) (hc : clear n q = true) (ht : a.test n p j q = true) :
    (a.input.eval n q).Valid n s j ∧
    (a.state n j q).Models n (fun i => fixedVars j (s i)) ∧
    (mainEval a n p j q).Models n s p j := by
  simp only [MainRead.test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hi,hσ⟩,hu⟩,hp⟩ := ht
  have hd := h.1.sound hq hi j
  have hv := LocalData.state_correct hd a.w a.h
  obtain ⟨hs,hc'⟩ := h.2.sound hq hσ
  have hm := weightRange_correct hq.F a.survival.mLow a.survival.mHigh
  have hz := slope_correct hj (clear_sound hq hc) hv hd hm hc'
  exact ⟨hd,hv,residual_correct hj (clear_sound hq hc) hd hv hu hp hz hs⟩

def test (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) :=
  let q := a.region.eval n j u
  let v := a.main.state n j q
  let y := mainEval a.main n p j q
  j.pre && a.region.test n u && clear n q && a.main.test n p j q && firstTest a.delay n j q v y

def direct (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) :=
  test a n p j u && (mainEval a.main n p j (a.region.eval n j u)).second n

def basic (a : LeafData) (n : Nat) (p : Panel) (j : Kind) (u : Cubes) (b : BasicRead) :=
  let q := a.region.eval n j u
  let d := a.main.input.eval n q
  let m := a.main.survival.weight n q
  let y := mainEval a.main n p j q
  test a n p j u && b.test n j q d m && y.simple n (b.eval n j q d m)

variable {a : LeafData} {u : Cubes} {depth : Nat}

theorem sound (h : a.Valid n) (ht : test a n p j u = true) :
    let q := a.region.eval n j u
    q.Valid n (rows u j) ∧ (a.main.input.eval n q).Valid n (rows u j) j ∧
    (mainEval a.main n p j q).Models n (rows u j) p j ∧ First (rows u j) n p j := by
  simp only [test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨hj,hr⟩,hc⟩,hm⟩,hf⟩ := ht
  have hq := h.1.eval (u.valid n) hr j
  obtain ⟨hd,hv,hy⟩ := main_correct h.2.1 hq hj hc hm
  exact ⟨hq,hd,hy,firstTest_correct h.2.2 hq hv hy hf⟩

theorem direct_sound (h : a.Valid n) (ht : direct a n p j u = true) :
    Solved p j (depth+1) n u := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨_,_,hy,hf⟩ := sound h ha
  exact Solved.of_pass (passed hf (hy.second hb))

theorem basic_sound {b : BasicRead} (h : a.Valid n) (hb : b.Valid n)
    (ht : basic a n p j u b = true) : Solved p j (depth+1) n u := by
  simp only [basic,Bool.and_eq_true] at ht
  obtain ⟨⟨ha,hb'⟩,hc⟩ := ht
  obtain ⟨hq,hd,hy,hf⟩ := sound h ha
  have hm := weightRange_correct hq.F a.main.survival.mLow a.main.survival.mHigh
  exact Solved.of_pass (passed hf (hy.simple (hb.sound hq hd hm hb') hc))

end Tiny
end FreeOrder.FullInfo.Packed
