import FreeOrder.FullInfo.PackedTiny

/-! When a row crosses the cap and its crossing amount contains the
entire lower weight, the clipped ratio is exactly the full unit interval.
The two affine corrections therefore need no inverse of a small weight. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle
namespace Crossing

def full : B := ⟨0,unit⟩
def crosses (s : Local) :=
  (s.Y+s.w).lo < unit ∧ unit < (s.Y+s.w).hi ∧
  s.w.lo ≤ (Correction.G s).hi

theorem share_full {g w : B} (hg : g.lo = 0) (h : w.lo ≤ g.hi) :
    g.share w = full := by
  rw [B.share]
  split
  · rename_i hw
    have hq : 0 ≤ w.flip.hi := by
      have hh := (Int.ediv_lt_iff_lt_mul hw).mpr (by rw [Int.one_mul]; exact Int.lt_of_le_of_lt (by decide +kernel : -(unit*unit) ≤ 0) hw : -(unit*unit) < 1*w.lo)
      change 0 ≤ -(-(unit*unit)/w.lo)
      omega
    have hp : unit*unit ≤ w.lo*w.flip.hi := by
      have hh := Int.ediv_mul_le (-(unit*unit)) (by omega : w.lo ≠ 0)
      change unit*unit ≤ w.lo * -(-(unit*unit)/w.lo)
      rw [Int.mul_neg,Int.mul_comm w.lo];omega
    have hs := Int.le_trans hp (Int.mul_le_mul_of_nonneg_right h hq)
    have hlo : (g*w.flip).lo ≤ 0 := by
      change min (min (g.lo*w.flip.lo) (g.lo*w.flip.hi)) (min _ _)/unit ≤ 0
      have he := Int.min_le_left (min (g.lo*w.flip.lo) (g.lo*w.flip.hi))
        (min (g.hi*w.flip.lo) (g.hi*w.flip.hi))
      rw [hg,Int.zero_mul,Int.zero_mul] at he ⊢
      unfold unit at *
      omega
    have hhi : unit ≤ (g*w.flip).hi := by
      let m := max (max (g.lo*w.flip.lo) (g.lo*w.flip.hi)) (max (g.hi*w.flip.lo) (g.hi*w.flip.hi))
      have hm : unit*unit ≤ m := Int.le_trans hs (Int.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _))
      change unit ≤ -(-m/unit)
      unfold unit at *
      omega
    rw [B.pct,B.meet,Int.max_eq_left hlo,Int.min_eq_left hhi]
    rfl
  · rfl

theorem cross_eq {s : Local} (h : crosses s) :
    (Correction.G s).lo = 0 ∧ Correction.R s = full := by
  obtain ⟨h1,h2,h3⟩ := h
  have hlo : (Correction.G s).lo = 0 := by
    change max 0 ((s.Y+s.w).lo-unit) = 0
    omega
  have hhi : 0 < (Correction.G s).hi := by
    change 0 < max 0 ((s.Y+s.w).hi-unit)
    omega
  rw [Correction.R,if_neg (by omega)]
  exact ⟨hlo,share_full hlo h3⟩

def correction0 (p : Panel) (s : Local) :=
  A.ball (p.qD s.Y*Correction.G s*full*(s.v*s.box.a.flip))
def correction1 (p : Panel) (s : Local) :=
  A.ball (p.qB s.Y*(s.v*s.box.a.flip)*full)

theorem residual_eq {j : Kind} {s : Local} (hj : j.pre = true) (h : crosses s)
    (p : Panel) (x : Vars) (b : A × A) :
    residualPart p j s x b = (b.1-correction0 p s,b.2-correction1 p s) := by
  obtain ⟨hg,hr⟩ := cross_eq h
  unfold Correction.R Correction.G at hr
  unfold Correction.G at hg
  simp only [residualPart,hj,ite_true,hr,hg,Bool.and_eq_true,decide_eq_true_eq,
    show ¬ (0:Int) < 0 by decide,and_false,ite_false]
  rfl

theorem storage_eq {j : Kind} {s : Local} (hj : j.pre = true) (h : crosses s)
    (p : Panel) (x : Vars) :
    storage p j s x = ((expandedPoly p j s x).1-correction0 p s,
      (expandedPoly p j s x).2-correction1 p s) := residual_eq hj h p x _

def extraAt (s : Local) :=
  A.ball ⟨(s.Y+Cert.Large.half*infB s.w (C 1-s.Y)).lo,
    min unit (s.Y+Cert.Large.half*s.w).hi⟩

theorem extra_eq {j : Kind} {s : Local} (hj : j.pre = true) (h : crosses s) (x : Vars) :
    extra j s x = extraAt s := by
  simp only [extra,hj,ite_true,Bool.and_eq_true,decide_eq_true_eq,Int.not_le.mpr h.2.1,
    Int.not_le.mpr h.1,false_and,ite_false]
  rfl

variable {n : Nat} {s : Nat → Local} {q : Region} {d : LocalData} {j : Kind}
    {v : State} {p : Panel} {w : Hints} {x : Nat → Vars}

def clear (n : Nat) (q : Region) :=
  let a := Interval.add n q.Y q.w
  let hi := Number.hi n (Number.lit n 0) (Number.sub n a.u (Number.lit n unit))
  strictTest n a.l (Number.lit n unit) && strictTest n (Number.lit n unit) a.u &&
    Number.test n q.w.l hi

theorem clear_sound (hq : q.Valid n s) (h : clear n q = true) :
    ∀ i < n, crosses (s i) := by
  have ha := hq.Y.add hq.w
  have u := Number.literal n unit
  simp only [clear,Bool.and_eq_true] at h
  have hi := (Number.literal n 0).hi (ha.2.sub u)
  exact fun i hI => ⟨strictTest_sound ha.1 u h.1.1 i hI,
    strictTest_sound u ha.2 h.1.2 i hI,hq.w.1.test hi h.2 i hI⟩

def extraBatch (n : Nat) (d : LocalData) :=
  let half := Interval.lit n Cert.Large.half
  let z := Interval.minimum n d.sW (Interval.sub n (Interval.lit n (C 1)) d.sY)
  let a := Interval.add n d.sY (Interval.mul n half z)
  let b := Interval.add n d.sY (Interval.mul n half d.sW)
  Interval.ball n ⟨a.l,Number.lo n (Number.lit n unit) b.u⟩

theorem extraBatch_correct (hd : d.Valid n s j) :
    Batch.Models n (extraBatch n d) (fun i => extraAt (s i)) := by
  obtain ⟨_,_,_,_,_,_,hw,hy,_⟩ := hd
  have hm := Interval.constant n Cert.Large.half
  have z := hw.minimum ((Interval.constant n (C 1)).sub hy)
  have a := hy.add (hm.mul z)
  have b := hy.add (hm.mul hw)
  exact (pairEnds a.1 ((Number.literal n unit).lo b.2)).ball

def corrections (n : Nat) (p : Panel) (d : LocalData) (r : Recips) :=
  let m := Interval.mul n
  let fullI := Interval.lit n full
  let ratio := m d.sV (Interval.flip n d.a r.l r.u)
  let g := Interval.positive n (Interval.sub n (Interval.add n d.sY d.sW) (Interval.lit n (C 1)))
  let x := m (m (m (Interval.derivQ n p d.sY) g) fullI) ratio
  let y := m (m (Interval.polyQ n p d.sY) ratio) fullI
  (Interval.ball n x,Interval.ball n y)

theorem corrections_correct (hd : d.Valid n s j) (p : Panel) (r : Recips) :
    Batch.Models n (corrections n p d r).1 (fun i => correction0 p (s i)) ∧
    Batch.Models n (corrections n p d r).2 (fun i => correction1 p (s i)) := by
  obtain ⟨_,ha,_,_,_,hv,hw,hy,_⟩ := hd
  have f := Interval.constant n full
  have ratio := hv.mul (ha.flip r.l r.u)
  have g := ((hy.add hw).sub (Interval.constant n (C 1))).positive
  exact ⟨((((hy.derivQ p).mul g).mul f).mul ratio).ball,(((hy.polyQ p).mul ratio).mul f).ball⟩

def slope (n : Nat) (v : State) (d : LocalData) (m u : Interval) :=
  let mul := Batch.mul n
  let sub := Batch.sub n
  let add := Batch.add n
  let t := Batch.scale n tau.lo
  let dm := mul (mul v.r v.v) (sub (mul v.H v.H) (Batch.literal n tau.lo))
  let f := Interval.mul n d.expMid u
  let t0 := Batch.approximate n v.r f (Interval.neg n (Interval.mul n d.sV m))
  let e := extraBatch n d
  let T := add t0 (t (mul v.v e))
  let Q := Batch.positive n (sub (add dm (t v.w)) (mul (mul (mul v.P v.P) v.v) v.h))
  sub Q (mul v.P T)

theorem slope_correct {m u : Interval} (hj : j.pre = true) (h : ∀ i < n, crosses (s i))
    (hv : v.Models n (fun i => fixedVars j (s i))) (hd : d.Valid n s j)
    (hm : Interval.Represents n m (fun i => MRange (s i).F))
    (hu : Interval.Represents n u (fun i => evalinc table Sample.U (pt (s i).box.r.mid))) :
    Batch.Models n (slope n v d m u) (fun i => evalZ table j (s i) (fixedVars j (s i))) := by
  have he := extraBatch_correct hd
  obtain ⟨_,_,_,_,_,hs,_,_,_,_,hexp,_⟩ := hd
  have dm := (hv.r.mul hv.v).mul ((hv.H.mul hv.H).sub (Batch.lit n tau.lo))
  have tm := hv.r.approximate (hexp.mul hu) (hs.mul hm).neg
  have ht := tm.add ((hv.v.mul he).scale tau.lo)
  have hq := ((hv.P.mul hv.P).mul hv.v).mul hv.h
  refine (((dm.add (hv.w.scale tau.lo)).sub hq).positive.sub (hv.P.mul ht)).change ?_
  intro i hi
  simp only [evalZ,extra_eq hj (h i hi),hj,ite_true]
  rfl

def residual (n : Nat) (v : State) (d : LocalData) (p : Panel) (j : Kind) (w : Hints)
    (z : Batch) (σ : Interval) (r : Recips) : Residual :=
  let b := (d.inputs n j w).eval n p j.pre
  let c := corrections n p d r
  let base := Batch.add n (Batch.sub n b.base c.1) (Batch.scale n p.η v.v)
  ⟨base,Batch.add n (Batch.mul n v.h base) (Batch.sub n b.part c.2),z,v.h,σ⟩

theorem residual_correct {z : Batch} {σ : Interval} (hj : j.pre = true)
    (hc : ∀ i < n, crosses (s i)) (hd : d.Valid n s j) (hv : v.Models n (fun i => fixedVars j (s i)))
    (h : InputsOK (d.inputs n j w) = true) (hp : ((d.inputs n j w).eval n p j.pre).ok = true)
    (hz : Batch.Models n z (fun i => evalZ table j (s i) (fixedVars j (s i))))
    (hs : Interval.Represents n σ (fun i => evalsurvival table j (s i))) :
    ∀ r, (residual n v d p j w z σ r).Models n s p j := by
  intro r
  obtain ⟨c1,c2⟩ := corrections_correct hd p r
  obtain ⟨h1,h2⟩ := LocalData.poly_correct hd h hp
  have hb := (h1.sub c1).add (hv.v.scale p.η)
  have hm := (hv.h.mul hb).add (h2.sub c2)
  have h0 (a : A) : a-A.C 0 = a := Tiny.neutral a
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
  residual n v d p j a.w z (a.survival.eval n j q) ⟨a.correction.a.lower,a.correction.a.upper⟩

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
  exact ⟨hd,hv,residual_correct hj (clear_sound hq hc) hd hv hu hp hz hs _⟩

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

end Crossing
end FreeOrder.FullInfo.Packed
