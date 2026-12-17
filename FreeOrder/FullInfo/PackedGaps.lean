import FreeOrder.FullInfo.PackedDirect

/-! Separate the two nonzero gap regimes. Grouping leaves by regime
allows all divisions in a batch to have positive denominators. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle
variable {n : Nat} {j : Kind} {d : LocalData} {b : Extra} {s : Nat → Local}
    {v : State} {x : Nat → Vars}

def strictTest (n : Nat) (x y : Number) :=
  Number.test n (Number.add n x (Number.lit n 1)) y

theorem strictTest_sound {x y : Number} {f g : Nat → Int} (hx : Number.Models n x f)
    (hy : Number.Models n y g) (h : strictTest n x y = true) : ∀ i < n, f i < g i :=
  (hx.add (Number.literal n 1)).test hy h

def goesLeft (n : Nat) (j : Kind) (b : Extra) :=
  j.pre && strictTest n b.d.u b.Fz.l && Number.test n (Number.lit n 1) (leftDen n b).l

def goesRight (n : Nat) (j : Kind) (d : LocalData) (b : Extra) :=
  let test := if j.pre then Number.test n b.Fz.l b.d.u && strictTest n d.sF.u b.d.l
    else strictTest n d.sF.u (Number.sub n (Number.lit n unit) (Interval.mul n d.sW b.L).u)
  test && Number.test n (Number.lit n 1) (rightDen n d).l

def RightSide (j : Kind) (s : Local) :=
  if j.pre then ¬s.d.hi < s.Fz.lo ∧ s.F.hi < s.d.lo
  else s.F.hi < unit-(s.w*s.L).hi

theorem goesRight_sound (hd : d.Valid n s j) (hb : b.Valid n s)
    (h : goesRight n j d b = true) : ∀ i < n, RightSide j (s i) := by
  have hh := (Bool.and_eq_true_iff.mp h).1
  obtain ⟨_,_,_,_,_,_,hw,_,_,hf,_⟩ := hd
  by_cases hj : j.pre = true
  · rw [if_pos hj] at hh
    obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp hh
    intro i hi
    rw [RightSide,if_pos hj]
    exact ⟨Int.not_lt.mpr (hb.Fz.1.test hb.d.2 ha i hi),strictTest_sound hf.2 hb.d.1 hc i hi⟩
  · rw [if_neg hj] at hh
    intro i hi
    rw [RightSide,if_neg hj]
    exact strictTest_sound hf.2 ((Number.literal n unit).sub (hw.mul hb.L).2) hh i hi

def basicRightArg (n : Nat) (j : Kind) (d : LocalData) (b : Extra) :=
  if j.pre then Interval.sub n b.d d.sF
  else Interval.sub n (Interval.sub n (Interval.lit n (C 1)) (Interval.mul n d.sW b.L)) d.sF

def basicRightAt (j : Kind) (s : Local) := if j.pre then s.d-s.F else C 1-s.w*s.L-s.F

theorem basicRightArg_correct (hd : d.Valid n s j) (hb : b.Valid n s) :
    Interval.Represents n (basicRightArg n j d b) (fun i => basicRightAt j (s i)) := by
  obtain ⟨_,_,_,_,_,_,hw,_,_,hf,_⟩ := hd
  exact choosePre j (hb.d.sub hf) (((Interval.constant n (C 1)).sub (hw.mul hb.L)).sub hf)

def refinedRightArg (n : Nat) (j : Kind) (v : State) (b : Extra) :=
  let L := Batch.thin n (Batch.mul n v.h v.ph) b.L
  if j.pre then Batch.sub n (effective n j v b) v.F
  else Batch.sub n (Batch.sub n (Batch.literal n unit) (Batch.mul n v.w L)) v.F

def refinedRightAt (j : Kind) (s : Local) (x : Vars) :=
  if j.pre then effectiveAt j s x-x.F else A.C 1-x.w*((x.h*x.ph).thin s.L)-x.F

theorem refinedRightArg_correct (hv : v.Models n x) (hb : b.Valid n s) (j : Kind) :
    Batch.Models n (refinedRightArg n j v b) (fun i => refinedRightAt j (s i) (x i)) := by
  have hz := ((Batch.lit n unit).sub (hv.w.mul ((hv.h.mul hv.ph).thin hb.L))).sub hv.F
  cases j with
  | small => exact (effective_correct hv hb .small).sub hv.F
  | long => exact (effective_correct hv hb .long).sub hv.F
  | post => exact hz

theorem gapB_right (j : Kind) (s : Local) (h : RightSide j s) :
    rightB s (basicRightAt j s) = gapB j s := by
  unfold RightSide at h
  unfold gapB basicRightAt
  split
  · rename_i hj;rw [if_pos hj] at h;rw [if_neg h.1,if_pos h.2]
  · rename_i hj;rw [if_neg hj] at h;rw [if_pos h]

theorem gap_right (j : Kind) (s : Local) (x : Vars) (h : RightSide j s) :
    right s x (refinedRightAt j s x) = evalgap table j s x (effectiveAt j s x) := by
  unfold RightSide at h
  unfold evalgap refinedRightAt
  split
  · rename_i hj;rw [if_pos hj] at h;rw [if_neg h.1,if_pos h.2]
  · rename_i hj;rw [if_neg hj] at h;rw [if_pos h]

inductive BasicGap where
  | left (r : Recips) (a c e : SwitchHint)
  | right (r : Recips) (a : SwitchHint)

def BasicGap.test (w : BasicGap) (n : Nat) (j : Kind) (d : LocalData) (b : Extra) :=
  match w with
  | .left .. => goesLeft n j b
  | .right .. => goesRight n j d b

def BasicGap.eval (w : BasicGap) (n : Nat) (j : Kind) (d : LocalData) (b : Extra) :=
  match w with
  | .left r a c e => leftBound n b r a c e
  | .right r a => rightBound n d (basicRightArg n j d b) r a

theorem BasicGap.sound {w : BasicGap} (hd : d.Valid n s j) (hb : b.Valid n s)
    (h : w.test n j d b = true) :
    Interval.Represents n (w.eval n j d b) (fun i => gapB j (s i)) := by
  cases w with
  | left r a c e =>
    simp only [test,goesLeft,Bool.and_eq_true] at h
    have hv := strictTest_sound hb.d.2 hb.Fz.1 h.1.2
    refine (hb.leftBound h.2 r a c e).change ?_
    intro i hi
    rw [gapB,if_pos h.1.1,if_pos (hv i hi)]
  | right r a =>
    have hv := goesRight_sound hd hb h
    have he := (Bool.and_eq_true_iff.mp (show goesRight n j d b = true from h)).2
    exact (hd.rightBound (basicRightArg_correct hd hb) he r a).change (fun i hi => gapB_right j _ (hv i hi))

inductive RefinedGap where
  | left (read : AffineRead) (r : Batch.InverseHint) (a c e : AffineHint)
  | right (r : AffineHint)

def RefinedGap.Valid (w : RefinedGap) (n : Nat) :=
  match w with
  | .left read .. => read.Valid n
  | .right .. => True

def RefinedGap.test (w : RefinedGap) (n : Nat) (j : Kind) (v : State) (d : LocalData) (b : Extra) :=
  match w with
  | .left read .. => goesLeft n j b && read.test n (Batch.sub n v.r v.h) b.R
  | .right .. => goesRight n j d b

def RefinedGap.eval (w : RefinedGap) (n : Nat) (j : Kind) (v : State) (d : LocalData) (b : Extra) :=
  match w with
  | .left read r a c e =>
    let y := Batch.sub n v.r v.h
    affineLeft n v b (effective n j v b) (read.coord n y b.R) (read.disc n y b.R) r a c e
  | .right r => affineRight n v d (refinedRightArg n j v b) r

theorem RefinedGap.Valid.sound {w : RefinedGap} (hw : w.Valid n) (hv : v.Models n x)
    (hd : d.Valid n s j) (hb : b.Valid n s) (h : w.test n j v d b = true) :
    Batch.Models n (w.eval n j v d b)
      (fun i => evalgap table j (s i) (x i) (effectiveAt j (s i) (x i))) := by
  cases w with
  | left read r a c e =>
    simp only [test,goesLeft,Bool.and_eq_true] at h
    have readValid : read.Valid n := hw
    have hg := strictTest_sound hb.d.2 hb.Fz.1 h.1.1.2
    obtain ⟨hz,hF⟩ := readValid.sound (hv.r.sub hv.h) hb.R h.2
    refine (affineLeft_correct hv hb (effective_correct hv hb j) hF hz h.1.2 r a c e).change ?_
    intro i hi
    rw [evalgap,if_pos h.1.1.1,if_pos (hg i hi)]
  | right r =>
    have hg := goesRight_sound hd hb h
    have he := (Bool.and_eq_true_iff.mp (show goesRight n j d b = true from h)).2
    exact (affineRight_correct hv hd (refinedRightArg_correct hv hb j) he r).change
      (fun i hi => gap_right j _ _ (hg i hi))

end FreeOrder.FullInfo.Packed
