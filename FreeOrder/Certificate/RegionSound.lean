import FreeOrder.Certificate.Roots

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {s : State K}
variable {b : Cube} {j : Kind} {l : Local}

structure Tracks (p : Clock K) (j : Kind) (l : Local) (s : State K) : Prop where
  box : Within j l.box s
  v : l.v.Holds (p.v s.r)
  F : l.F.Holds (F p s.r)
  unitF : 0 ≤ l.F.lo ∧ l.F.hi ≤ unit
  R : l.R.Holds s.R
  z : l.z.Holds (s.z p)
  Fz : l.Fz.Holds (Cert.Large.F p s.R)
  h : l.h.Holds s.h
  w : l.w.Holds (s.w p)
  W : l.W.Holds s.W
  Y : l.Y.Holds (s.Y j)
  e : l.e.Holds (s.e j)
  L : l.L.Holds (ell p s.h)
  d : l.d.Holds (s.d p)
  rankH : Interior l.h
  rankR : Interior l.R

theorem Tracks.retain (hl : Tracks p j l s) : rejected l = false := by
  simp only [rejected,hl.box.k.notEmpty,hl.h.notEmpty,hl.box.u.notEmpty,
    hl.W.notEmpty,hl.e.notEmpty,hl.d.notEmpty]
  rfl

theorem wRange (hp : Smooth p log) (hc : Reliable c p log)
    (hs : Admissible p s) {k v h z w L a : B}
    (hk : k.Holds s.k) (hv : v.Holds (p.v s.r)) (hh : h.Holds s.h)
    (hz : z.Holds (s.z p)) (hw : w.Holds (s.w p))
    (hL : L.Holds (ell p s.h)) (ha : a.Holds s.a) (hi : Interior h) :
    let rng := (⟨max 0 (minD a z+(w*L).lo),
      min (k*(dec c Sample.sinc h-v)).hi (root (k*dec c Sample.th h).hi-w.lo)⟩:B)
    rng.Holds s.W := by
  have hs₀ := decSound (c:=c) (q:=Sample.sinc) hh hi.lo hi.hi hp.sincDown
    (fun i hi => (hc i hi).sinc)
  have hs₁ := decSound (c:=c) (q:=Sample.th) hh hi.lo hi.hi hp.thDown
    (fun i hi => (hc i hi).th)
  have hl := minDSound hp hs ha hz
  have h₁ := (hw.mul hL).1
  have hu := hs.first.trans (hk.mul (hs₀.sub hv)).2
  have hb := hs.second.trans (hk.mul hs₁).2
  obtain ⟨ht,ht'⟩ := rootSound _ (sq_nonneg (s.W+s.w p)) hb
  have hge : s.W+s.w p ≤ val (root (k*dec c Sample.th h).hi) := by
    by_contra! h
    have h' := mul_lt_mul_of_pos_right h (ht.trans_lt h)
    have h'' := mul_le_mul_of_nonneg_left h.le ht
    linarith only [ht',h',h'']
  dsimp only
  constructor
  · simp only
    rw [max_def]
    split
    · rw [val_add]
      unfold State.d at hl
      linarith only [hl,h₁]
    · rw [val_zero];exact hs.wNonneg
  · simp only
    rw [min_def]
    split
    · exact hu
    · rw [val_sub]
      linarith only [hge,hw.1]

theorem clipSound (hs : Admissible p s) (hp : Smooth p log) (hm : Mode j s)
    {b k s₀ L v rng : B} (hb : b.Holds (s.b j))
    (hk : k.Holds s.k) (hkp : j ≠ .small → 0 < k.lo)
    (hu : s₀.Holds (sinc p s.h-p.v s.r)) (hL : L.Holds (ell p s.h))
    (hv : v.Holds (p.v s.r)) (hg : rng.Holds s.W) :
    let foot : B := ⟨max 0 (v*L).lo,min unit s₀.hi⟩
    let u := if j = .small then
      let i := b.meet foot
      if 0 < k.lo then i.meet (rng*k.flip) else i
      else b.meet rng
    let W := if j = .small then (k*u).pct.meet rng else u
    let Y := if j.pre then W else C 1
    let e := if j = .small then u else (Y*k.flip).meet ⟨0,min unit s₀.hi⟩
    u.Holds (s.b j) ∧ W.Holds s.W ∧ Y.Holds (s.Y j) ∧ e.Holds (s.e j) := by
  obtain ⟨he₀,he₁⟩ := hs.eUnit hm hp
  have hi : s.e j ≤ val (min unit s₀.hi) := by
    rw [min_def]
    split
    · rwa [val_unit]
    · exact (hs.eHigh hm).trans hu.2
  by_cases hj : j = .small
  · subst j
    have hf : (⟨max 0 (v*L).lo,min unit s₀.hi⟩:B).Holds (s.e .small) := by
      refine ⟨?_,hi⟩
      dsimp only
      rw [max_def]
      split
      · exact (hv.mul hL).1.trans hs.smallE
      · rwa [val_zero]
    have ht := hb.meet hf
    let u := b.meet ⟨max 0 (v*L).lo,min unit s₀.hi⟩
    have ht' : (if 0 < k.lo then u.meet (rng*k.flip) else u).Holds (s.e .small) := by
      split
      · rename_i h
        have he := hg.mul (hk.flip h)
        rw [← div_eq_mul_one_div] at he
        exact ht.meet he
      · exact ht
    have hw := hk.mul ht'
    have h₁ : s.k*s.e .small = s.W := mul_div_cancel₀ _ hs.kPos.ne'
    rw [h₁] at hw
    have h₂ := (hw.pct hs.wNonneg (hm.pre rfl)).meet hg
    exact ⟨ht',h₂,h₂,ht'⟩
  · have h : (b.meet rng).Holds s.W := by
      rw [State.b,if_neg hj] at hb
      exact hb.meet hg
    let Y := if j.pre then b.meet rng else C 1
    have hy : Y.Holds (s.Y j) := by
      unfold Y State.Y
      split
      · exact h
      · exact one
    have he := hy.mul (hk.flip (hkp hj))
    rw [← div_eq_mul_one_div] at he
    have he' := he.meet (show (⟨0,min unit s₀.hi⟩:B).Holds (s.e j) from
      ⟨by change val 0 ≤ _; rwa [val_zero],hi⟩)
    simp only [if_neg hj]
    exact ⟨hb.meet (by rwa [State.b,if_neg hj]),h,hy,he'⟩

set_option maxHeartbeats 900000 in
theorem regionSound (hp : Smooth p log) (hc : Reliable c p log) (hs : Admissible p s)
    (hm : Mode j s) (hb : Within j b s) : Tracks p j (region c j b) s := by
  have hv := vRangeSound hp hc hb.r hb.rank.lo
  have hf := FRangeSound hp hc hb.r hb.rank.lo
  let v := vRange c b.r
  let hr : B := ⟨cutoff c (C 1-b.a+v*v).hi,b.r.hi-cutoff c (b.a+v*v).hi⟩
  have hhr : hr.Holds s.h := by
    have hh₀ := hs.left
    have hh₁ := hs.right
    rw [pow_two (p.v s.r)] at hh₀ hh₁
    have h₁ := cutoffSound hp hc hs.hp.le (hh₀.trans
      (((one.sub hb.a).add (hv.mul hv)).2))
    have h₂ := cutoffSound hp hc hs.Rn (hh₁.trans (hb.a.add (hv.mul hv)).2)
    refine ⟨h₁,?_⟩
    unfold hr
    dsimp only
    rw [val_sub]
    unfold State.R at h₂
    linarith only [hb.r.2,h₂]
  have shr := hhr.mul (hb.a.flip hb.aPos)
  rw [show s.h*(1/s.a) = s.k by
    have ha := hs.ap
    unfold State.h
    field_simp] at shr
  let k := b.k.meet (hr*b.a.flip)
  let h := hr.meet (b.a*k)
  have hk : k.Holds s.k := hb.k.meet shr
  have hh : h.Holds s.h := hhr.meet (hb.a.mul hk)
  have hk₀ : j ≠ .small → 0 < k.lo := fun hj =>
    lt_of_lt_of_le (hb.kPos hj) (le_max_left _ _)
  have hi : Interior h := by
    refine ⟨le_trans (cutoffNonneg _ _) (le_max_left _ _),?_⟩
    exact le_trans (min_le_left _ _) (le_trans
      (sub_le_self _ (cutoffNonneg _ _)) hb.rank.hi)
  let R := (b.r-h).pos
  have hR : R.Holds s.R := by
    have h₀ := (hb.r.sub hh).pos
    rw [max_eq_right (show 0 ≤ s.r - s.h from hs.Rn)] at h₀
    exact h₀
  have hRi : Interior R := by
    constructor
    · change 0 ≤ max (0*unit) _
      rw [zero_mul]
      exact le_max_left _ _
    · change max (0*unit) (b.r.hi-h.lo) ≤ 24*unit
      exact max_le (by decide) (le_trans (sub_le_self _ hi.lo) hb.rank.hi)
  let z := vRange c R
  let w := v*k
  let L := h*fRange c h
  have hz := vRangeSound hp hc hR hRi.lo
  have hw := hv.mul hk
  have hL := hh.mul (fRangeSound hp hc hh hi)
  have hG := wRange hp hc hs hk hv hh hz hw hL hb.a hi
  have hS := (decSound (c:=c) (q:=Sample.sinc) hh hi.lo hi.hi hp.sincDown
    (fun i hi => (hc i hi).sinc)).sub hv
  obtain ⟨hu,hW,hY,he⟩ := clipSound hs hp hm hb.u hk hk₀ hS hL hv hG
  have hmin := minDSound hp hs hb.a hz
  have hmax : s.d p ≤ s.W := sub_le_self _ (mul_nonneg (hs.wp hp).le
    (mul_nonneg hs.hp.le (phiPos hp hs.hp.le).le))
  let dom : B := ⟨minD b.a z,(region c j b).W.hi⟩
  have hd : dom.Holds (s.d p) := ⟨hmin,hmax.trans hW.2⟩
  exact ⟨⟨hb.r,hb.a,hk,hu,hb.rank,hb.aPos,hk₀⟩,hv,hf,FRangeUnit _ _,hR,hz,
    FRangeSound hp hc hR hRi.lo,hh,hw,hW,hY,he,hL,(hW.sub (hw.mul hL)).meet hd,hi,hRi⟩

theorem splitSound (hb : Within j b s) (i : Coord) :
    Within j (split b i).1 s ∨ Within j (split b i).2 s := by
  cases i with
  | r =>
    have ht := orderOk hb.r
    have hm : b.r.lo ≤ b.r.mid ∧ b.r.mid ≤ b.r.hi := by unfold mid; omega
    rcases hb.r.split with h|h
    · exact Or.inl ⟨h,hb.a,hb.k,hb.u,⟨hb.rank.lo,hm.2.trans hb.rank.hi⟩,hb.aPos,hb.kPos⟩
    · exact Or.inr ⟨h,hb.a,hb.k,hb.u,⟨hb.rank.lo.trans hm.1,hb.rank.hi⟩,hb.aPos,hb.kPos⟩
  | a =>
    have ht := orderOk hb.a
    have hm : b.a.lo ≤ b.a.mid := by unfold mid; omega
    rcases hb.a.split with h|h
    · exact Or.inl ⟨hb.r,h,hb.k,hb.u,hb.rank,hb.aPos,hb.kPos⟩
    · exact Or.inr ⟨hb.r,h,hb.k,hb.u,hb.rank,hb.aPos.trans_le hm,hb.kPos⟩
  | k =>
    have ht := orderOk hb.k
    have hm : b.k.lo ≤ b.k.mid := by unfold mid; omega
    rcases hb.k.split with h|h
    · exact Or.inl ⟨hb.r,hb.a,h,hb.u,hb.rank,hb.aPos,hb.kPos⟩
    · exact Or.inr ⟨hb.r,hb.a,h,hb.u,hb.rank,hb.aPos,fun hn => (hb.kPos hn).trans_le hm⟩
  | b =>
    rcases hb.u.split with h|h
    · exact Or.inl ⟨hb.r,hb.a,hb.k,h,hb.rank,hb.aPos,hb.kPos⟩
    · exact Or.inr ⟨hb.r,hb.a,hb.k,h,hb.rank,hb.aPos,hb.kPos⟩

end Cert.Large
