import FreeOrder.Certificate.LeftSound

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

variable {u J : K}

theorem rightSound (hp : Smooth p log) (hs : Admissible p s)
    (hl : Tracks p j l s) (ht : Inside t) (hx : Joint t p j x s)
    {g : A} (hg : A.At t g (u-F p s.r)) (hj : Saving p s J)
    (h : F p s.r < u) (hu : u ≤ min 1 (s.d p)) :
    ∃ q : K, 0 ≤ q ∧ q ≤ J ∧ A.At t (right l x g) q := by
  unfold right
  dsimp only
  split
  · rename_i he
    refine ⟨rightSaving p s _,rightNN hp hs _,hj.bound hp hs h hu,?_⟩
    have ha := hx.v.mul (A.one.add hx.r) ht
    rw [mul_comm] at ha
    have hi := ha.inverse ht ((one.add hl.box.r).mul hl.v) he
    have hb := ((((hx.H.mul hx.H ht).sub constTau).mul hx.w ht).mul hi ht).mul
      (A.ballAt (tauH.flip (by decide))) ht
    exact tauAmount ht ((hg.mul hg ht).mul (hb.squash ht (hb.box ht) (rightWNN hp hs)) ht)
  · exact ⟨0,le_rfl,hj.nn,A.zero⟩

theorem rightBSound (hp : Smooth p log) (hs : Admissible p s)
    (hl : Tracks p j l s) {g : B} (hg : g.Holds (u-F p s.r)) (hj : Saving p s J)
    (h : F p s.r < u) (hu : u ≤ min 1 (s.d p)) :
    ∃ q : K, 0 ≤ q ∧ q ≤ J ∧ (rightB l g).Holds q := by
  unfold rightB
  dsimp only
  split
  · rename_i he
    refine ⟨rightSaving p s _,rightNN hp hs _,hj.bound hp hs h hu,?_⟩
    have hi := ((one.add hl.box.r).mul hl.v).flip he
    have hh := ((one.add hp.toRegular.alphaH).sub hl.F).recip
      (le_trans (by norm_num) (Hpos hp.toRegular (F_unit hp hs.rp.le).2))
    have hb := ((((hh.mul hh).sub tauH).mul hl.w).mul hi).mul (tauH.flip (by decide))
    have ht := (halfTau.mul (hg.mul hg)).mul (shrinkSound hb (rightWNN hp hs))
    rw [mul_assoc] at ht
    exact ht
  · exact ⟨0,le_rfl,hj.nn,zero⟩

theorem gapSound (hp : Smooth p log) (hc : Reliable c p log) (hs : Admissible p s)
    (hm : Mode j s) (hl : Tracks p j l s) (ht : Inside t) (hx : Joint t p j x s)
    {d : A} (hd : A.At t d (s.d p)) (hj : Saving p s J) :
    ∃ q : K, 0 ≤ q ∧ q ≤ J ∧ A.At t (gap c j l x d) q := by
  unfold gap
  split
  · rename_i hpre
    split
    · rename_i h
      exact leftSound hp hc hs hl ht hx hd hj (hl.d.compareLt hl.Fz h)
    · split
      · rename_i h
        exact rightSound hp hs hl ht hx (hd.sub hx.F) hj (hl.F.compareLt hl.d h)
          (le_min ((dBelow hp hs).trans (hm.pre hpre)) le_rfl)
      · exact ⟨0,le_rfl,hj.nn,A.zero⟩
  · rename_i hpost
    split
    · rename_i h
      have hu := postBelow hp hs (hm.post (by simpa using hpost))
      have hb := (A.one.sub (hx.w.mul ((hx.h.mul hx.ph ht).thin hl.L) ht)).sub hx.F
      exact rightSound hp hs hl ht hx hb hj (hl.F.compareLt (one.sub (hl.w.mul hl.L))
        h) hu
    · exact ⟨0,le_rfl,hj.nn,A.zero⟩

theorem gapBSound (hp : Smooth p log) (hs : Admissible p s)
    (hm : Mode j s) (hl : Tracks p j l s) (hj : Saving p s J) :
    ∃ q : K, 0 ≤ q ∧ q ≤ J ∧ (gapB j l).Holds q := by
  unfold gapB
  split
  · rename_i hpre
    split
    · rename_i h
      exact leftBSound hp hs hl hj (hl.d.compareLt hl.Fz h)
    · split
      · rename_i h
        exact rightBSound hp hs hl (hl.d.sub hl.F) hj (hl.F.compareLt hl.d h)
          (le_min ((dBelow hp hs).trans (hm.pre hpre)) le_rfl)
      · exact ⟨0,le_rfl,hj.nn,zero⟩
  · rename_i hpost
    split
    · rename_i h
      have hu := postBelow hp hs (hm.post (by simpa using hpost))
      have hb := (one.sub (hl.w.mul hl.L)).sub hl.F
      exact rightBSound hp hs hl hb hj (hl.F.compareLt (one.sub (hl.w.mul hl.L))
        h) hu
    · exact ⟨0,le_rfl,hj.nn,zero⟩

end Cert.Large
