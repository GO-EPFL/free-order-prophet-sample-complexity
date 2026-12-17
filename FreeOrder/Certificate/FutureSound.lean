import FreeOrder.Certificate.SurvivalSound

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def future (y w : K) :=
  let δ := min w (1-y)
  y+δ-δ^2/(2*w)

theorem futureSmall {w y : K} (_hw : 0 < w) (h : y+w ≤ 1) :
    future y w = y+(1/2)*w := by
  have h₁ : w ≤ 1-y := by linarith only [h]
  unfold future
  rw [min_eq_left h₁]
  field_simp
  ring

theorem futureLarge {w y : K} (hw : 0 < w) (h : 1 ≤ y+w) :
    future y w = 1-(1/2)*((1-y)*(1-y)*(1/w)) := by
  have h₁ : 1-y ≤ w := by linarith only [h]
  unfold future
  rw [min_eq_right h₁]
  field_simp
  ring

theorem futureBounds {w y : K} (hw : 0 < w) (hy : y ≤ 1) :
    y+(1/2)*min w (1-y) ≤ future y w ∧ future y w ≤ 1 ∧ future y w ≤ y+(1/2)*w := by
  rcases le_total (y+w) 1 with h|h
  · rw [futureSmall hw h,min_eq_left (show w ≤ 1-y by linarith only [h])]
    exact ⟨le_rfl,by linarith only [hw,h],le_rfl⟩
  · have hl : 1-y ≤ w := by linarith only [h]
    rw [futureLarge hw h,min_eq_right hl]
    have hz : 0 ≤ 1-y := sub_nonneg.mpr hy
    have h₁ := mul_le_mul_of_nonneg_left hl hz
    have h₂ := sq_nonneg (w-(1-y))
    refine ⟨?_,?_,?_⟩
    · field_simp
      linarith only [h₁]
    · exact sub_le_self _ (by positivity)
    · field_simp
      linarith only [h₂]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

theorem extraSound (hp : Smooth p log) (hs : Admissible p s) (hm : Mode j s)
    (hl : Tracks p j l s) (ht : Inside t) (hx : Joint t p j x s) :
    A.At t (extra j l x) (future (s.Y j) (s.w p)) := by
  have hw := hs.wp hp
  have h := hl.Y.add hl.w
  unfold extra
  split
  · split
    · rename_i h₀
      have h₁ := h.compare one (by simpa [C,pt] using h₀)
      rw [futureSmall hw h₁]
      exact hx.Y.add (halfProd ht hx.w)
    · split
      · rename_i h₂
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h₂
        have h₃ := one.compare h (by simpa [C,pt] using h₂.1)
        rw [futureLarge hw h₃]
        have hg := A.one.sub hx.Y
        exact A.one.sub (halfProd ht ((hg.mul hg ht).mul (hx.w.inverse ht hl.w h₂.2) ht))
      · obtain ⟨h₁,h₂,h₃⟩ := futureBounds hw (hs.Yunit hm).2
        have hl₁ := hl.Y.add (halfH.mul (hl.w.infB (one.sub hl.Y)))
        have hu₁ := hl.Y.add (halfH.mul hl.w)
        apply A.ballAt
        refine ⟨hl₁.1.trans h₁,?_⟩
        dsimp only
        rw [min_def]
        split
        · rwa [val_unit]
        · exact h₃.trans hu₁.2
  · rename_i hj
    have h₁ : s.Y j = 1 := if_neg hj
    rw [h₁,futureLarge hw (by linarith only [hw])]
    simpa using (A.one (K:=K) (t:=t))

def netFlow (p : Clock K) (s : State K) (j : Kind) :=
  let D := s.r*p.v s.r*(s.head p*s.head p-3/8)
  let Q := max 0 (D+(if j.pre then (3/8)*s.w p else 0) -
    s.tariff p j*s.tariff p j*p.v s.r*s.h)
  let T := TM p s.r+(3/8)*(p.v s.r*future (s.Y j) (s.w p))
  Q-s.tariff p j*T

theorem ZSound (hp : Smooth p log) (hc : Reliable c p log)
    (hs : Admissible p s) (hm : Mode j s) (hl : Tracks p j l s)
    (ht : Inside t) (hx : Joint t p j x s) (hr : x.r.c = l.box.r.mid)
    (hv : l.v = vRange c l.box.r) (hf : l.F = FRange c l.box.r) :
    A.At t (Z c j l x) (netFlow p s j) := by
  have hD := (hx.r.mul hx.v ht).mul ((hx.H.mul hx.H ht).sub constTau) ht
  have hb : A.At t (if j.pre then A.scale tau.lo x.w else A.C 0)
      (if j.pre then (3/8)*s.w p else 0) := by
    split
    · exact mulTau ht hx.w
    · exact A.zero
  have hq := ((hD.add hb).sub (((hx.P.mul hx.P ht).mul hx.v ht).mul hx.h ht)).positive ht
  have h₁ : l.box.r.Holds (val x.r.c:K) := hr.symm ▸ hl.box.r.midH
  have hi : Interior (pt x.r.c) := by
    obtain ⟨h₁,h₂⟩ := bracket l.box.r hl.box.r hl.box.rank
    rw [hr]
    exact ⟨h₁,h₂⟩
  have hc₀ := (vPointSound hp hc hi.lo).mul (avgSound hp hc (point _) hi)
  have hn := loReal (point (K:=K) x.r.c) hi.lo
  obtain ⟨z,ha,hb',he⟩ := hp.mvT _ _ hs.rp.le hn
  have hz := between hl.box.r h₁ ha hb'
  have hvz := vRangeSound hp hc hz hl.box.rank.lo
  have hfz := FRangeSound hp hc hz hl.box.rank.lo
  rw [← hv] at hvz
  rw [← hf] at hfz
  have hmz := MRangeSound hp.toRegular hfz hl.unitF.1 hl.unitF.2
  have htm := hx.r.approx ht hc₀ (hvz.mul hmz).neg
  erw [← he] at htm
  have ht₁ := htm.add (mulTau ht (hx.v.mul (extraSound hp hs hm hl ht hx) ht))
  exact hq.sub (hx.P.mul ht₁ ht)

end Cert.Large
