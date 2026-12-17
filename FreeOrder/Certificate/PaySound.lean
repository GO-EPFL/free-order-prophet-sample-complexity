import FreeOrder.Certificate.GapSound

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

variable {J : K}

def expense (p : Clock K) (s : State K) (j : Kind) (q v h : K) :=
  s.a*(1/v)*p.v (s.h+s.a*s.d p*s.tariff p j)*q*(1/h)*(1/h)
def cost (p : Clock K) (s : State K) (j : Kind) (J : K) :=
  expense p s j J (p.v s.r) (s.prob p)

theorem posLo (a : B) : 0 ≤ a.pos.lo :=
  le_trans (by decide : 0 ≤ (C 0).lo) (le_max_left _ _)

theorem probPos (hp : Smooth p log) (hs : Admissible p s) : 0 < s.prob p := by
  have h := hp.sincLo s.h hs.hp.le
  rw [sinc,if_neg hs.hp.ne'] at h
  have ht := (le_div_iff₀ hs.hp).mp h
  exact (mul_pos (div_pos zero_lt_one (add_pos zero_lt_one hs.hp)) hs.hp).trans_le ht

theorem argNN (hp : Smooth p log) (hs : Admissible p s) (hm : Mode j s) :
    0 ≤ s.h+s.a*s.d p*s.tariff p j :=
  add_nonneg hs.hp.le (mul_nonneg (mul_nonneg hs.ap.le hs.dNonneg) (hs.Pnonneg hp hm))

theorem costNN (hp : Smooth p log) (hs : Admissible p s) (hm : Mode j s)
    (hj : Saving p s J) : 0 ≤ cost p s j J := by
  have hh := (probPos hp hs).le
  have hr := hp.pos _ hs.rp.le
  have hu := hp.pos _ (argNN hp hs hm)
  have ha := hs.ap
  have hq := hj.nn
  unfold cost expense
  positivity

theorem expenseBound (hp : Smooth p log) (hs : Admissible p s) (hm : Mode j s)
    {q v h : K} (hq : 0 ≤ q) (hq' : q ≤ J) (hv : p.v s.r ≤ v) (hh : s.prob p ≤ h) :
    expense p s j q v h ≤ cost p s j J := by
  have hp₁ := hp.strict _ hs.rp.le
  have hp₂ := probPos hp hs
  have hu := hp.pos _ (argNN hp hs hm)
  have ha := hs.ap
  have hn := hq.trans hq'
  have hv' := hp₁.trans_le hv
  have hh' := hp₂.trans_le hh
  unfold cost expense
  gcongr

theorem paySound (hp : Smooth p log) (hc : Reliable c p log) (hs : Admissible p s)
    (hm : Mode j s) (hl : Tracks p j l s) (ht : Inside t) (hx : Joint t p j x s)
    (hj : Saving p s J) :
    ∃ q : K, q ≤ cost p s j J ∧ A.At t (pay c j l x) q := by
  unfold pay
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have hd : A.At t (if j.pre then (x.Y-x.w*((x.h*x.ph).thin l.L)).thin l.d
        else A.ball l.d) (s.d p) := by
      split
      · rename_i he
        have hY := hx.Y
        rw [State.Y,if_pos he] at hY
        exact (hY.sub (hx.w.mul ((hx.h.mul hx.ph ht).thin hl.L) ht)).thin hl.d
      · exact A.ballAt hl.d
    obtain ⟨q,hq,hq',hg⟩ := gapSound hp hc hs hm hl ht hx hd hj
    refine ⟨_,expenseBound hp hs hm hq hq' le_rfl le_rfl,?_⟩
    have ha := hx.h.add ((hx.a.mul hd ht).mul hx.P ht)
    have hb := (ha.box ht).pos
    rw [max_eq_right (argNN hp hs hm)] at hb
    have hv := vLinearSound hp hc ht ha hb (posLo _)
    have hh := A.one.sub (vLinearSound hp hc ht hx.h hl.h hl.rankH.lo)
    have hi := hh.inverse ht (one.sub (vRangeSound hp hc hl.h hl.rankH.lo)) h.1
    exact (((((hx.a.mul (hx.v.inverse ht hl.v h.2) ht).mul hv ht).mul hg ht).mul hi ht).mul hi ht)
  · exact ⟨0,costNN hp hs hm hj,A.zero⟩

theorem basicSound (hp : Smooth p log) (hc : Reliable c p log) (hs : Admissible p s)
    (hm : Mode j s) (hl : Tracks p j l s) (hj : Saving p s J) :
    val (basic c j l) ≤ cost p s j J := by
  unfold basic
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨q,hq,hq',hg⟩ := gapBSound hp hs hm hl hj
    have ht := hg.pos
    rw [max_eq_right hq] at ht
    have ha := (hl.h.add ((hl.box.a.mul hl.d).mul (hl.priceH hp.toRegular))).pos
    rw [max_eq_right (argNN hp hs hm)] at ha
    have hu := vRangeSound hp hc ha (posLo _)
    have hh := one.sub (vRangeSound hp hc hl.h hl.rankH.lo)
    have hi := (point (K:=K) _).flip (show 0 < (pt _).lo from h.1)
    have hv := (point (K:=K) _).flip (show 0 < (pt _).lo from h.2)
    exact (((((hl.box.a.mul hv).mul hu).mul ht).mul hi).mul hi).1.trans
      (expenseBound hp hs hm hq hq' hl.v.2 hh.2)
  · rw [val_zero]
    exact costNN hp hs hm hj

end Cert.Large
