import FreeOrder.Certificate.PaySound

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

variable {J σ : K} {f : Panel}

def zeroBase (f : Panel) (p : Clock K) (s : State K) (j : Kind) :=
  (store f p s j).1+val f.η*p.v s.r-(if j.pre then 0 else (3/8)*(p.v s.r/s.a))

/-- The two differential tests at a state. The second has already been
    multiplied by h, which is strictly positive on admissible states. -/
structure Bounds (f : Panel) (p : Clock K) (log : K → K) (s : State K) (j : Kind)
    (σ J : K) : Prop where
  no : zeroBase f p s j+σ*(netFlow p s j-max 0 (signedLag p log s j)) ≤ 0
  yes : s.h*zeroBase f p s j+(store f p s j).2+σ*(s.h*netFlow p s j) ≤ cost p s j J

structure Evaluated (y : Test) (t : Four K) (f : Panel) (p : Clock K) (s : State K)
    (j : Kind) (σ : K) : Prop where
  z : A.At t y.Z (netFlow p s j)
  base : A.At t y.base (zeroBase f p s j)
  part : A.At t y.part (s.h*zeroBase f p s j+(store f p s j).2)
  surv : y.σ.Holds σ
  nn : 0 ≤ σ

theorem setupSound (f : Panel) (hp : Smooth p log) (hc : Reliable c p log)
    (hs : Admissible p s) (hm : Mode j s) (hl : Tracks p j l s) (ha : Alive p j s σ)
    (ht : Inside t) (hx : Joint t p j x s) (hr : x.r.c = l.box.r.mid)
    (hv : l.v = vRange c l.box.r) (hf : l.F = FRange c l.box.r) :
    Evaluated (setup c f j l x) t f p s j σ := by
  obtain ⟨hb,hb'⟩ := storageSound f hp hs hm hl ht hx
  have hloss : A.At t (if j.pre then A.C 0 else A.scale tau.lo (x.v*x.a.inverse l.box.a))
      (if j.pre then 0 else (3/8)*(p.v s.r/s.a)) := by
    split
    · exact A.zero
    · have hi := hx.v.mul (hx.a.inverse ht hl.box.a hl.box.aPos) ht
      rw [← div_eq_mul_one_div] at hi
      exact mulTau ht hi
  have hz := ZSound hp hc hs hm hl ht hx hr hv hf
  have hB := (hb.add (hx.v.scale f.η ht)).sub hloss
  refine ⟨hz,hB,(hx.h.mul hB ht).add hb',survSound hp hc hs hm hl ha,?_⟩
  obtain ⟨hf₁,hf₂⟩ := F_unit hp hs.rp.le
  have hg := Hmin hp.toRegular hf₁ hf₂
  have hM : 0 ≤ priceF p (F p s.r) := by unfold priceF; linarith only [hg,hf₂]
  have hI := (areaSound hm hl).1
  have hW := hs.wNonneg
  have hA := hs.ap
  exact (hp.pos _ (by positivity)).trans ha.lo

theorem comboSign {a b : A} {s : B} {u v : K} (ha : A.At t a u) (hb : A.At t b v)
    (ht : Inside t) (hs : s.Holds σ) (h : combo a b s ≤ 0) : u+σ*v ≤ 0 :=
  (ha.combo hb ht hs).trans ((val_mono h).trans_eq val_zero)

theorem r0Sound (hp : Smooth p log) (hc : Reliable c p log)
    (hs : Admissible p s) (hl : Tracks p j l s) (ht : Inside t)
    (hx : Joint t p j x s) {y : Test} (hy : Evaluated y t f p s j σ)
    (ok : R0 c j l x y = true) :
    zeroBase f p s j+σ*(netFlow p s j-max 0 (signedLag p log s j)) ≤ 0 := by
  simp only [R0,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with h|h
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_self _ (le_max_left _ _)) hy.nn)).trans (comboSign hy.base hy.z ht hy.surv h)
  · have hl' := lagSound hp hc hs hl ht hx
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (le_max_right _ _)) hy.nn)).trans
      (comboSign hy.base (hy.z.sub hl') ht hy.surv h)

theorem r1Sound (hp : Smooth p log) (hc : Reliable c p log)
    (hs : Admissible p s) (hm : Mode j s) (hl : Tracks p j l s) (ht : Inside t)
    (hx : Joint t p j x s) {y : Test} (hy : Evaluated y t f p s j σ)
    (hj : Saving p s J) (ok : R1 c j l x y = true) :
    s.h*zeroBase f p s j+(store f p s j).2+σ*(s.h*netFlow p s j) ≤ cost p s j J := by
  simp only [R1,Bool.or_eq_true,decide_eq_true_eq] at ok
  have hz := hx.h.mul hy.z ht
  rcases ok with (h|h)|h
  · exact (comboSign hy.part hz ht hy.surv h).trans (costNN hp hs hm hj)
  · exact (hy.part.combo hz ht hy.surv).trans
      ((val_mono h).trans (basicSound hp hc hs hm hl hj))
  · obtain ⟨q,hq,he⟩ := paySound hp hc hs hm hl ht hx hj
    have h' := comboSign (hy.part.sub he) hz ht hy.surv h
    linarith only [hq,h']

theorem passSound (hp : Smooth p log) (hc : Reliable c p log)
    (hs : Admissible p s) (hm : Mode j s) (hl : Tracks p j l s)
    (ha : Alive p j s σ) (hj : Saving p s J)
    (hv : l.v = vRange c l.box.r) (hf : l.F = FRange c l.box.r)
    (ok : pass c f j l = true) : Bounds f p log s j σ J := by
  obtain ⟨t,ht,hx,hr⟩ := varsSound hp hc hs hl hv
  have hy := setupSound f hp hc hs hm hl ha ht hx hr hv hf
  simp only [pass,Bool.and_eq_true] at ok
  exact ⟨r0Sound hp hc hs hl ht hx hy ok.1,r1Sound hp hc hs hm hl ht hx hy hj ok.2⟩

end Cert.Large
