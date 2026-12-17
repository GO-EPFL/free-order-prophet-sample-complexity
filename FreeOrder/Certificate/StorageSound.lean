import FreeOrder.Certificate.Couple

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- D0 less the polynomial allowance in the pre-cap region, and D1.
The term g*rho*v/a equals g^2/h because w = vh/a. -/
def store (f : Panel) (p : Clock K) (s : State K) (j : Kind) : K × K :=
  let d := f.gradient (s.X p) (s.Y j) s.U (s.L p) (s.w p) (s.e j) j.pre
  let z := p.v s.r/s.a
  let q := f.pen (s.Y j)
  let ρ := s.rho p j
  if j.pre then
    (d.1-f.penD (s.Y j)*s.g p j*ρ*z, d.2-q*z*(ρ*(2-ρ)))
  else (d.1+2*(q*z), d.2-q*z)

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

theorem rhoUnit (hp : Smooth p log) (hs : Admissible p s) (hm : Mode j s) :
    0 ≤ s.rho p j ∧ s.rho p j ≤ 1 := by
  have hw := hs.wp hp
  refine ⟨div_nonneg (le_max_left _ _) hw.le,(div_le_iff₀ hw).mpr ?_⟩
  rw [one_mul]
  exact max_le hw.le (by linarith only [(hs.Yunit hm).2])

theorem rhoSound (hp : Smooth p log) (hs : Admissible p s) (hm : Mode j s)
    (hl : Tracks p j l s) :
    let g := (l.Y+l.w-C 1).pos
    let ρ := if g.hi ≤ 0 then C 0 else g.share l.w
    g.Holds (s.g p j) ∧ ρ.Holds (s.rho p j) := by
  have h := ((hl.Y.add hl.w).sub one).pos
  have hu := rhoUnit hp hs hm
  refine ⟨h,?_⟩
  split
  · rename_i hz
    have he := le_antisymm (h.nonpos hz) (le_max_left _ _)
    unfold State.rho State.g
    rw [he,zero_div]
    exact zero
  · exact h.share hl.w hu.1 hu.2

theorem attenuate {q : K} {r : B} (h : r.Holds q) (hl : 0 ≤ q) (hu : q ≤ 1) :
    (C 1-(C 1-r).sec).pct.Holds (q*(2-q)) := by
  have he : 1-(1-q)*(1-q) = q*(2-q) := by ring
  have ht := one.sub (one.sub h).sec
  rw [he] at ht
  exact ht.pct (mul_nonneg hl (by linarith)) (he ▸ sub_le_self _ (mul_self_nonneg (1-q)))

theorem exactRho (hp : Smooth p log) (hs : Admissible p s) (hl : Tracks p j l s)
    (ht : Inside t) (hx : Joint t p j x s)
    (hpos : 0 < l.w.lo) (hg : 0 < (l.Y+l.w-C 1).pos.lo) :
    let a := (A.C 1-x.Y)*x.w.inverse l.w
    A.At t (A.C 1-a*a) (s.rho p j*(2-s.rho p j)) := by
  have h := ((hl.Y.add hl.w).sub one).pos
  have he : 0 < max 0 (s.Y j+s.w p-1) := (positiveVal hg).trans_le h.1
  have hd : 0 < s.Y j+s.w p-1 := by
    by_contra! hn
    rw [max_eq_left hn] at he
    exact lt_irrefl _ he
  have hw := hs.wp hp
  have hu := (A.one.sub hx.Y).mul (hx.w.inverse ht hl.w hpos) ht
  have h₁ : (1-s.Y j)*(1/s.w p) = 1-s.rho p j := by
    unfold State.rho State.g
    rw [max_eq_right hd.le]
    field_simp
    ring
  rw [h₁] at hu
  have ht' := A.one.sub (hu.mul hu ht)
  rw [show 1-(1-s.rho p j)*(1-s.rho p j) = s.rho p j*(2-s.rho p j) by ring] at ht'
  exact ht'

theorem storageSound (f : Panel) (hp : Smooth p log) (hs : Admissible p s)
    (hm : Mode j s) (hl : Tracks p j l s) (ht : Inside t) (hx : Joint t p j x s) :
    A.At t (storage f j l x).1 (store f p s j).1 ∧
    A.At t (storage f j l x).2 (store f p s j).2 := by
  have h₆ := hx.v.times 6
  have h₇ := (integer (K:=K) 6).mul hl.v
  rw [Int.cast_ofNat] at h₆ h₇
  have hv := hp.pos _ hs.rp.le
  have hX := h₆.squash ht h₇ (by positivity)
  have hu := hx.h.squash ht hl.h hs.hp.le
  have hw := hx.w.squash ht hl.w (hs.wp hp).le
  obtain ⟨hb₁,hb₂⟩ := f.polySound ht hX hx.Y hu hw hx.w hx.e j.pre
  have hza := hx.v.mul (hx.a.inverse ht hl.box.a hl.box.aPos) ht
  have hz := hl.v.mul (hl.box.a.flip hl.box.aPos)
  rw [← div_eq_mul_one_div] at hza hz
  have hqa := f.qSound ht hx.Y
  have hq := f.qBSound hl.Y
  have hvq := hqa.mul hza ht
  unfold storage store
  dsimp only
  split
  · obtain ⟨hg,hρ⟩ := rhoSound hp hs hm hl
    have hd := (((f.qDSound hl.Y).mul hg).mul hρ).mul hz
    refine ⟨hb₁.sub (A.ballAt hd),hb₂.sub ?_⟩
    split
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact hvq.mul (exactRho hp hs hl ht hx h.1 h.2) ht
    · have hr := rhoUnit hp hs hm
      exact A.ballAt ((hq.mul hz).mul (attenuate hρ hr.1 hr.2))
  · have hd := hvq.times 2
    rw [Int.cast_ofNat] at hd
    exact ⟨hb₁.add hd,hb₂.sub hvq⟩
end Cert.Large
