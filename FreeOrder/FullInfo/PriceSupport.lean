import FreeOrder.FullInfo.PriceCap

/-! Two moments give an affine lower bound on the allocation marker.
The supporting line is applied to the complementary profile. -/
noncomputable section
open MeasureTheory Set Real Cert Cert.Path Cert.RealBridge
open scoped Topology
namespace FreeOrder.FullInfo.Direct

variable (p : Profile) {A B a r x y u : ℝ}

lemma dual_moment (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : (1-A)^2 ≤ 8*B*v r) :
    p.G r ≤ A*p.μ + B*p.a := by
  have he (z : ℝ) : z - v r ≤ A*z + B*(2*z^2) := by
    rcases hB.eq_or_lt with he|hb
    · subst B
      have hh : 1-A = 0 := sq_eq_zero_iff.mp (le_antisymm
        (by simpa only [mul_zero,zero_mul] using ht) (sq_nonneg _))
      have h : A = 1 := by linarith only [hh]
      rw [h,one_mul,zero_mul,add_zero]
      exact sub_le_self _ (vp r).le
    apply (mul_le_mul_iff_right₀ (show 0 < 8*B by positivity)).mp
    linarith only [sq_nonneg (4*B*z-(1-A)),ht]
  have h : p.m r - v r*p.h r ≤ A*p.m r + B*p.m₂ r := by
    refine slopeOrder (f:=fun t => p.m t - v r * p.h t)
      (g:=fun t => A*p.m t + B*p.m₂ t)
      (p.cm.sub (continuous_const.mul p.ch)).continuousOn
      ((continuous_const.mul p.cm).add (continuous_const.mul p.cm₂)).continuousOn ?_ hr ?_
    · simp [p.m0,p.m₂0,p.start]
    intro t ht'
    refine ⟨_,_,(p.dm t).sub ((p.dh t).const_mul _),
      ((p.dm t).const_mul _).add ((p.dm₂ t).const_mul _),?_⟩
    linarith only [mul_le_mul_of_nonneg_right (he (v t)) (p.lp t ht'.1.le).le]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (p.mu hr) hA)
    (mul_le_mul_of_nonneg_left (p.m₂u hr) hB))

lemma marker (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : (1-A)^2 ≤ 8*B*v r)
    (ha : a ≤ p.a) (hx : x ≤ p.μ) :
    F₀ r-A*(1-x)-B*(1-a) ≤ p.G r := by
  have hh := dual_moment p.other hr hA hB ht
  rw [p.oμ,p.oa,Profile.G,p.o1 hr] at hh
  change 1-v r-p.m r-v r*(r-p.h r) ≤ _ at hh
  unfold F₀ Profile.G
  linarith only [hh,mul_le_mul_of_nonneg_left hx hA,mul_le_mul_of_nonneg_left ha hB]

lemma lower (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : (1-A)^2 ≤ 8*B*v r)
    (ha : a ≤ p.a) (hx : x ≤ p.μ) (hy : y ≤ F₀ r) (hu : u ∈ Icc (F₀ r) 1) :
    max 0 (y-A*(1-x)-B*(1-a)) ≤ p.a*p.Wbar u := by
  have hh : p.G r ≤ p.a*p.Wbar u := by
    have he := mul_le_mul_of_nonneg_left (p.barHigh hr hu) p.ap.le
    rwa [Profile.W,mul_div_cancel₀ _ p.ap.ne'] at he
  exact (max_le (p.gn hr) (le_trans (by linarith only [hy]) (marker p hr hA hB ht ha hx))).trans hh

end FreeOrder.FullInfo.Direct
end
