import FreeOrder.Certificate.ClockFacts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

/-- Keep the future average as the sole function parameter. -/
def v (r : ℝ) := exp (-r)
def clk (α : ℝ) (U : ℝ → ℝ) : Clock ℝ := ⟨α,v,U⟩

variable {f f' : ℝ → ℝ} {x y : ℝ}

theorem intervalRise (hl : x ≤ y) (h : ∀ t ∈ Icc x y, ∃ u, HasDerivAt f u t ∧ 0 ≤ u) :
    f x ≤ f y := by
  rcases hl.eq_or_lt with he|he
  · exact (congrArg f he).le
  have hc : ContinuousOn f (Icc x y) := by
    intro t ht
    obtain ⟨_,hd,_⟩ := h t ht
    exact hd.continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (Ioo x y) := by
    intro t ht
    obtain ⟨_,hd,_⟩ := h t (Ioo_subset_Icc_self ht)
    exact hd.differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,he'⟩ := exists_deriv_eq_slope f he hc hd
  obtain ⟨_,h₀,h₁⟩ := h t (Ioo_subset_Icc_self ht)
  rw [h₀.deriv] at he'
  have hh := (le_div_iff₀ (sub_pos.mpr he)).mp (h₁.trans_eq he')
  linarith only [hh]

theorem ray (h : ∀ t, 0 ≤ t → ∃ u, HasDerivAt f u t ∧ 0 ≤ u) :
    Increasing f := by
  intro x y hx hxy
  exact intervalRise hxy (fun t ht => h t (hx.trans ht.1))

theorem rayPos (h₀ : 0 ≤ f 0) (h : ∀ t, 0 ≤ t → ∃ u, HasDerivAt f u t ∧ 0 ≤ u)
    (hx : 0 ≤ x) : 0 ≤ f x := h₀.trans (ray h 0 x le_rfl hx)

theorem oneSided (hc : ContinuousOn f (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt f (f' t) t)
    (hx : 0 ≤ x) (hy : x < y) :
    ∃ z, x < z ∧ z < y ∧ f y = f x+(y-x)*f' z := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f f' hy
    (hc.mono (fun _ ht => hx.trans ht.1)) (fun _ ht => hd _ (hx.trans_lt ht.1))
  have hh := (eq_div_iff (sub_pos.mpr hy).ne').mp he
  exact ⟨z,hz.1,hz.2,by linarith only [hh]⟩

theorem secant (hc : ContinuousOn f (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt f (f' t) t) :
    Secant f f' := by
  intro x y hx hy
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨z,h₁,h₂,he⟩ := oneSided hc hd hx h
    exact ⟨z,(min_le_left _ _).trans h₁.le,h₂.le.trans (le_max_right _ _),
      by linarith only [he]⟩
  · subst y
    exact ⟨x,min_le_left _ _,le_max_left _ _,by simp⟩
  · obtain ⟨z,h₁,h₂,he⟩ := oneSided hc hd hy h
    exact ⟨z,(min_le_right _ _).trans h₁.le,h₂.le.trans (le_max_left _ _),he⟩

theorem secantFull (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) :
    Secant f f' :=
  secant (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t ht.le)

theorem vp (x : ℝ) : 0 < v x := exp_pos _
theorem v0 : v 0 = 1 := by simp [v]
theorem vpAdd (x y : ℝ) : v (x+y) = v x*v y := by simp [v,exp_add,mul_comm]
theorem vrel (x : ℝ) : v x * exp x = 1 := by
  rw [v,← exp_add,neg_add_cancel,exp_zero]
theorem vDown (h : x ≤ y) : v y ≤ v x := exp_le_exp.mpr (neg_le_neg h)
theorem vDeriv (x : ℝ) : HasDerivAt v (-v x) x := by
  unfold v
  simpa using (hasDerivAt_id' x).neg.exp

theorem vLower (x : ℝ) : 1-x ≤ v x := by
  unfold v
  linarith only [add_one_le_exp (-x)]

theorem vUpper (hx : 0 ≤ x) : v x ≤ 1-x+x^2/2 := by
  have h : 0 ≤ (fun t : ℝ => 1-t+t^2/2-v t) x := by
    apply rayPos _ _ hx
    · norm_num [v]
    intro t _
    have hd := (((hasDerivAt_id' t).const_sub 1).add
      (((hasDerivAt_id' t).pow 2).div_const 2)).sub (vDeriv t)
    refine ⟨_,hd,?_⟩
    norm_num
    linarith only [vLower t]
  linarith only [h]

theorem vCubic (hx : 0 ≤ x) : 1-x+x^2/2-x^3/6 ≤ v x := by
  have h : 0 ≤ (fun t : ℝ => v t-(1-t+t^2/2-t^3/6)) x := by
    apply rayPos _ _ hx
    · norm_num [v]
    intro t ht
    have hd := (vDeriv t).sub ((((hasDerivAt_id' t).const_sub 1).add
      (((hasDerivAt_id' t).pow 2).div_const 2)).sub (((hasDerivAt_id' t).pow 3).div_const 6))
    refine ⟨_,hd,?_⟩
    norm_num
    linarith only [vUpper ht]
  linarith only [h]

theorem vTail (hx : 24 ≤ x) : x*v x ≤ 24*v 24 := by
  have hl := add_one_le_exp (x-24)
  have he := mul_le_mul_of_nonneg_right hl (vp x).le
  rw [v,← exp_add,show x-24 + -x = -24 by ring] at he
  unfold v
  linarith only [he,mul_le_mul_of_nonneg_right hx (exp_pos (-x)).le]

theorem expLow (hx : 0 ≤ x) : 1+x+x^2/2+x^3/6+x^4/24 ≤ exp x := by
  have h := sum_le_exp_of_nonneg hx 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact h

end Cert.RealBridge
