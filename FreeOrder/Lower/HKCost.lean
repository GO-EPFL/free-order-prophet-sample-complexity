import FreeOrder.Lower.HKFlow

/-! The second world's first-order term cancels exactly. The remaining
cost is quadratic in the change of scale and linear in the collar width. -/
open FreeOrder.FullInfo Set MeasureTheory Filter FreeOrder.Upper FreeOrder.Upper.Pooling
noncomputable section
namespace FreeOrder.Lower.HillKertz
variable {c a r δ : ℝ} {hc : 0 < c} {h1 : c < 1}

def scaledRate (hc : 0 < c) (h1 : c < 1) (r : ℝ) :=
  comparisonRate (fun t => intensity hc h1 (t/r)) r

theorem scaled_clock (hc : 0 < c) (h1 : c < 1) (hr : 0 < r)
    (hroot : (∫ x in Ioo (0 : ℝ) 1, 1/(c⁻¹-1+x*(1-Real.log x))) = 1) :
    (∫ t in (0:ℝ)..r*coordinate c 1, 1/scaledRate hc h1 r t) = 1 := by
  have hp := (mul_pos hr (endpoint_pos hc h1)).le
  have he : (∫ t in (0:ℝ)..r*coordinate c 1, 1/scaledRate hc h1 r t) =
      (∫ t in (0:ℝ)..r*coordinate c 1, (1 / generator hc h1 (t/r))/r) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hp]
    intro x hx
    dsimp only [scaledRate]
    rw [scaled_rate hc h1 hr hx.1,← div_mul_eq_div_div,mul_comm]
  rw [he,intervalIntegral.integral_div,
    intervalIntegral.integral_comp_div (fun x => 1 / generator hc h1 x) hr.ne',
    zero_div,mul_div_cancel_left₀ _ hr.ne',root_clock hc h1 hroot,smul_eq_mul,mul_one,div_self hr.ne']

theorem scaled_critical (hc : 0 < c) (h1 : c < 1) (hr : 0 < r) :
    r*coordinate c 1 = c*((∫ t in (0:ℝ)..r*coordinate c 1, 1-(curve hc h1).G (t/r)) + r) := by
  rw [intervalIntegral.integral_comp_div (fun x => 1 - (curve hc h1).G x) hr.ne',
    zero_div,mul_div_cancel_left₀ _ hr.ne',smul_eq_mul]
  linarith only [congrArg (r*·) (critical hc h1)]

theorem scaled_deriv (hc : 0 < c) (h1 : c < 1) (hr : 0 < r)
    (x : ℝ) (hx : x ∈ Ioo 0 (r*coordinate c 1)) :
    HasDerivAt (fun t => c * (curve hc h1).G (t/r)) (r/scaledRate hc h1 r x^2) x := by
  have hxr : x/r ∈ Ioo 0 (coordinate c 1) :=
    ⟨div_pos hx.1 hr,(div_lt_iff₀ hr).mpr (by rw [mul_comm]; exact hx.2)⟩
  have hd := ((curve_deriv hc h1 hxr).comp_of_eq x ((hasDerivAt_id' x).div_const r) rfl).const_mul c
  have hp := denom_pos hc h1 ((curve hc h1).range (x/r))
  unfold scaledRate
  rw [scaled_rate hc h1 hr hx.1.le]
  convert hd using 1 <;> first | rfl | (unfold generator speed; field_simp)

namespace Splice
variable (B : Splice hc h1 a r δ)

theorem G_eq (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (curve hc h1).G (x/r)*Real.exp (-B.error x) = B.shifted.G x := by
  change _ = (curve hc h1).G x * Real.exp (- B.s x)
  rcases hx.eq_or_lt with he|he
  · rw [← he,zero_div,(curve hc h1).zero,zero_mul,zero_mul]
  have h₁ := G_positive hc h1 he
  have h₂ := G_positive hc h1 (div_pos he hr)
  have heq : -B.error x = Real.log ((curve hc h1).G x) - B.s x -
      Real.log ((curve hc h1).G (x/r)) := by
    unfold error N intensity
    ring
  rw [heq,Real.exp_sub,Real.exp_log h₂, mul_div_cancel₀ _ h₂.ne',sub_eq_add_neg,
    Real.exp_add,Real.exp_log h₁]

theorem integral_eq (hr : 1 ≤ r) :
    (∫ t in (0:ℝ)..r*coordinate c 1,
      1-(curve hc h1).G (t/r)*Real.exp (-B.error t)) =
      ∫ t in (0:ℝ)..coordinate c 1, 1-B.shifted.G t := by
  have hV := (endpoint_pos hc h1).le
  have hT := le_mul_of_one_le_left hV hr
  have hcont : Continuous (fun x => 1 - B.shifted.G x) := continuous_const.sub B.shifted.continuous
  have hz : (∫ t in coordinate c 1..r*coordinate c 1, 1-B.shifted.G t) = 0 := by
    rw [intervalIntegral.integral_of_le hT]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact sub_eq_zero.mpr (le_antisymm (B.shifted.top.symm.trans_le (B.shifted.mono hx.1.le))
      (B.shifted.range _).2)
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ:=volume) 0 (coordinate c 1))
    (hcont.intervalIntegrable (coordinate c 1) (r*coordinate c 1))
  rw [hz, add_zero] at hsum
  rw [hsum]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (hV.trans hT)]
  intro x hx
  dsimp only
  rw [B.G_eq (zero_lt_one.trans_le hr) hx.1]


theorem rate_terminal (ha : 0 ≤ a) (hr : 1 ≤ r) :
    B.rate (r*coordinate c 1) = scaledRate hc h1 r (r*coordinate c 1) := by
  have hT := le_mul_of_one_le_left (endpoint_pos hc h1).le hr
  have htp := (endpoint_pos hc h1).le.trans hT
  have hrp := zero_lt_one.trans_le hr
  unfold rate scaledRate comparisonRate
  rw [max_eq_right htp, setIntegral_eq_zero_of_forall_eq_zero
    (t:=Ioi (r*coordinate c 1)) (fun _ hx => B.N_high ha (hT.trans (le_of_lt hx))),
    setIntegral_eq_zero_of_forall_eq_zero (t:=Ioi (r*coordinate c 1))
      (fun t ht => intensity_hi hc h1 ((le_div_iff₀ hrp).mpr (by rw [mul_comm]; exact le_of_lt ht)))]

theorem rate_deriv (ha : 0 ≤ a) (hr : 1 ≤ r) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => B.rate t-scaledRate hc h1 r t) (-B.error x) x := by
  have hf := tail_deriv (B.N_int ha) B.N_meas hx (B.N_cont hx) r
  have hg := tail_deriv (scaled_int hc h1 hr)
    ((intensity_meas hc h1).comp (measurable_id.div_const r)) hx
    ((intensity_cont hc h1 (div_pos hx (zero_lt_one.trans_le hr))).comp
      (f := fun y : ℝ => y/r) (x := x) (continuousAt_id.div_const r)) r
  rw [error, neg_sub, ← neg_sub_neg]
  exact hf.sub hg

theorem Trajectory.gap {B : Splice hc h1 a r δ} {v : ℝ → ℝ} (hv : B.Trajectory v)
    (hroot : (∫ x in Ioo (0 : ℝ) 1, 1/(c⁻¹-1+x*(1-Real.log x))) = 1)
    (ha : 0 < a) (haV : 4*a ≤ coordinate c 1) (hr : 1 ≤ r)
    (hsmall : (r-1)*coordinate c 1 ≤ a) (hK : scaleConstant c*(r-1) ≤ 1) :
    v 1 - c*((∫ t in (0:ℝ)..coordinate c 1, 1-B.shifted.G t) + r) ≤
      5*a*(scaleConstant c*(r-1))^2 := by
  have hrp := zero_lt_one.trans_le hr
  have hl := hv.zero.ge.trans (hv.inc.monotone zero_le_one)
  have hu := hv.below hroot ha.le hr (right_mem_Icc.mpr zero_le_one)
  rw [continuation_end hc h1 hroot] at hu
  have hi := splice_cost (G:=fun t => (curve hc h1).G (t/r))
    (D:=B.error) (g:=scaledRate hc h1 r) (h:=B.rate) hc.le hl hu hrp
    (rate_continuous (scaled_int hc h1 hr) r).continuousOn
    (rate_continuous (B.N_int ha.le) r).continuousOn
    (fun t _ => hrp.trans_le (rate_lower (fun t => intensity_nn hc h1 (t/r)) r t))
    (fun t _ => rate_lower B.nn r t)
    ((curve hc h1).continuous.comp (continuous_id.div_const r)).continuousOn
    B.error_meas (by rw [zero_div,(curve hc h1).zero]) (B.rate_terminal ha.le hr)
    (scaled_deriv hc h1 hrp) (fun t ht => B.rate_deriv ha.le hr t ht.1)
    ((hv.clock 1).trans (scaled_clock hc h1 hrp hroot).symm)
    (scaled_critical hc h1 hrp) (fun _ _ => (curve hc h1).range _)
    (fun _ hx => (B.error_bound hr hx ha.le).trans hK)
  rw [B.integral_eq hr] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left (B.energy ha haV hr hsmall) hc.le).trans
    (mul_le_of_le_one_left (by positivity) h1.le))

end Splice
end FreeOrder.Lower.HillKertz
