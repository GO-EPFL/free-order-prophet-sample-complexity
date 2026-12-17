import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cancellation of the cost of restoring common endpoints

The argument is stated on a compact interval. The original logarithmic
tails may diverge at zero. Their difference need only be bounded and measurable.
-/
noncomputable section
open Set MeasureTheory
namespace FreeOrder.Lower

/-- A supporting line for reciprocal speed, including signed displacements. -/
theorem reciprocal_support {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1/x - 1/y ≤ (y-x)/x^2 := by
  field_simp
  nlinarith [sq_nonneg (x-y)]

/-- The time normalization of two positive generators controls the
displacement of the terminal threshold by a linear functional of their
difference. In this form the comparison endpoint lies below the reference. -/
theorem terminal_linear_bound {g h : ℝ → ℝ} {W T b : ℝ}
    (hW : 0 ≤ W) (hWT : W ≤ T) (hb : 0 < b)
    (hgc : ContinuousOn g (Icc 0 T)) (hhc : ContinuousOn h (Icc 0 T))
    (hgp : ∀ t ∈ Icc 0 T, 0 < g t) (hhp : ∀ t ∈ Icc 0 T, b ≤ h t)
    (hclock : (∫ x in (0:ℝ)..W, 1/h x) = ∫ x in (0:ℝ)..T, 1/g x) :
    W - T ≤ ∫ x in (0:ℝ)..T, (h x-g x) * (b/g x^2) := by
  have hT := hW.trans hWT
  have hpos (t) (ht : t ∈ Icc 0 T) := hb.trans_le (hhp t ht)
  have hci : ContinuousOn (fun x => 1/h x) (Icc 0 T) :=
    continuousOn_const.div hhc (fun t ht => (hpos t ht).ne')
  have hgi : ContinuousOn (fun x => 1/g x) (Icc 0 T) :=
    continuousOn_const.div hgc (fun t ht => (hgp t ht).ne')
  have hdi : ContinuousOn (fun x => (h x-g x)*(b/g x^2)) (Icc 0 T) :=
    (hhc.sub hgc).mul (continuousOn_const.div (hgc.pow 2)
      (fun t ht => (pow_pos (hgp t ht) 2).ne'))
  have h₁ : IntervalIntegrable (fun x => 1/h x) volume 0 W :=
    ContinuousOn.intervalIntegrable_of_Icc hW (hci.mono (Icc_subset_Icc_right hWT))
  have h₂ : IntervalIntegrable (fun x => 1/h x) volume W T :=
    ContinuousOn.intervalIntegrable_of_Icc hWT (hci.mono (Icc_subset_Icc_left hW))
  have h₃ : (∫ x in W..T, 1/h x) ≤ (T-W)*(1/b) := by
    have hmono := intervalIntegral.integral_mono_on hWT h₂
      (intervalIntegrable_const (c := 1/b))
      (fun t ht => one_div_le_one_div_of_le hb (hhp t ⟨hW.trans ht.1,ht.2⟩))
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have h₄ := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  have h₅ : W-T ≤ b*((∫ x in (0:ℝ)..T, 1/g x) - (∫ x in (0:ℝ)..T, 1/h x)) := by
    have hbb := mul_le_mul_of_nonneg_left h₃ hb.le
    rw [show b*((T-W)*(1/b)) = T-W by field_simp] at hbb
    rw [← hclock, ← h₄]
    linarith only [hbb]
  apply h₅.trans
  have hgi' : IntervalIntegrable (fun x => 1/g x) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT hgi
  have hci' : IntervalIntegrable (fun x => 1/h x) volume 0 T := h₁.trans h₂
  rw [← intervalIntegral.integral_sub hgi' hci', ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hT ((hgi'.sub hci').const_mul b)
    (ContinuousOn.intervalIntegrable_of_Icc hT hdi)
  intro t ht
  have he := mul_le_mul_of_nonneg_left (reciprocal_support (hgp t ht) (hpos t ht)) hb.le
  exact he.trans_eq (by ring)

/-- Integration by parts identifies the linear functional with the first
variation of the maximum law. No differentiability is required at zero. -/
theorem weighted_derivative_cancellation {G g h D : ℝ → ℝ} {C b T : ℝ}
    (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T)) (hh : ContinuousOn h (Icc 0 T))
    (hgp : ∀ x ∈ Icc 0 T, 0 < g x)
    (hG : ContinuousOn G (Icc 0 T)) (hD : IntervalIntegrable D volume 0 T)
    (hzero : G 0 = 0) (hend : h T = g T)
    (hderG : ∀ x ∈ Ioo 0 T, HasDerivAt (fun t => C * G t) (b / g x^2) x)
    (hderD : ∀ x ∈ Ioo 0 T, HasDerivAt (fun t => h t - g t) (-D x) x) :
    (∫ x in (0:ℝ)..T, (h x - g x)*(b/g x^2)) =
      C * ∫ x in (0:ℝ)..T, G x * D x := by
  have huc : ContinuousOn (fun t => h t-g t) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact hh.sub hg
  have hvc : ContinuousOn (fun t => C * G t) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact continuousOn_const.mul hG
  have hui : IntervalIntegrable (fun x => -D x) volume 0 T :=
    hD.neg
  have hvi : IntervalIntegrable (fun x => b/g x^2) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT (continuousOn_const.div (hg.pow 2)
      (fun t ht => (pow_pos (hgp t ht) 2).ne'))
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    huc hvc (by simpa only [min_eq_left hT, max_eq_right hT] using hderD)
    (by simpa only [min_eq_left hT, max_eq_right hT] using hderG) hui hvi
  rw [hparts, hzero, hend, sub_self, zero_mul, mul_zero, mul_zero, sub_zero,
    zero_sub, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- Bounded measurable errors suffice, including at an endpoint where the
logarithmic tails are both infinite and their real representatives are zero. -/
theorem bounded_interval {f : ℝ → ℝ} {l r b : ℝ} (hlr : l ≤ r) (hm : Measurable f)
    (hu : ∀ x ∈ Icc l r, |f x| ≤ b) : IntervalIntegrable f volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlr]
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc l r)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  apply Integrable.of_bound hm.aestronglyMeasurable b
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=l) (b:=r))] with t ht
  rw [Real.norm_eq_abs]
  exact hu t (Ioc_subset_Icc_self ht)

/-- Exact quadratic remainder after canceling the first-order terms.
The weighted second moment of the tail perturbation can be localized to
the two narrow endpoint intervals in the construction. -/
theorem splice_cost {G g h D : ℝ → ℝ} {C b T W : ℝ}
    (hC : 0 ≤ C) (hW : 0 ≤ W) (hWT : W ≤ T) (hb : 0 < b)
    (hg : ContinuousOn g (Icc 0 T)) (hh : ContinuousOn h (Icc 0 T))
    (hgp : ∀ x ∈ Icc 0 T, 0 < g x) (hhp : ∀ t ∈ Icc 0 T, b ≤ h t)
    (hG : ContinuousOn G (Icc 0 T)) (hD : Measurable D)
    (hzero : G 0 = 0) (hend : h T = g T)
    (hderG : ∀ x ∈ Ioo 0 T, HasDerivAt (fun t => C * G t) (b / g x^2) x)
    (hderD : ∀ x ∈ Ioo 0 T, HasDerivAt (fun t => h t - g t) (-D x) x)
    (hclock : (∫ x in (0:ℝ)..W, 1/h x) = ∫ x in (0:ℝ)..T, 1/g x)
    (hcrit : T = C*((∫ x in (0:ℝ)..T, 1-G x) + b))
    (hGn : ∀ x ∈ Icc 0 T, G x ∈ Icc (0:ℝ) 1)
    (hsmall : ∀ x ∈ Icc 0 T, |D x| ≤ 1) :
    W - C*((∫ x in (0:ℝ)..T, 1-G x*Real.exp (-(D x))) + b) ≤
      C * ∫ x in (0:ℝ)..T, D x^2 := by
  have hT := hW.trans hWT
  have hlin := terminal_linear_bound hW hWT hb hg hh hgp hhp hclock
  have hiD := bounded_interval hT hD hsmall
  rw [weighted_derivative_cancellation hT hg hh hgp hG hiD hzero hend hderG hderD] at hlin
  have hi : IntervalIntegrable (fun x => 1-G x) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT (continuousOn_const.sub hG)
  have he : IntervalIntegrable (fun x => Real.exp (-(D x))) volume 0 T := by
    apply bounded_interval hT (Real.continuous_exp.measurable.comp hD.neg) (b:=Real.exp 1)
    intro x hx
    change |Real.exp (-(D x))| ≤ Real.exp 1
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hsmall _ hx))
  have hj : IntervalIntegrable (fun x => 1-G x*Real.exp (-(D x))) volume 0 T := by
    have hh : ContinuousOn G (uIcc 0 T) := by rw [uIcc_of_le hT]; exact hG
    exact intervalIntegrable_const.sub (he.continuousOn_mul hh)
  have hk : IntervalIntegrable (fun x => G x * D x) volume 0 T := by
    apply hiD.continuousOn_mul
    rwa [uIcc_of_le hT]
  have hq : IntervalIntegrable (fun x => D x^2) volume 0 T := by
    refine bounded_interval hT (hD.pow_const 2) (b:=1) ?_
    intro x hx
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hsmall x hx)
  have hbound (x : ℝ) (hx : x ∈ Icc 0 T) :
      G x * D x - ((1-G x*Real.exp (-(D x))) - (1-G x)) ≤ D x ^ 2 := by
    have hex := Real.abs_exp_sub_one_sub_id_le
      (x := -D x) (by rw [abs_neg]; exact hsmall x hx)
    have hupper := (abs_le.mp hex).2
    have ha := mul_le_mul_of_nonneg_left hupper (hGn x hx).1
    have hb' := mul_le_mul_of_nonneg_right (hGn x hx).2 (sq_nonneg (D x))
    nlinarith only [ha,hb']
  have hrem := intervalIntegral.integral_mono_on hT (hk.sub (hj.sub hi)) hq hbound
  rw [intervalIntegral.integral_sub hk (hj.sub hi),
    intervalIntegral.integral_sub hj hi] at hrem
  linarith only [hlin,hcrit,mul_le_mul_of_nonneg_left hrem hC]

/-- Localizing an L² loss to the two endpoint intervals. -/
theorem endpoint_energy {D : ℝ → ℝ} {T l r δ : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ T) (hc : Measurable D)
    (hbound : ∀ x ∈ Icc 0 T, |D x| ≤ δ)
    (hmid : ∀ x ∈ Icc l r, D x = 0) :
    (∫ x in (0:ℝ)..T, D x ^ 2) ≤ (l+(T-r))*δ^2 := by
  have hseg (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      IntervalIntegrable (fun x => D x ^ 2) volume a b ∧
        (∫ x in a..b, D x ^ 2) ≤ (b-a)*δ^2 := by
    have hi : IntervalIntegrable (fun x => D x ^ 2) volume a b :=
      bounded_interval hab (hc.pow_const 2) (b:=δ^2) (fun x hx => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbound x (Icc_subset_Icc ha hb hx)) 2)
    refine ⟨hi, ?_⟩
    have hp (x : ℝ) (hx : x ∈ Icc a b) : D x ^ 2 ≤ δ^2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hbound x (Icc_subset_Icc ha hb hx)) 2
      rwa [sq_abs] at hh
    have hh := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hp
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh
  obtain ⟨h1,h1'⟩ := hseg 0 l le_rfl hl (hlr.trans hr)
  obtain ⟨h2,_⟩ := hseg l r hl hlr hr
  obtain ⟨h3,h3'⟩ := hseg r T (hl.trans hlr) hr le_rfl
  have hz : (∫ x in l..r, D x ^ 2) = 0 := by
    have heq : (∫ x in l..r, D x ^ 2) = ∫ _ in l..r, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hlr]
      intro x hx
      simp [hmid x hx]
    simpa using heq
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2, hz]
  linarith only [h1', h3']

end FreeOrder.Lower
