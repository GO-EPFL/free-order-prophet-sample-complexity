import FreeOrder.Upper.ClockDeploy
import FreeOrder.Upper.RowIncome
import FreeOrder.Upper.BottomFarTail

/-! Decomposition of the actual deployed payoff using the true pooled
flow and the realized inspection law. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Main FreeOrder.Upper.Pooling FreeOrder.Upper.Small.Far
open scoped Classical
namespace FreeOrder.Upper.Clock.TimeLaw
variable {n : ℕ} {S : Type} [MeasurableSpace S]
variable {T : Fin n → S → ℝ} {ν : Fin n → Measure S} [∀ i, IsProbabilityMeasure (ν i)]
variable (B : TimeLaw T ν) (P : Instance n) (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
variable (hT : ∀ i, Measurable (T i)) {a b : ℝ} {w : ℝ → ℝ} (hw : Measurable w)

def net (P : Instance n) (w v : ℝ → ℝ) (i : Fin n) (t : ℝ) :=
  paid P i (w t) - tail P (w t) i * v t

def benefit (P : Instance n) (v : ℝ → ℝ) (i : Fin n) (t : ℝ) := excess P i (v t)

lemma benefit_int (v : ℝ → ℝ) (hv : Measurable v)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ v t) (i : Fin n) :
    IntervalIntegrable (benefit P v i) volume 0 1 := by
  have hm : Measurable (fun z : ℝ × ℝ => max (z.2 - v z.1) 0) :=
    (measurable_snd.sub (hv.comp measurable_fst)).max measurable_const
  have hi : Measurable (benefit P v i) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν:=P.law i)).measurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply Integrable.of_bound hi.aestronglyMeasurable (moment P i)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs,benefit,abs_of_nonneg (excess_nonneg _ _ _)]
  have h := hn t (Ioc_subset_Icc_self ht)
  by_cases hI : Integrable id (P.law i)
  · exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => le_max_right _ _) hI
      ((P.nonnegative i).mono fun _ hx => max_le (sub_le_self _ h) hx)
  have hne : ¬ Integrable (fun x => max (x-v t) 0) (P.law i) := by
    intro hf
    apply hI
    refine (hf.add (integrable_const (v t))).mono' aestronglyMeasurable_id ?_
    filter_upwards [P.nonnegative i] with x hx
    simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg hx,Pi.add_apply]
    linarith only [le_max_left (x-v t) 0]
  rw [excess,integral_undef hne]
  exact integral_nonneg_of_ae (P.nonnegative i)

omit [∀ i, IsProbabilityMeasure (ν i)] in
lemma payment_step (ha : 0 ≤ a) (hc : 2*a < 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (htw : w t ∈ Ico (0:ℝ) 1) (v : ℝ → ℝ) (i : Fin n) :
    B.rate P i (a:=a) (w:=w) id t - B.rate P i (a:=a) (w:=w) 1 t * v t =
      (1-B.r i)*B.ρ i t * net (censored P a) w v i t := by
  rw [rate,rate,bill_main P i ha hc ht htw id measurable_id,
    bill_main P i ha hc ht htw 1 measurable_const,integral_indicator_one measurableSet_Ioi,
    net,paid,tail]
  ring

theorem deployed_rows (ha : 0 ≤ a) (hc : 2*a < 1)
    (hwt : ∀ t ∈ Icc (0:ℝ) 1, w t ∈ Ico (0:ℝ) 1) (hb : 0 < b) :
    let Y := censored P a
    let v := curve Y.tailCount b
    let Z := B.run P hP hT a hw
    (placement T hT a w hw).schedule.plan.payoff P (Measure.pi (draw ν)) +
        b * (∫ t in (0:ℝ)..1, alive Z.c Z.d t) =
      v 0 + (1-v 0)*(1-∏ i, (1-Z.c i)) + Z.terminal +
        ∑ i, ∫ t in (0:ℝ)..1, rowIncome Z.c Z.d Z.pay (benefit Y v) v i t := by
  intro Y v Z
  have hY := censored_bounded P a hP
  have hi := tail_supported Y hY
  have hn := Y.tailCount_nonnegative
  have hv := curve_ac hi hn hb
  have hflow := threshold_flow hi hn hb
  have hpos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ v t :=
    hflow.2.2.1.symm.trans_le (hflow.2.1.monotone (sub_nonneg.mpr ht.2))
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt v (-(b + ∑ i, benefit Y v i t)) t := by
    have hh : (∑ i, benefit Y v i t) = ∫ u in Ioi (max 0 (v t)), Y.tailCount u := by
      rw [max_eq_right (hpos t (Ioo_subset_Icc_self ht))]
      exact sum_excess Y hY (hpos t (Ioo_subset_Icc_self ht))
    rw [hh]
    exact curve_deriv hi hn hb t
  have hend : v 1 = 0 := by unfold v curve; rw [sub_self,hflow.2.2.1]
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (i : Fin n) :
      Z.pay i t - Z.d i t * v t = (1-Z.r i)*Z.ρ i t * net Y w v i t :=
    B.payment_step P ha hc (Ioo_subset_Icc_self ht) (hwt t (Ioo_subset_Icc_self ht)) v i
  have hh := benefit_int Y v (curve_meas hi hn hb) hpos
  rw [Z.payoff_bellman (P.integrable_maximum_of_bounded hP) (net Y w v) (benefit Y v)
      b v hv hd hend he,
    correction_rows Z.c Z.r Z.d Z.pay Z.ρ (net Y w v) (benefit Y v) v Z.hd Z.hp hh hv.continuousOn he]

end FreeOrder.Upper.Clock.TimeLaw
end
