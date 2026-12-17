import FreeOrder.Lower.HKSplice
import FreeOrder.Lower.SpliceGap
import FreeOrder.Upper.PoissonGap

/-! The clipped perturbation and pure rescaling as two positive-rate flows.
All comparisons allow the two support endpoints to differ. -/
open Set MeasureTheory Filter FreeOrder.Upper FreeOrder.Upper.Pooling
open scoped Topology
noncomputable section
namespace FreeOrder.Lower.HillKertz
variable {c a r δ : ℝ} {hc : 0 < c} {h1 : c < 1}

theorem intensity_nn (hc : 0 < c) (h1 : c < 1) (t : ℝ) : 0 ≤ intensity hc h1 t :=
  neg_nonneg.mpr (Real.log_nonpos ((curve hc h1).range t).1 ((curve hc h1).range t).2)

theorem intensity_cont (hc : 0 < c) (h1 : c < 1) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (intensity hc h1) t :=
  ((curve hc h1).continuous.continuousAt.log (G_positive hc h1 ht).ne').neg

theorem intensity_meas (hc : 0 < c) (h1 : c < 1) : Measurable (intensity hc h1) :=
  (curve hc h1).continuous.measurable.log.neg

theorem intensity_hi (hc : 0 < c) (h1 : c < 1) {t : ℝ} (ht : coordinate c 1 ≤ t) :
    intensity hc h1 t = 0 := by simp [intensity, at_top hc h1 ht]

theorem intensity_int (hc : 0 < c) (h1 : c < 1) : IntegrableOn (intensity hc h1) (Ioi 0) := by
  simpa using log_moment hc h1 1 one_ne_zero

theorem tail_deriv {N : ℝ → ℝ} (hi : IntegrableOn N (Ioi 0)) (hm : Measurable N)
    {t : ℝ} (ht : 0 < t) (hcont : ContinuousAt N t) (b : ℝ) :
    HasDerivAt (comparisonRate N b) (-N t) t := by
  have hv : IntervalIntegrable N volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (hi.mono_set Ioc_subset_Ioi_self)
  have hd := (intervalIntegral.integral_hasDerivAt_right hv
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hcont).const_sub (b+∫ y in Ioi 0, N y)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  change b + (∫ y in Ioi (max 0 x), N y) = _
  rw [max_eq_right (le_of_lt hx),← intervalIntegral.integral_Ioi_sub_Ioi hi (le_of_lt hx)]
  ring

theorem tail_truncate {N : ℝ → ℝ} {T x : ℝ} (hzero : ∀ y ≥ T, N y = 0) (hx : x ≤ T) :
    (∫ t in Ioi x, N t) = ∫ t in x..T, N t := by
  rw [intervalIntegral.integral_of_le hx, ← Ioc_union_Ioi_eq_Ioi hx,
      integral_union_eq_left_of_forall measurableSet_Ioi (fun t ht => hzero t (le_of_lt ht))]

theorem scaled_rate (hc : 0 < c) (h1 : c < 1) (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    comparisonRate (fun t => intensity hc h1 (t/r)) r x = r * generator hc h1 (x/r) := by
  rw [comparisonRate, max_eq_right hx, generator_tail hc h1 (div_nonneg hx hr.le)]
  have hz (t : ℝ) (ht : r*coordinate c 1 ≤ t) : intensity hc h1 (t/r) = 0 :=
    intensity_hi hc h1 ((le_div_iff₀ hr).mpr (by rwa [mul_comm]))
  rcases le_total x (r*coordinate c 1) with h|h
  · rw [tail_truncate hz h,intervalIntegral.integral_comp_div (intensity hc h1) hr.ne',
      mul_div_cancel_left₀ _ hr.ne',smul_eq_mul,
      tail_truncate (fun t ht => intensity_hi hc h1 ht)
        (show x/r ≤ coordinate c 1 from (div_le_iff₀ hr).mpr (by rwa [mul_comm]))]
    ring
  have h' : coordinate c 1 ≤ x/r := (le_div_iff₀ hr).mpr (by rwa [mul_comm])
  rw [setIntegral_eq_zero_of_forall_eq_zero (t := Ioi x) (fun t ht => hz _ (h.trans (le_of_lt ht))),
    setIntegral_eq_zero_of_forall_eq_zero (t := Ioi (x/r))
      (fun t ht => intensity_hi hc h1 (h'.trans (le_of_lt ht)))]
  ring

theorem scaled_int (hc : 0 < c) (h1 : c < 1) (hr : 1 ≤ r) :
    IntegrableOn (fun t => intensity hc h1 (t/r)) (Ioi 0) := by
  have hT := mul_pos (zero_lt_one.trans_le hr) (endpoint_pos hc h1)
  rw [← Ioc_union_Ioi_eq_Ioi hT.le, integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun x => intensity hc h1 x + scaleConstant c * (r-1))
        (Ioc 0 (r*coordinate c 1)) :=
      ((intensity_int hc h1).mono_set Ioc_subset_Ioi_self).add (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    refine hi.mono' ((intensity_meas hc h1).comp (measurable_id.div_const r)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ:=volume)
      (measurableSet_Ioc (a:=(0:ℝ)) (b:=r*coordinate c 1))] with t ht
    change ‖intensity hc h1 (t/r)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (intensity_nn hc h1 _)]
    exact sub_le_iff_le_add'.mp (scaled_increment hc h1 hr ht.1 ht.2).2
  · apply integrableOn_zero.congr_fun _ measurableSet_Ioi
    intro t ht
    exact (intensity_hi hc h1 ((le_div_iff₀ (zero_lt_one.trans_le hr)).mpr
      (by rw [mul_comm]; exact le_of_lt ht))).symm

namespace Splice
variable (B : Splice hc h1 a r δ)

def N (x : ℝ) := intensity hc h1 x + B.s x

theorem nn (x : ℝ) : 0 ≤ B.N x := add_nonneg (intensity_nn hc h1 _) (B.range x).1

theorem N_high {x : ℝ} (ha : 0 ≤ a) (hx : coordinate c 1 ≤ x) : B.N x = 0 := by
  rw [N,intensity_hi hc h1 hx,B.right x ((sub_le_self _ ha).trans hx),zero_add]

theorem N_cont {x : ℝ} (hx : 0 < x) : ContinuousAt B.N x :=
  (intensity_cont hc h1 hx).add B.cont.continuousAt

theorem N_meas : Measurable B.N := (intensity_meas hc h1).add B.cont.measurable

theorem N_int (ha : 0 ≤ a) : IntegrableOn B.N (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (endpoint_pos hc h1).le,integrableOn_union]
  refine ⟨((intensity_int hc h1).mono_set Ioc_subset_Ioi_self).add B.cont.integrableOn_Ioc,?_⟩
  apply integrableOn_zero.congr_fun _ measurableSet_Ioi
  exact fun _ hx => (B.N_high ha (le_of_lt hx)).symm

def error (x : ℝ) := B.N x - intensity hc h1 (x/r)

theorem error_meas : Measurable B.error :=
  B.N_meas.sub ((intensity_meas hc h1).comp (measurable_id.div_const r))

theorem error_bound (hr : 1 ≤ r) {x : ℝ} (hx : x ∈ Icc 0 (r*coordinate c 1))
    (ha : 0 ≤ a) : |B.error x| ≤ scaleConstant c*(r-1) := by
  have hnn := mul_nonneg (scaleConstant_pos hc h1).le (sub_nonneg.mpr hr)
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,error,N,B.left _ ha,zero_div,add_zero,sub_self,abs_zero]
    exact hnn
  have hh := B.error_range hr h hx.2
  unfold increment at hh
  unfold error N
  exact abs_le.mpr ⟨by linarith only [hh.1], by linarith only [hh.2,hnn]⟩

theorem error_mid (x : ℝ) (hx : x ∈ Icc (2*a) (coordinate c 1 - 2*a)) :
    B.error x = 0 := by rw [error,N,B.interior x hx,increment]; ring

theorem energy (ha : 0 < a) (haV : 4*a ≤ coordinate c 1) (hr : 1 ≤ r)
    (hsmall : (r-1)*coordinate c 1 ≤ a) :
    (∫ x in (0:ℝ)..r*coordinate c 1, B.error x ^ 2) ≤ 5*a*(scaleConstant c*(r-1))^2 := by
  have hrV := le_mul_of_one_le_left (endpoint_pos hc h1).le hr
  have h := endpoint_energy (show 0 ≤ 2*a by linarith)
    (show 2*a ≤ coordinate c 1 - 2*a by linarith)
    (show coordinate c 1 - 2*a ≤ r*coordinate c 1 by linarith)
    B.error_meas (fun _ hx => B.error_bound hr hx ha.le) B.error_mid
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end Splice
end FreeOrder.Lower.HillKertz
