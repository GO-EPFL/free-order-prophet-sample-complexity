import FreeOrder.Lower.HKRates

/-! Uniform closeness of the spliced continuation to exact rescaling.
The error is integrated only over the two collars. -/
open Set MeasureTheory Filter FreeOrder.Upper FreeOrder.Upper.Pooling
noncomputable section
namespace FreeOrder.Lower.HillKertz
variable {c a r δ : ℝ} {hc : 0 < c} {h1 : c < 1}

theorem endpoint_mass {D : ℝ → ℝ} {T l u K : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (hu : u ≤ T) (hm : Measurable D) (hb : ∀ x ∈ Icc 0 T, |D x| ≤ K)
    (hmid : ∀ x ∈ Icc l u, D x = 0) :
    (∫ t in (0:ℝ)..T, |D t|) ≤ (l+(T-u))*K := by
  have seg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
      IntervalIntegrable (fun t => |D t|) volume x y ∧
      (∫ t in x..y, |D t|) ≤ (y-x)*K := by
    have hi := (bounded_interval hxy hm (fun t ht => hb t (Icc_subset_Icc hx hy ht))).abs
    refine ⟨hi,?_⟩
    have hh := intervalIntegral.integral_mono_on hxy hi intervalIntegrable_const
      (fun t ht => hb t (Icc_subset_Icc hx hy ht))
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh
  obtain ⟨hi,hi'⟩ := seg 0 l le_rfl hl (hlu.trans hu)
  obtain ⟨hj,_⟩ := seg l u hl hlu hu
  obtain ⟨hk,hk'⟩ := seg u T (hl.trans hlu) hu le_rfl
  have hz : (∫ t in l..u, |D t|) = 0 := by
    rw [intervalIntegral.integral_of_le hlu]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      simp [hmid t (Ioc_subset_Icc_self ht)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.trans hj) hk,
    ← intervalIntegral.integral_add_adjacent_intervals hi hj,hz]
  linarith only [hi',hk']

namespace Splice
variable (B : Splice hc h1 a r δ)

def rate := comparisonRate B.N r

theorem rate_le (ha : 0 ≤ a) (hr : 1 ≤ r) (x : ℝ) :
    B.rate x ≤ comparisonRate (fun t => intensity hc h1 (t/r)) r x := by
  have hpos := le_max_left (0:ℝ) x
  unfold rate comparisonRate
  apply add_le_add le_rfl
  apply integral_mono_ae ((B.N_int ha).mono_set (Ioi_subset_Ioi hpos))
    ((scaled_int hc h1 hr).mono_set (Ioi_subset_Ioi hpos))
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=max 0 x))] with t ht
  have h := B.upper t (hpos.trans_lt ht)
  unfold increment at h
  exact le_sub_iff_add_le'.mp h

theorem rate_error (ha : 0 < a) (haV : 4*a ≤ coordinate c 1) (hr : 1 ≤ r)
    (hsmall : (r-1)*coordinate c 1 ≤ a) (x : ℝ) :
    |B.rate x - comparisonRate (fun t => intensity hc h1 (t/r)) r x| ≤
      5*a*(scaleConstant c*(r-1)) := by
  have hpos := le_max_left (0:ℝ) x
  have hN := B.N_int ha.le
  have hM := scaled_int hc h1 hr
  unfold rate comparisonRate
  rw [add_sub_add_left_eq_sub, ← integral_sub (hN.mono_set (Ioi_subset_Ioi hpos))
    (hM.mono_set (Ioi_subset_Ioi hpos))]
  have hV := (endpoint_pos hc h1).le
  have hT := le_mul_of_one_le_left hV hr
  have hzero (t : ℝ) (ht : r*coordinate c 1 ≤ t) : |B.error t| = 0 := by
    rw [error,B.N_high ha.le (hT.trans ht),intensity_hi hc h1
      ((le_div_iff₀ (zero_lt_one.trans_le hr)).mpr (by rwa [mul_comm])),sub_zero,abs_zero]
  have hmass := endpoint_mass (show 0 ≤ 2*a by linarith)
    (show 2*a ≤ coordinate c 1 - 2*a by linarith)
    (show coordinate c 1 - 2*a ≤ r*coordinate c 1 by linarith)
    B.error_meas (fun _ hx => B.error_bound hr hx ha.le) B.error_mid
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ t in Ioi 0, |B.error t| :=
      setIntegral_mono_set (hN.sub hM).abs (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
        (Filter.Eventually.of_forall fun _ ht => hpos.trans_lt ht)
    _ ≤ _ := by
      rw [tail_truncate hzero (hV.trans hT)]
      exact hmass.trans (mul_le_mul_of_nonneg_right (by linarith only [hsmall])
        (mul_nonneg (scaleConstant_pos hc h1).le (sub_nonneg.mpr hr)))

structure Trajectory (B : Splice hc h1 a r δ) (v : ℝ → ℝ) : Prop where
  cont : Continuous v
  inc : StrictMono v
  zero : v 0 = 0
  clock : ∀ t, elapsedTime B.rate (v t) = t
  deriv : ∀ t, HasDerivAt v (B.rate (v t)) t

theorem flow_exists (ha : 0 ≤ a) (hr : 1 ≤ r) : ∃ v, B.Trajectory v := by
  obtain ⟨v,hc',hi,hz,he,hd⟩ := global_flow (rate_continuous (B.N_int ha) r)
    (fun x => (zero_lt_one.trans_le hr).trans_le (rate_lower B.nn r x))
    (rate_upper (B.N_int ha) B.nn r)
  exact ⟨v,hc',hi,hz,he,hd⟩

variable {B} {v : ℝ → ℝ} (hv : B.Trajectory v)
variable (hroot : (∫ x in Ioo (0 : ℝ) 1, 1/(c⁻¹-1+x*(1-Real.log x))) = 1)

include hroot in
theorem scaled_trajectory (hr : 1 ≤ r) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => r * continuation hc h1 u)
      (comparisonRate (fun x => intensity hc h1 (x/r)) r (r * continuation hc h1 t)) t := by
  have hrp := zero_lt_one.trans_le hr
  rw [scaled_rate hc h1 hrp (mul_nonneg hrp.le (continuation_mem hc h1 t).1),
    mul_div_cancel_left₀ _ hrp.ne']
  exact (continuation_deriv hc h1 hroot ht).const_mul r

include hv hroot in
theorem Trajectory.below (ha : 0 ≤ a) (hr : 1 ≤ r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    v t ≤ r * continuation hc h1 t := by
  have h := path_le (D:=0) le_rfl hv.cont.continuousOn
    (continuous_const.mul (continuation_continuous hc h1)).continuousOn
    (by simp [hv.zero,continuation_zero hc h1]) (fun x _ => hv.deriv x)
    (scaled_trajectory (hc:=hc) (h1:=h1) hroot hr)
    (rate_antitone (B.N_int ha) B.nn r) (fun x => sub_nonpos.mpr (B.rate_le ha hr x)) ht
  rwa [zero_mul,sub_nonpos] at h

include hv hroot in
theorem Trajectory.close (ha : 0 < a) (haV : 4*a ≤ coordinate c 1) (hr : 1 ≤ r)
    (hsmall : (r-1)*coordinate c 1 ≤ a) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |v t - r * continuation hc h1 t| ≤ 5*a*(scaleConstant c*(r-1)) := by
  have hnn := mul_nonneg (show 0 ≤ 5*a by positivity)
    (mul_nonneg (scaleConstant_pos hc h1).le (sub_nonneg.mpr hr))
  have h := path_stability hnn hv.cont.continuousOn
    (continuous_const.mul (continuation_continuous hc h1)).continuousOn
    (by simp [hv.zero,continuation_zero hc h1]) (fun x _ => hv.deriv x)
    (scaled_trajectory (hc:=hc) (h1:=h1) hroot hr)
    (rate_antitone (B.N_int ha.le) B.nn r)
    (rate_antitone (scaled_int hc h1 hr) (fun _ => intensity_nn hc h1 _) r)
    (B.rate_error ha haV hr hsmall) ht
  exact h.trans (mul_le_of_le_one_right hnn ht.2)

end Splice
end FreeOrder.Lower.HillKertz
