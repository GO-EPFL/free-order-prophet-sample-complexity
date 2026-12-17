import FreeOrder.Upper.CensorContinuity

/-! The post-censor objective crosses the root equation because censoring
can only lower the stopping value, while the change in Poisson maximum
is bounded by the probability of a small maximum. -/
noncomputable section
open MeasureTheory Set Filter FreeOrder.Statistics
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.Selector
variable {N M : ℝ → ℝ} {b a l r A : ℝ} {Ω : Type*} [MeasurableSpace Ω]

theorem threshold_mono (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hM : IntegrableOn M (Ioi 0)) (hm : ∀ t, 0 ≤ M t)
    (hle : ∀ t > 0, N t ≤ M t) (hb : 0 < b) :
    threshold N b 1 ≤ threshold M b 1 := by
  obtain ⟨hv,_,h0,_,hd⟩ := threshold_flow hN hn hb
  obtain ⟨hv',_,h0',_,hd'⟩ := threshold_flow hM hm hb
  have hg (z : ℝ) : comparisonRate N b z - comparisonRate M b z ≤ 0 := by
    have hs := Ioi_subset_Ioi (le_max_left (0:ℝ) z)
    apply sub_nonpos.mpr
    exact add_le_add le_rfl (setIntegral_mono_on (hN.mono_set hs) (hM.mono_set hs)
      measurableSet_Ioi (fun t ht => hle t (hs ht)))
  have h := path_le (le_refl (0:ℝ)) hv.continuousOn hv'.continuousOn (h0.trans h0'.symm).le
    (fun u _ => hd u) (fun u _ => hd' u)
    (rate_antitone hN hn b) hg (right_mem_Icc.mpr zero_le_one)
  simpa only [zero_mul,sub_nonpos] using h

theorem censor_unchanged (N : ℝ → ℝ) (ha : 0 ≤ a) {x : ℝ} (hx : 2*a ≤ x) :
    censor N a x = N x := by
  unfold censor
  calc
    _ = ∫ _ : ℝ, N x ∂cutoffLaw := by
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ u ∂cutoffLaw, u ∈ Ioc (1:ℝ) 2 from
        ae_restrict_mem measurableSet_Ioc] with u hu
      rw [max_eq_left ((mul_le_mul_of_nonneg_right hu.2 ha).trans hx)]
    _ = _ := by simp

theorem censor_identity (N : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    censor N 0 x = N x := censor_unchanged N le_rfl (by simpa)

theorem poisson_censor_price (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (ha : 0 ≤ a) :
    poissonValue N - poissonValue (censor N a) ≤ 2*a * Real.exp (-N (2*a)) := by
  have h₁ := max_integrable hN hn hm.measurable
  have h₂ := max_integrable (censor_integrable hN hn hm a) (censor_nonneg hn a)
    (censor_antitone hn hm a).measurable
  let s := Ioc 0 (2*a)
  let G := Real.exp (-N (2*a))
  have h2 : 0 ≤ 2*a := by positivity
  have hi : IntegrableOn (s.indicator (fun _ => G)) (Ioi 0) :=
    ((integrableOn_const (s:=s) (μ:=volume) (C:=G) (by unfold s; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Ioc).integrableOn
  have he : (∫ t in Ioi 0, s.indicator (fun _ => G) t) = 2*a*G := by
    unfold s
    rw [integral_indicator_const _ measurableSet_Ioc,measureReal_restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self,Real.volume_real_Ioc,sub_zero,max_eq_left h2,smul_eq_mul]
  rw [poissonValue,poissonValue,← integral_sub h₁ h₂]
  refine le_trans ?_ he.le
  apply setIntegral_mono_on (h₁.sub h₂) hi measurableSet_Ioi
  intro t ht
  simp only [Pi.sub_apply,sub_sub_sub_cancel_left]
  rcases le_or_gt t (2*a) with h|h
  · rw [indicator_of_mem (show t ∈ s from ⟨ht,h⟩)]
    have hbound := censor_antitone hn hm a h
    rw [censor_unchanged N ha le_rfl] at hbound
    exact (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (neg_le_neg hbound))
  · rw [indicator_of_notMem (show t ∉ s from fun h' => (not_le.mpr h) h'.2),
      censor_unchanged N ha h.le,sub_self]

theorem censor_zero_minimum (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (hl : 0 < l) (hlr : l ≤ r) :
    minimized (censor N 0) l r = minimized N l r := by
  have hu := minimum_transfer (censor_integrable hN hn hm 0) (censor_nonneg hn 0)
    (censor_antitone hn hm 0).measurable hN hn hm.measurable hl hlr
  have hh : tailDistance (censor N 0) N = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp [censor_identity N (show 0 ≤ t from le_of_lt ht)]
  rw [hh,mul_zero,abs_nonpos_iff,sub_eq_zero] at hu
  exact hu

def cutoffCost (l : ℝ) := 32 * (1+2/l)

theorem minimized_censor_price (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (hl : 0 < l) (hlr : l ≤ r) (ha : 0 ≤ a) :
    minimized (censor N a) l r ≤ minimized N l r +
      cutoffCost l * a * (a + Real.sqrt (minimized N l r)) := by
  obtain ⟨hmem,heq,_,_⟩ := minimizing_rate hN hn hl hlr
  have hb := hl.trans_le hmem.1
  have hI := censor_integrable hN hn hm a
  have hpos := censor_nonneg hn a
  have hval := (minimizing_rate hI hpos hl hlr).2.2.1 _ hmem
  have ht := threshold_mono hI hpos hN hn (fun t _ => censor_dom hn hm a t) hb
  have he := (threshold_flow hN hn hb).2.2.2.1 1
  have hc := low_cdf hN hn hm hb he (show 0 ≤ 2*a by positivity)
  change Real.exp (-N (2*a)) ≤ 8*(1+2/optimalRate N l r) *
    (2*a+Real.sqrt (objective N (optimalRate N l r))) at hc
  rw [heq] at hc
  have hb' := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hl hmem.1
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hb') (by norm_num : (0:ℝ) ≤ 8))
    (by positivity : 0 ≤ 2*a+Real.sqrt (minimized N l r))
  have hh := (poisson_censor_price hN hn hm ha).trans
    (mul_le_mul_of_nonneg_left (hc.trans hi) (by positivity))
  have hp : Cert.IID.Scalar.fraction ≤ 1 := by linarith only [Cert.IID.Scalar.fractionBounds.2]
  have hu := (mul_le_mul_of_nonneg_left hh fraction_pos.le).trans
    (mul_le_of_le_one_left (by positivity) hp)
  have hv := mul_nonneg (by positivity : 0 ≤ (1+2/l)*a) (Real.sqrt_nonneg (minimized N l r))
  unfold objective surplus at heq hval
  unfold cutoffCost
  linarith only [heq,hval,ht,hu,hv]

end FreeOrder.Upper.Pooling
end
