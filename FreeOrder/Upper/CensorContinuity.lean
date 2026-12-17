import FreeOrder.Upper.PilotFlow

/-! Continuous variation of the minimized surplus with the cutoff,
including cutoffs at atoms. A nonnegative integrable tail is sufficient. -/
noncomputable section
open MeasureTheory Set Filter FreeOrder.Statistics
open scoped Topology
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.Selector
variable {N M : ℝ → ℝ} {b a x l r : ℝ} {Ω : Type*} [MeasurableSpace Ω]

def tailDistance (N M : ℝ → ℝ) := ∫ x in Ioi 0, |N x - M x|

theorem threshold_transfer (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hM : IntegrableOn M (Ioi 0)) (hm : ∀ u, 0 ≤ M u) (hb : 0 < b) :
    |threshold N b 1 - threshold M b 1| ≤ tailDistance N M := by
  obtain ⟨hv,_,h0,_,hd⟩ := threshold_flow hN hn hb
  obtain ⟨hv',_,h0',_,hd'⟩ := threshold_flow hM hm hb
  have hg (z : ℝ) : |comparisonRate N b z - comparisonRate M b z| ≤ tailDistance N M := by
    have hs := Ioi_subset_Ioi (le_max_left (0:ℝ) z)
    rw [comparisonRate,comparisonRate,add_sub_add_left_eq_sub,
      ← integral_sub (hN.mono_set hs) (hM.mono_set hs)]
    exact abs_integral_le_integral_abs.trans (setIntegral_mono_set (hN.sub hM).abs
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hs h))
  have h := path_stability (integral_nonneg fun _ => abs_nonneg _) hv.continuousOn
    hv'.continuousOn (h0.trans h0'.symm) (fun u _ => hd u) (fun u _ => hd' u)
    (rate_antitone hN hn b) (rate_antitone hM hm b) hg (right_mem_Icc.mpr zero_le_one)
  rwa [mul_one] at h

theorem poisson_transfer (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u) (hNm : Measurable N)
    (hM : IntegrableOn M (Ioi 0)) (hm : ∀ u, 0 ≤ M u) (hMm : Measurable M) :
    |poissonValue N - poissonValue M| ≤ tailDistance N M := by
  rw [poissonValue,poissonValue,← integral_sub (max_integrable hN hn hNm)
    (max_integrable hM hm hMm),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hN.sub hM).abs
  filter_upwards with x
  simp only [Pi.sub_apply,Real.norm_eq_abs,sub_sub_sub_cancel_left,abs_sub_comm (Real.exp (-M x))]
  exact FreeOrder.Lower.exp_neg_lipschitz (hn x) (hm x)

theorem objective_transfer (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u) (hNm : Measurable N)
    (hM : IntegrableOn M (Ioi 0)) (hm : ∀ u, 0 ≤ M u) (hMm : Measurable M) (hb : 0 < b) :
    |objective N b - objective M b| ≤ (1+Cert.IID.Scalar.fraction)*tailDistance N M := by
  have h := threshold_transfer hN hn hM hm hb
  have h' := poisson_transfer hN hn hNm hM hm hMm
  unfold objective surplus
  rw [show threshold N b 1 - Cert.IID.Scalar.fraction * (poissonValue N + b) -
      (threshold M b 1 - Cert.IID.Scalar.fraction * (poissonValue M + b)) =
      (threshold N b 1 - threshold M b 1) -
        Cert.IID.Scalar.fraction * (poissonValue N - poissonValue M) by ring,
      add_mul,one_mul]
  exact (abs_sub _ _).trans (add_le_add h (by
    rw [abs_mul,abs_of_pos fraction_pos]
    exact mul_le_mul_of_nonneg_left h' fraction_pos.le))

theorem minimum_transfer (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u) (hNm : Measurable N)
    (hM : IntegrableOn M (Ioi 0)) (hm : ∀ u, 0 ≤ M u) (hMm : Measurable M)
    (hl : 0 < l) (hlr : l ≤ r) :
    |minimized N l r - minimized M l r| ≤ (1+Cert.IID.Scalar.fraction)*tailDistance N M := by
  obtain ⟨h₁,h₂,h₃,_⟩ := minimizing_rate hN hn hl hlr
  obtain ⟨h₄,h₅,h₆,_⟩ := minimizing_rate hM hm hl hlr
  have ht := fun b hb => objective_transfer hN hn hNm hM hm hMm (b:=b) hb
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₃ _ h₄,h₅,(abs_sub_le_iff.mp
    (ht _ (hl.trans_le h₄.1))).1],by linarith only [h₆ _ h₁,h₂,(abs_sub_le_iff.mp
    (ht _ (hl.trans_le h₁.1))).2]⟩

lemma censor_integrand (hn : ∀ t, 0 ≤ N t) (hm : Antitone N) (a x : ℝ) :
    Integrable (fun u => N (max x (u*a))) cutoffLaw := by
  apply Integrable.of_bound (hm.measurable.comp
    (measurable_const.max (measurable_id.mul_const a))).aestronglyMeasurable (N x)
  filter_upwards with u
  change ‖N (max x (u*a))‖ ≤ N x
  rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
  exact hm (le_max_left _ _)

theorem censor_antitone (hn : ∀ t, 0 ≤ N t) (hm : Antitone N) (a : ℝ) :
    Antitone (censor N a) := by
  intro x y h
  exact integral_mono (censor_integrand hn hm a y) (censor_integrand hn hm a x)
    (fun _ => hm (max_le_max h le_rfl))

theorem censor_nonneg (hn : ∀ t, 0 ≤ N t) (a x : ℝ) : 0 ≤ censor N a x :=
  integral_nonneg fun _ => hn _

theorem censor_dom (hn : ∀ t, 0 ≤ N t) (hm : Antitone N) (a x : ℝ) :
    censor N a x ≤ N x := by
  have h := integral_mono (censor_integrand hn hm a x) (integrable_const (N x))
    (fun _ => hm (le_max_left _ _))
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

theorem censor_integrable (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (a : ℝ) : IntegrableOn (censor N a) (Ioi 0) := by
  apply hN.mono' (censor_antitone hn hm a).measurable.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (censor_nonneg hn a _)]
  exact censor_dom hn hm a t

theorem censor_continuous (hn : ∀ t, 0 ≤ N t) (hm : Antitone N) (hx : 0 < x) :
    Continuous (fun a => censor N a x) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  haveI : NullSingletonClass cutoffLaw := by unfold cutoffLaw; infer_instance
  apply continuousAt_of_dominated (F:=fun a u => N (max x (u*a)))
    (bound := fun _ => N x) (μ:=cutoffLaw)
  · exact Filter.Eventually.of_forall fun y => (censor_integrand hn hm y x).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
      exact hm (le_max_left _ _)
  · exact integrable_const _
  have hgood : ∀ᵐ u ∂cutoffLaw, x ≤ u*a → ContinuousAt N (u*a) := by
    by_cases ha : a = 0
    · filter_upwards with u hu
      rw [ha,mul_zero] at hu
      exact (not_le.mpr hx hu).elim
    have hgood' : ∀ᵐ u ∂cutoffLaw, ContinuousAt N (u*a) :=
      ae_iff.mpr ((hm.countable_not_continuousAt.preimage
        (mul_left_injective₀ ha)).measure_zero cutoffLaw)
    exact hgood'.mono fun _ h _ => h
  filter_upwards [hgood] with u hu
  rcases lt_or_ge (u*a) x with h|h
  · apply (continuousAt_const (y:=N x)).congr_of_eventuallyEq
    filter_upwards [((continuous_const.mul continuous_id : Continuous (fun y => u*y)).continuousAt
      (x:=a)).eventually (gt_mem_nhds h)] with y hy
    change u * y < x at hy
    rw [max_eq_left hy.le]
  · have h' : ContinuousAt N (max x (u*a)) := by rw [max_eq_right h]; exact hu h
    have hmax : Continuous (fun y : ℝ => max x (u*y)) := by fun_prop
    exact h'.tendsto.comp (hmax.continuousAt (x := a)).tendsto

theorem censor_L1 (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (a : ℝ) : Tendsto (fun y => tailDistance (censor N y) (censor N a))
      (𝓝 a) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi 0))
    (F:=fun y t => |censor N y t-censor N a t|) (f:=fun _ => (0:ℝ))
    (l:=𝓝 a) N (Filter.Eventually.of_forall (fun y =>
      (continuous_abs.measurable.comp ((censor_antitone hn hm y).measurable.sub
        (censor_antitone hn hm a).measurable)).aestronglyMeasurable)) (by
      filter_upwards with y
      filter_upwards with t
      rw [Real.norm_eq_abs,abs_abs]
      exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (censor_nonneg hn a t)).trans
        (censor_dom hn hm y t),(sub_le_self _ (censor_nonneg hn y t)).trans
        (censor_dom hn hm a t)⟩) hN (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h := ((censor_continuous hn hm (show 0 < t from ht)).continuousAt
        (x:=a)).sub (continuousAt_const (y:=censor N a t))
      simpa only [Pi.sub_apply,sub_self,abs_zero] using h.abs.tendsto)
  rw [integral_zero] at h
  exact h

theorem minimized_continuous (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (hl : 0 < l) (hlr : l ≤ r) :
    Continuous (fun a => minimized (censor N a) l r) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have h := (censor_L1 hN hn hm a).const_mul (1+Cert.IID.Scalar.fraction)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => norm_nonneg _) ?_
  intro y
  simp only [Real.norm_eq_abs]
  exact minimum_transfer (censor_integrable hN hn hm y) (censor_nonneg hn y)
    (censor_antitone hn hm y).measurable (censor_integrable hN hn hm a) (censor_nonneg hn a)
    (censor_antitone hn hm a).measurable hl hlr

end FreeOrder.Upper.Pooling
end
