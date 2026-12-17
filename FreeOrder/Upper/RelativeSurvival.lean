import FreeOrder.Upper.PilotLoss
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Relative threshold error controls the accumulated hazard down to
time zero. Integrating the difference of two dilated tails is valid at
every atom and has no dependence on the number of labels. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Pooling
variable {N X : ℝ → ℝ} {b t h : ℝ}

lemma dilation_mass (hN : IntegrableOn N (Ioi 0)) (hn : ∀ x, 0 ≤ N x)
    (hh : h ∈ Icc (0:ℝ) (1/2)) :
    IntegrableOn (fun x => N ((1-h)*x) - N ((1+h)*x)) (Ioi 0) ∧
      (∫ x in Ioi 0, N ((1-h)*x) - N ((1+h)*x)) ≤ 4*h*(∫ x in Ioi 0, N x) := by
  have hp : 0 < 1-h := by linarith only [hh.2]
  have hq : 0 < 1+h := by linarith only [hh.1]
  have hi (c : ℝ) (hc : 0 < c) : IntegrableOn (fun x => N (c*x)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff N 0 hc,mul_zero]
    exact hN
  refine ⟨(hi _ hp).sub' (hi _ hq),?_⟩
  rw [integral_sub (hi _ hp) (hi _ hq),integral_comp_mul_left_Ioi N 0 hp,
    integral_comp_mul_left_Ioi N 0 hq,mul_zero,mul_zero,smul_eq_mul,smul_eq_mul,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg hn)
  rw [← one_div,← one_div,div_sub_div _ _ hp.ne' hq.ne',div_le_iff₀ (mul_pos hp hq)]
  have he := mul_le_mul (show 1/2 ≤ 1-h by linarith only [hh.2])
    (show 1 ≤ 1+h by linarith only [hh.1]) zero_le_one hp.le
  linarith only [mul_le_mul_of_nonneg_left he hh.1]

theorem relative_hazard (hN : IntegrableOn N (Ioi 0)) (hn : ∀ x, 0 ≤ N x)
    (hm : Antitone N) (hb : 0 < b) (hh : h ∈ Icc (0:ℝ) (1/2))
    (hX : Measurable X) (hx : ∀ u ∈ Icc (0:ℝ) 1, |X u-threshold N b u| ≤ h*threshold N b u)
    (ht : 0 ≤ t) :
    |(∫ u in Icc t 1, N (X u)) - (∫ u in Icc t 1, N (threshold N b u))| ≤
      4*h*(∫ x in Ioi 0, N x)/b := by
  let v := threshold N b
  let W := fun x => N ((1-h)*x) - N ((1+h)*x)
  have hs : Icc t 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ht le_rfl
  have hv := threshold_flow hN hn hb
  have hv0 (u : ℝ) (hu : 0 ≤ u) : 0 ≤ v u := hv.2.2.1.symm.trans_le (hv.2.1.monotone hu)
  have hi (c : ℝ) (hc : 0 ≤ c) : IntegrableOn (fun u => N (c*v u)) (Icc 0 1) :=
    ((hm.comp_monotone (show Monotone (fun t => c*v t) from fun _ _ h =>
      mul_le_mul_of_nonneg_left (hv.2.1.monotone h) hc)).antitoneOn _).integrableOn_isCompact isCompact_Icc
  have hi' : IntegrableOn (fun u => W (v u)) (Icc 0 1) :=
    (hi _ (by linarith only [hh.2])).sub' (hi _ (by linarith only [hh.1]))
  have hn' (x : ℝ) (hx : 0 ≤ x) : 0 ≤ W x :=
    sub_nonneg.mpr (hm (mul_le_mul_of_nonneg_right (by linarith only [hh.1]) hx))
  have hbnd (u : ℝ) (hu : u ∈ Icc t 1) : |N (X u) - N (v u)| ≤ W (v u) := by
    have h1 : |X u - v u| ≤ h*v u := hx u (hs hu)
    have h2 := mul_nonneg hh.1 (hv0 u (hs hu).1)
    have hl : (1-h)*v u ≤ X u := by linarith only [(abs_le.mp h1).1]
    have hu' : X u ≤ (1+h)*v u := by linarith only [(abs_le.mp h1).2]
    have hl' : (1-h)*v u ≤ v u := by linarith only [h2]
    have hr' : v u ≤ (1+h)*v u := by linarith only [h2]
    exact abs_sub_le_iff.mpr ⟨sub_le_sub (hm hl) (hm hr'),sub_le_sub (hm hl') (hm hu')⟩
  have hA : IntegrableOn (fun u => N (v u)) (Icc t 1) :=
    ((hm.comp_monotone hv.2.1.monotone).antitoneOn _).integrableOn_isCompact isCompact_Icc
  have hB : IntegrableOn (fun u => N (X u)) (Icc t 1) := by
    apply ((hi'.mono_set hs).add hA).mono' (hm.measurable.comp hX).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    change ‖N (X u)‖ ≤ W (v u) + N (v u)
    rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
    exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) (hbnd u hu))
  rw [← integral_sub hB hA]
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on (hB.sub' hA).abs
    (hi'.mono_set hs) measurableSet_Icc hbnd).trans ?_)
  refine (setIntegral_mono_set hi' (ae_restrict_of_forall_mem measurableSet_Icc
    (fun u hu => hn' _ (hv0 u hu.1))) hs.eventuallyLE).trans ?_
  obtain ⟨hW,hW'⟩ := dilation_mass hN hn hh
  have hcont := along_path hb hv.1.continuousOn hv.2.2.1
    (fun u _ => hv.2.2.2.2 u) (fun _ _ => rate_lower hn _ _)
    (hW.integrable_indicator measurableSet_Ioi)
    (fun u => indicator_nonneg (fun x hx => hn' x (le_of_lt hx)) u)
  rw [integral_indicator measurableSet_Ioi] at hcont
  refine le_trans (le_of_eq ?_) (hcont.trans (div_le_div_of_nonneg_right hW' hb.le))
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  exact (indicator_of_mem (show v u ∈ Ioi (0:ℝ) from hv.2.2.1.symm.trans_lt (hv.2.1 hu.1)) W).symm

end FreeOrder.Upper.Pooling
end
