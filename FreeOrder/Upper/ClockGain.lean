import FreeOrder.Upper.NullProfile

/-! Compare the time-coordinate gain to the exact i.i.d. price integral.
Continuity in the omitted time interval gives a single prefix choice
that works at every scale. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock FreeOrder.FullInfo
local notation "C₀" => Cert.IID.Scalar.fraction

def refHazard (u : ℝ) := -Real.log (referenceSurvival u)
def refMean (η : ℝ) := (∫ u in Icc η 1, refHazard u) / (1-η)
def baseGain (η : ℝ) :=
  ∫ u in Icc η 1, (1-referenceSurvival u) *
    (refHazard u + 2/5 * (refHazard u-refMean η))

def proportionalLoss := (1/2:ℝ) * ∫ y in Ioo (0:ℝ) 1, lossIntegrand C₀ y

def fullIntegrand (u : ℝ) :=
  (1 + 2/5*C₀) * refHazard u - (1+2/5:ℝ) * (referenceSurvival u * refHazard u)

theorem full_gain_change :
    (∫ u in Icc (0:ℝ) 1, fullIntegrand u) =
    ∫ y in Ioo (0:ℝ) 1, gainIntegrand C₀ (clockCoordinate y) := by
  have h := integral_Icc_deriv_smul_of_deriv_nonneg
    (g:=fun y => gainIntegrand C₀ (clockCoordinate y))
    (f':=fun t => velocity (Z t)) Z_continuous.continuousOn (fun _ ht => Z_deriv ht)
    (fun _ _ => (velocity_bounds (Z_range _)).1.le) zero_le_one
  rw [Z_zero,Z_one,integral_Icc_eq_integral_Ioo (f:=fun y => gainIntegrand C₀ (clockCoordinate y))] at h
  refine Eq.trans ?_ h
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  have hp := (reference_survival_positive t).ne'
  have he : 1-C₀*clockCoordinate (Z t) = referenceSurvival t := (reference_denom t).symm
  have hq : C₀ * velocity (Z t) = referenceSurvival t := rfl
  dsimp only [fullIntegrand,refHazard,gainIntegrand,smul_eq_mul]
  rw [he]
  rw [← mul_assoc (velocity (Z t)) C₀, mul_comm (velocity (Z t)) C₀, hq]
  field_simp

theorem hazard_continuous : Continuous refHazard :=
  (reference_survival_continuous.log (fun _ => (reference_survival_positive _).ne')).neg

theorem full_gain_algebra :
    baseGain 0 = ∫ u in Icc (0:ℝ) 1, fullIntegrand u := by
  let H := ∫ u in Icc (0:ℝ) 1, refHazard u
  have h₁ : IntegrableOn refHazard (Icc (0:ℝ) 1) := hazard_continuous.integrableOn_Icc
  have h₂ : IntegrableOn (fun u => referenceSurvival u * refHazard u) (Icc (0:ℝ) 1) :=
    (reference_survival_continuous.mul hazard_continuous).integrableOn_Icc
  have h₃ : IntegrableOn referenceSurvival (Icc (0:ℝ) 1) :=
    reference_survival_continuous.integrableOn_Icc
  have he : refMean 0 = H := by simp [refMean,H]
  have heq : (fun u => (1-referenceSurvival u) * (refHazard u + 2/5 * (refHazard u-refMean 0))) =
      fun u => fullIntegrand u + ((2/5) * (H * referenceSurvival u - C₀*refHazard u)) +
        ((2/5) * (refHazard u - H)) := by
    funext u
    rw [he]
    unfold fullIntegrand
    ring
  have hf : IntegrableOn fullIntegrand (Icc (0:ℝ) 1) :=
    (h₁.const_mul _).sub (h₂.const_mul _)
  have haux := ((h₃.const_mul H).sub' (h₁.const_mul C₀)).const_mul (2/5:ℝ)
  have hsum : IntegrableOn (fun u => fullIntegrand u +
      2/5 * (H * referenceSurvival u - C₀*refHazard u)) (Icc (0:ℝ) 1) := hf.add haux
  rw [baseGain,heq,integral_add hsum
    ((h₁.sub' (integrable_const H)).const_mul _),integral_add hf haux,
    integral_const_mul,integral_const_mul,integral_sub (h₃.const_mul _) (h₁.const_mul _),
    integral_const_mul,integral_const_mul,reference_duration,integral_sub h₁ (integrable_const _),
    setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left zero_le_one,smul_eq_mul]
  unfold H
  ring


private lemma prefix_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousAt (fun η => ∫ u in Icc η 1, f u) 0 := by
  have h := (intervalIntegral.continuous_primitive (μ:=volume) (fun a b =>
    hf.intervalIntegrable a b) 1).neg
  refine h.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with η hη
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hη.le]
  exact intervalIntegral.integral_symm _ _

lemma baseGain_continuous : ContinuousAt baseGain 0 := by
  let g := fun t => 1-referenceSurvival t
  let f := fun t => g t*(refHazard t+2/5*refHazard t)
  have hg : Continuous g := continuous_const.sub reference_survival_continuous
  have hf : Continuous f := hg.mul (hazard_continuous.add (continuous_const.mul hazard_continuous))
  have hm : ContinuousAt refMean 0 := (prefix_continuous hazard_continuous).div
    (continuousAt_const.sub continuousAt_id) (by norm_num)
  have hval (η : ℝ) : baseGain η = (∫ t in Icc η 1, f t) -
      (2/5*refMean η) * ∫ t in Icc η 1, g t := by
    rw [← integral_const_mul,← integral_sub hf.integrableOn_Icc (hg.integrableOn_Icc.const_mul _)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    dsimp only [f,g]
    ring
  rw [show baseGain = fun η => (∫ t in Icc η 1, f t) -
      (2/5*refMean η) * ∫ t in Icc η 1, g t from funext hval]
  exact (prefix_continuous hf).sub ((continuousAt_const.mul hm).mul (prefix_continuous hg))

theorem prefix_margin :
    ∃ η₀ > 0, ∀ η ∈ Icc (0:ℝ) η₀, proportionalLoss + 3/10000 < baseGain η := by
  have h : proportionalLoss + 3/10000 < baseGain 0 := by
    rw [full_gain_algebra, full_gain_change, proportionalLoss]
    exact lt_trans (by linarith : (1/2:ℝ) * (∫ y in Ioo (0:ℝ) 1, lossIntegrand C₀ y) +
      3/10000 < (1/2:ℝ) * (∫ y in Ioo (0:ℝ) 1, lossIntegrand C₀ y) + 7/10000)
      iid_gain_exceeds_loss
  have hm := baseGain_continuous.eventually (lt_mem_nhds h)
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp hm
  refine ⟨δ/2,half_pos hδ,fun η hη => hs ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hη.1]
  exact hη.2.trans_lt (half_lt_self hδ)

end FreeOrder.Upper.Pooling
end
