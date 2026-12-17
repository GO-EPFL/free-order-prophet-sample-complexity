import FreeOrder.Upper.BottomExperiment

/-! Average the multiplier-dependent deployment inequality. The signed
coefficient of the CDF is held fixed while averaging the calibration
draws. This retains an error of order 1/m for all reach coordinates. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Ranks
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small

variable {m : ℕ} {C η c K b d u W H : ℝ}

structure Calibrates (μ : Measure ℝ) (C η c d : ℝ) : Prop where
  center : |orderCDF μ 1 - C| ≤ d
  small : d ≤ c*η/2
  atom : ∀ x ∈ Icc (1-η) (1+η), μ.real {x}=0
  slope : ∀ x ∈ Icc (1-η) (1+η), ∀ y ∈ Icc (1-η) (1+η), x ≤ y →
    c*(y-x) ≤ orderCDF μ y - orderCDF μ x

def biasCost (η c K : ℝ) := (2+K)/(c*η/2)^2

lemma average_calibrated (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : Index m C)
    (hm : 1 ≤ m) (hC : C ∈ Icc (0:ℝ) 1) (hη : 0 < η) (hc : 0 < c)
    (hμ : Calibrates μ C η c d) (f : ℝ → ℝ)
    (hfi : Integrable (fun z => f (r.scale z)) (mixedLaw μ m)) (hfn : ∀ x, 0 ≤ f x)
    (hu : u ≤ 2) (hW : 0 ≤ W) (hH : 0 ≤ H) (hb : |b| ≤ K)
    (hl : ∀ x ∈ Icc (1-η) (1+η),
      u - W + b * (orderCDF μ x-C) - H*(x-1)^2 ≤ f x) :
    u - W - biasCost η c K / m - H/c^2 * (2/m + 2*d^2) ≤
      ∫ z, f (r.scale z) ∂mixedLaw μ m := by
  let A := r.scale ⁻¹' Icc (1-η) (1+η)
  let ν := mixedLaw μ m
  have hA : MeasurableSet A := measurableSet_Icc.preimage r.meas
  have hK : 0 ≤ K := (abs_nonneg _).trans hb
  obtain ⟨hbad,hsq,hcenter⟩ := calibration_guarantee μ m r.j r.hj r.hj1 r.p r.hp r.eq hC
    hη hc hμ.center hμ.small hμ.atom hμ.slope
  have hb' : ν.real Aᶜ * (c*η/2)^2 ≤ 1 / (4*((m:ℝ)+1)) := hbad
  have hs' : c^2 * (∫ z in A, (r.scale z-1)^2 ∂ν) ≤ 2 / (4*((m:ℝ)+1)) + 2*d^2 := hsq
  have hd' : |∫ z in A, orderCDF μ (r.scale z)-C ∂ν| ≤ ν.real Aᶜ := hcenter
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmb : (m:ℝ) ≤ 4*((m:ℝ)+1) := by linarith
  have hcost : (2+K)*ν.real Aᶜ ≤ biasCost η c K/m := by
    have hh := hb'.trans (div_le_div_of_nonneg_left zero_le_one hm0 hmb)
    have ht := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2+K by positivity)
    unfold biasCost
    rw [div_right_comm,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (mul_assoc _ _ _)) (ht.trans_eq (by ring))
  have hs : H*(∫ z in A, (r.scale z-1)^2 ∂ν) ≤ H/c^2 * (2/m + 2*d^2) := by
    have h := hs'.trans (add_le_add (div_le_div_of_nonneg_left (by norm_num) hm0 hmb) le_rfl)
    exact le_trans (le_of_eq (by rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : c^2 ≠ 0)] :
      H*(∫ z in A, (r.scale z-1)^2 ∂ν) = H/c^2*(c^2 * (∫ z in A, (r.scale z-1)^2 ∂ν))))
      (mul_le_mul_of_nonneg_left h (by positivity))
  let g := fun z => orderCDF μ (r.scale z) - C
  let e := fun z => (r.scale z-1)^2
  have hg : IntegrableOn g A ν := by
    apply Integrable.of_bound ((orderCDF_monotone μ).measurable.comp r.meas |>.sub
      measurable_const).aestronglyMeasurable 1
    filter_upwards with z
    rw [Real.norm_eq_abs]
    have h := orderCDF_mem_unit μ (r.scale z)
    change |orderCDF μ (r.scale z)-C| ≤ 1
    exact abs_le.mpr ⟨by linarith [h.1,hC.2],by linarith [h.2,hC.1]⟩
  have he : IntegrableOn e A ν := by
    apply Integrable.of_bound (((r.meas.sub measurable_const).pow_const 2)).aestronglyMeasurable (η^2)
    filter_upwards [ae_restrict_mem hA] with z hz
    change r.scale z ∈ Icc (1-η) (1+η) at hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    change |r.scale z-1|^2 ≤ η^2
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
      ⟨by linarith only [hz.1],by linarith only [hz.2]⟩) 2
  have hcst : IntegrableOn (fun _ => u-W) A ν := integrable_const _
  have h₀ := (setIntegral_mono_on ((hcst.add (hg.const_mul b)).sub (he.const_mul H))
    hfi.integrableOn hA (fun z hz => hl (r.scale z) hz)).trans
    (setIntegral_le_integral hfi (Filter.Eventually.of_forall (fun z => hfn (r.scale z))))
  simp only [Pi.sub_apply,Pi.add_apply] at h₀
  have hsum : IntegrableOn (fun z => u-W+b*g z) A ν := hcst.add (hg.const_mul b)
  rw [integral_sub hsum (he.const_mul H),integral_add hcst (hg.const_mul b),
    setIntegral_const,smul_eq_mul,integral_const_mul,integral_const_mul] at h₀
  have hb₁ : -(K*ν.real Aᶜ) ≤ b*(∫ z in A, g z ∂ν) :=
    (abs_le.mp ((abs_mul _ _).trans_le (mul_le_mul hb hd' (abs_nonneg _) hK))).1
  have hmiss : ν.real Aᶜ * (u-W) ≤ ν.real Aᶜ * 2 :=
    mul_le_mul_of_nonneg_left (by linarith only [hu,hW]) measureReal_nonneg
  have hprob := probReal_compl_eq_one_sub (μ:=ν) hA
  have hbase : u-W-2*ν.real Aᶜ ≤ ν.real A*(u-W) := by rw [hprob] at hmiss ⊢; linarith only [hmiss]
  change H*(∫ z in A, e z ∂ν) ≤ _ at hs
  exact le_trans (by linarith only [hs,hb₁,hbase,hcost]) h₀

end FreeOrder.Upper.Small
end
