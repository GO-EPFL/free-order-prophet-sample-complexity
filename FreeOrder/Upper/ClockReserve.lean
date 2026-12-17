import FreeOrder.Upper.ClockCoin
import FreeOrder.Upper.PayRows

/-! A single training observation implements the reserve bias. The
conditional split between the two reserve blocks uses a fresh coin. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Ranks FreeOrder.Upper.Pooling
open scoped Classical
namespace FreeOrder.Upper.Clock

def bias (a x p q : ℝ) (z : ℝ × ℝ) :=
  p*(z.2 - retain a z) + q*(Iic x).indicator id (retain a z)

theorem measurable_bias (a x p q : ℝ) : Measurable (bias a x p q) :=
  ((measurable_snd.sub (measurable_retain a)).const_mul p).add
    (((measurable_id.indicator measurableSet_Iic).comp (measurable_retain a)).const_mul q)

variable {n : ℕ} (P : Instance n) (i : Fin n) {a x p q : ℝ}

theorem bias_range (ha : 0 ≤ a) (hax : 2*a ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q*x ≤ 1) :
    ∀ᵐ z ∂cutoffLaw.prod (P.law i), bias a x p q z ∈ Icc (0:ℝ) 1 := by
  have hu : ∀ᵐ z ∂cutoffLaw.prod (P.law i), z.1 ∈ Ioc (1:ℝ) 2 :=
    measurePreserving_fst.quasiMeasurePreserving.ae
      (show ∀ᵐ u ∂cutoffLaw, u ∈ Ioc (1:ℝ) 2 from ae_restrict_mem measurableSet_Ioc)
  have hv : ∀ᵐ z ∂cutoffLaw.prod (P.law i), 0 ≤ z.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae (P.nonnegative i)
  filter_upwards [hu,hv] with z hz hv
  have hq0 := hp.trans hpq
  by_cases h : z.1*a < z.2
  · simp only [bias,retain,if_pos h,sub_self,mul_zero,zero_add,Set.indicator_apply,mem_Iic,id_eq]
    split
    · exact ⟨mul_nonneg hq0 hv,(mul_le_mul_of_nonneg_left (by assumption) hq0).trans hq⟩
    · simp
  have hvx := (not_lt.mp h).trans ((mul_le_mul_of_nonneg_right hz.2 ha).trans hax)
  simp only [bias,retain,if_neg h,sub_zero,Set.indicator_apply,mem_Iic,id_eq,ite_self,mul_zero,add_zero]
  exact ⟨mul_nonneg hp hv,(mul_le_mul hpq hvx hv hq0).trans hq⟩

theorem bias_average (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (a : ℝ) (hx : 0 ≤ x) (p q : ℝ) :
    (∫ z, bias a x p q z ∂cutoffLaw.prod (P.law i)) = reserveChance P i a x p q := by
  have hm : MeasurePreserving (retain a) (cutoffLaw.prod (P.law i)) ((censored P a).law i) :=
    ⟨measurable_retain a,rfl⟩
  have hi := P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hP) i
  have hj := (censored P a).integrable_maximum_iff.mp
    ((censored P a).integrable_maximum_of_bounded (censored_bounded P a hP)) i
  have hu : Integrable (fun z : ℝ × ℝ => z.2) (cutoffLaw.prod (P.law i)) :=
    measurePreserving_snd.integrable_comp_of_integrable hi
  have hv : Integrable (retain a) (cutoffLaw.prod (P.law i)) := hm.integrable_comp_of_integrable hj
  have hw : Integrable (fun z => (Iic x).indicator id (retain a z)) (cutoffLaw.prod (P.law i)) :=
    hm.integrable_comp_of_integrable (hj.indicator measurableSet_Iic)
  have h₁ := integral_map (μ:=cutoffLaw.prod (P.law i)) hm.measurable.aemeasurable
    (measurable_id.indicator (measurableSet_Iic (a:=x))).aestronglyMeasurable
  have h₂ := integral_map (μ:=cutoffLaw.prod (P.law i)) hm.measurable.aemeasurable aestronglyMeasurable_id
  rw [hm.map_eq] at h₁ h₂
  unfold bias reserveChance deletedMean
  rw [integral_add ((hu.sub' hv).const_mul p) (hw.const_mul q),integral_const_mul,
    integral_const_mul,integral_sub hu hv,integral_fun_snd (fun x : ℝ => x),probReal_univ,one_smul,
    kept_low_identity P i a hx,h₁]
  exact congrArg (fun z => p * (moment P i - z) + q * _) h₂.symm

end FreeOrder.Upper.Clock
end
