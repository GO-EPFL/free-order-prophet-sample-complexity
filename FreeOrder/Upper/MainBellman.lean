import FreeOrder.Upper.MainPotential

/-! Expected main-block income and the exact correction to the pooled value. -/
noncomputable section
open Finset MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Main
variable {I : Type*} [Fintype I] [DecidableEq I]

def income (c : I → ℝ) (d pay : I → ℝ → ℝ) (t : ℝ) :=
  ∑ i, omitOne c d i t * pay i t

def correction (c r : I → ℝ) (d ρ U h : I → ℝ → ℝ) (t : ℝ) :=
  -(alive c d t * ∑ i, (h i t - U i t)) +
  (∑ i, omitOne c d i t * (ρ i t - 1 + cumulative d i t + c i) * U i t) -
  ∑ i, r i * omitOne c d i t * ρ i t * U i t

theorem income_integrable (c : I → ℝ) (d pay : I → ℝ → ℝ)
    (hd : ∀ i, IntervalIntegrable (d i) volume 0 1)
    (hp : ∀ i, IntervalIntegrable (pay i) volume 0 1) :
    IntervalIntegrable (income c d pay) volume 0 1 := by
  have hi (i : I) := (hp i).continuousOn_mul (ac_survival c d hd (univ.erase i)).continuousOn
  have he : income c d pay = ∑ i, fun t => survival (univ.erase i) c (cumulative d) t * pay i t := by
    funext t
    simp only [income,omitOne,Finset.sum_apply]
  rw [he]
  exact IntervalIntegrable.sum univ (fun i _ => hi i)

/-- The local net income is payment less the continuation value lost
on stopping. This form works at every time including atoms. -/
theorem correction_eq (c r : I → ℝ) (d pay ρ U h : I → ℝ → ℝ) (t v : ℝ)
    (he : ∀ i, pay i t - d i t * v = (1-r i) * ρ i t * U i t) :
    correction c r d ρ U h t =
      income c d pay t - (∑ i, omitOne c d i t * d i t) * v -
        alive c d t * ∑ i, h i t := by
  unfold correction income omitOne alive
  rw [← main_residual_sum univ c (cumulative d) t (fun i => ρ i t) r
    (fun i => U i t) (fun i => h i t)]
  congr 1
  rw [Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc (survival _ _ _ _) (d i t) v,← mul_sub,he]
  ring

/-- Integrating the derivative of the product avoids any regularity
assumption on the marginal tails or any division by survival. -/
theorem sharp_bellman (c r : I → ℝ) (d pay ρ U h : I → ℝ → ℝ)
    (b terminal : ℝ) (v : ℝ → ℝ)
    (hd : ∀ i, IntervalIntegrable (d i) volume 0 1)
    (hp : ∀ i, IntervalIntegrable (pay i) volume 0 1)
    (hv : AbsolutelyContinuousOnInterval v 0 1)
    (hv' : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt v (-(b + ∑ i, h i t)) t)
    (hend : v 1 = 0)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, pay i t - d i t * v t = (1-r i) * ρ i t * U i t) :
    (1-∏ i, (1-c i)) + terminal + (∫ t in (0:ℝ)..1, income c d pay t) +
        b * (∫ t in (0:ℝ)..1, alive c d t) =
      v 0 + (1-v 0)*(1-∏ i, (1-c i)) + terminal +
        ∫ t in (0:ℝ)..1, correction c r d ρ U h t := by
  have hq : AbsolutelyContinuousOnInterval (alive c d) 0 1 := ac_survival c d hd univ
  have hstart : alive c d 0 = ∏ i, (1-c i) := by simp [alive,survival,cumulative]
  have hI := income_integrable c d pay hd hp
  have hB := (hq.continuousOn.intervalIntegrable (μ := volume)).const_mul b
  have hD := (hq.intervalIntegrable_deriv.mul_continuousOn hv.continuousOn).add
      (hv.intervalIntegrable_deriv.continuousOn_mul hq.continuousOn)
  have hcor : (∫ t in (0:ℝ)..1, correction c r d ρ U h t) =
      ∫ t in (0:ℝ)..1, (income c d pay t + b * alive c d t) +
        (deriv (alive c d) t * v t + alive c d t * deriv v t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [alive_derivative c d hd,Measure.ae_ne volume (1:ℝ)] with t ht ht' hmem
    have hi : t ∈ Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using hmem
    have hio : t ∈ Ioo (0:ℝ) 1 := ⟨hi.1,lt_of_le_of_ne hi.2 ht'⟩
    rw [correction_eq c r d pay ρ U h t _ (he t hio),ht hmem,(hv' t hio).deriv]
    ring
  rw [hcor,intervalIntegral.integral_add (hI.add hB) hD,intervalIntegral.integral_add hI hB,
    intervalIntegral.integral_const_mul,hq.integral_deriv_mul_eq_sub hv,hend,hstart]
  ring

end FreeOrder.Upper.Main
end
