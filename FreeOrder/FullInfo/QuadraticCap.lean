import FreeOrder.FullInfo.PriceCap

/-! A quadratic majorant for the cumulative probability of taking a
row. Its second moment is bounded directly with the two rank moments,
without an inverse change of variables or smoothness at the origin. -/
noncomputable section
open MeasureTheory Set Filter Real
open Cert Cert.Path Cert.RealBridge
open scoped Topology
namespace FreeOrder.FullInfo
variable (p : Profile) {α r c d : ℝ}

def secondMass (r : ℝ) := p.m r * residualMass p r - p.m r + (p.m₂ r+p.m r^2)/2

lemma second_start : Tendsto (secondMass p) (𝓝[>] 0) (𝓝 0) := by
  have hm : Tendsto p.m (𝓝[>] 0) (𝓝 0) := by
    simpa only [p.m0] using (p.cm.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  have hn : Tendsto p.m₂ (𝓝[>] 0) (𝓝 0) := by
    simpa only [p.m₂0] using (p.cm₂.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  simpa using! ((hm.mul (residual_start p)).sub hm).add ((hn.add (hm.pow 2)).div_const 2)

lemma second_end : Tendsto (secondMass p) atTop (𝓝 ((p.a-p.μ^2)/2)) := by
  have h := ((p.mLimit.mul (residual_end p)).sub p.mLimit).add
    ((p.aLimit.add (p.mLimit.pow 2)).div_const 2)
  rw [show p.μ*(1-p.μ)-p.μ+(p.a+p.μ^2)/2 = (p.a-p.μ^2)/2 by ring] at h
  exact h

lemma second_deriv (hr : 0 < r) :
    HasDerivAt (secondMass p)
      (v (p.h r)*p.l r/(p.prob r)^2*p.b r^2 + v r*p.l r*p.b r) r := by
  have he : p.z r*p.prob r = p.z r - v r := by rw [Profile.prob,mul_sub,mul_one,p.identity]
  have hb : p.b r = p.m r - p.z r*p.prob r := by rw [he,Profile.b]; ring
  have h := ((((p.dm r).mul (residual_deriv p hr)).sub (p.dm r)).add
    (((p.dm₂ r).add ((p.dm r).pow 2)).div_const 2))
  convert h using 1 <;> try rfl
  rw [hb,residualMass,← p.identity r]
  have hp := p.pp hr
  unfold Profile.prob at hp ⊢
  field_simp
  ring

theorem load_of_quadratic (ha : Params α) (hd : 0 ≤ d)
    (h : ∀ x ∈ Icc 0 p.μ, 1-v (p.K α x) ≤ c*x + d*x^2) :
    IntegrableOn (p.rate α) (Ioi 0) ∧ p.Load α ≤ c + d*((p.a+p.μ^2)/2) := by
  let g := fun r => c*residualMass p r + d*secondMass p r
  have h₀ : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((residual_start p).const_mul c).add ((second_start p).const_mul d)
  have h₁ : Tendsto g atTop (𝓝 (c*(1-p.μ)+d*((p.a-p.μ^2)/2))) :=
    ((residual_end p).const_mul c).add ((second_end p).const_mul d)
  have hd' (r : ℝ) (hr : 0 < r) :=
    ((residual_deriv p hr).const_mul c).add ((second_deriv p hr).const_mul d)
  have hc : ContinuousOn g (Ioi 0) := fun r hr => (hd' r hr).continuousAt.continuousWithinAt
  have hd'' (r : ℝ) (hr : 0 < r) (_ : r ∉ ([] : List ℝ)) :
      ∃ e, HasDerivAt g e r ∧ p.rate α r ≤ e := by
    refine ⟨_,hd' r hr,?_⟩
    have hn := div_nonneg (mul_pos (vp (p.h r)) (p.lp r hr.le)).le (sq_nonneg (p.prob r))
    have hu := mul_le_mul_of_nonneg_left (h _ ⟨p.bn hr.le,(p.bu hr.le).le⟩) hn
    have hplus := mul_nonneg hd (mul_nonneg (mul_pos (vp r) (p.lp r hr.le)).le (p.bn hr.le))
    unfold Profile.rate
    linarith only [hu,hplus]
  have hi := Cert.Path.integrate [] (p.rateC ha) (fun _ hr => p.rateN ha hr)
    hc hd'' h₀ (u:=g) (Filter.Eventually.of_forall (fun _ => le_rfl)) h₁
  refine ⟨hi.1,?_⟩
  rw [Profile.Load,Profile.terminal]
  linarith only [hi.2,h _ (right_mem_Icc.mpr p.μp.le)]
end FreeOrder.FullInfo
end
