import FreeOrder.FullInfo.StrongMean

/-! A direct sufficient condition for the individual load inequality.
The measure of inverse native-tail slopes, including its terminal atom,
has first moment one. The proof uses a quotient of the two cumulative
probabilities and takes their limits only after integration. -/
noncomputable section
open MeasureTheory Set Filter Real
open Cert Cert.Path Cert.RealBridge
open scoped Topology
namespace FreeOrder.FullInfo
variable (p : Profile) {α r c : ℝ}

def residualMass (r : ℝ) := 1-p.m r / p.prob r

lemma residual_continuous : ContinuousOn (residualMass p) (Ioi 0) :=
  continuousOn_const.sub (p.cm.continuousOn.div p.cp.continuousOn (fun _ ht => (p.pp ht).ne'))

lemma residual_start : Tendsto (residualMass p) (𝓝[>] 0) (𝓝 0) := by
  have hz : Tendsto p.z (𝓝[>] 0) (𝓝 1) := by
    simpa only [p.z0] using (p.cz.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  have h : Tendsto (fun t => p.m t / p.prob t) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hz tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (le_div_iff₀ (p.pp ht)).mpr (p.mLower (le_of_lt ht))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (div_le_one (p.pp ht)).mpr (p.mUpper (le_of_lt ht))
  simpa only [sub_self] using! (tendsto_const_nhds (x:=(1:ℝ))).sub h

lemma residual_end : Tendsto (residualMass p) atTop (𝓝 (1-p.μ)) := by
  have h := p.mLimit.div p.probLimit one_ne_zero
  simpa only [div_one] using! (tendsto_const_nhds (x:=(1:ℝ))).sub h

lemma residual_deriv (hr : 0 < r) :
    HasDerivAt (residualMass p) (v (p.h r)*p.l r/(p.prob r)^2*p.b r) r := by
  have he : p.z r * p.prob r = p.z r - v r := by rw [Profile.prob,mul_sub,mul_one,p.identity]
  have hb : p.b r = p.m r - p.z r * p.prob r := by rw [he,Profile.b]; ring
  have h := ((p.dm r).div (p.dp r) (p.pp hr).ne').const_sub 1
  convert h using 1 <;> try rfl
  rw [hb,← p.identity r]
  ring

theorem load_of_price_cap (ha : Params α)
    (h : ∀ x ∈ Icc 0 p.μ, 1-v (p.K α x) ≤ c*x) :
    IntegrableOn (p.rate α) (Ioi 0) ∧ p.Load α ≤ c := by
  let g := fun r => c*residualMass p r
  have h₀ : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (residual_start p).const_mul c
  have h₁ : Tendsto g atTop (𝓝 (c*(1-p.μ))) := (residual_end p).const_mul c
  have hd (r : ℝ) (hr : 0 < r) (_ : r ∉ ([] : List ℝ)) :
      ∃ d, HasDerivAt g d r ∧ p.rate α r ≤ d := by
    refine ⟨_,(residual_deriv p hr).const_mul c,?_⟩
    have hn := div_nonneg (mul_pos (vp (p.h r)) (p.lp r hr.le)).le (sq_nonneg (p.prob r))
    exact (mul_le_mul_of_nonneg_left (h _ ⟨p.bn hr.le,(p.bu hr.le).le⟩) hn).trans_eq
      (by ring)
  have hi := Cert.Path.integrate [] (p.rateC ha) (fun _ hr => p.rateN ha hr)
    (continuousOn_const.mul (residual_continuous p)) hd h₀
    (u:=g) (Filter.Eventually.of_forall (fun _ => le_rfl)) h₁
  refine ⟨hi.1,?_⟩
  rw [Profile.Load,Profile.terminal]
  linarith only [hi.2,h _ (right_mem_Icc.mpr p.μp.le)]

end FreeOrder.FullInfo
end
