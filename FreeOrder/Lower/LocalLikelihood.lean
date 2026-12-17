import FreeOrder.Lower.EulerDefect
import FreeOrder.Lower.Likelihood

/-!
# Information in a change supported on a rare interval

If a likelihood differs from one by at most δ on an event of probability
at most η, and is one elsewhere, its chi-square divergence is at most
η δ². The next construction also handles the shared high atom.
-/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Lower

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A localized likelihood perturbation, expressed without any integral
hypothesis on its square or the full transcript. -/
def localLikelihood (f : ℝ → ℝ) (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hrn : μ = ν.withDensity (fun x => ENNReal.ofReal (f x)))
    {A : Set ℝ} (hA : MeasurableSet A) {δ η : ℝ} (hδ : 0 ≤ δ)
    (hη : ν.real A ≤ η) (hlocal : ∀ x ∈ A, |f x - 1| ≤ δ)
    (hout : ∀ x ∉ A, f x = 1) : Likelihood μ ν (η*δ^2) := by
  have hfbd (x : ℝ) : |f x| ≤ 1 + δ := by
    by_cases hx : x ∈ A
    · rw [abs_of_nonneg (hn x)]
      linarith [(abs_le.mp (hlocal x hx)).2]
    · rw [hout x hx, abs_one]
      linarith
  have hi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable (1+δ)
    (Filter.Eventually.of_forall fun x => by simpa using hfbd x)
  have hs : Integrable (fun x => f x ^ 2) ν := by
    apply Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable ((1+δ)^2)
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hfbd x) _
  have hmean : (∫ x, f x ∂ν) = 1 := by
    have hmass := congrArg (fun m : Measure ℝ => m univ) hrn
    change μ univ = (ν.withDensity (fun x => ENNReal.ofReal (f x))) univ at hmass
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)] at hmass
    have he := congrArg ENNReal.toReal hmass
    simpa [ENNReal.toReal_ofReal (integral_nonneg hn)] using he.symm
  have hq (x : ℝ) : f x ^ 2 ≤ 2*f x - 1 + A.indicator (fun _ => δ^2) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have b := pow_le_pow_left₀ (abs_nonneg _) (hlocal x hx) 2
      rw [sq_abs] at b
      nlinarith only [b]
    · rw [indicator_of_notMem hx, hout x hx]
      norm_num
  have hc : Integrable (fun x => 2*f x - 1) ν := (hi.const_mul _).sub (integrable_const _)
  have hb := (integrable_const (μ := ν) (δ^2)).indicator hA
  have h := integral_mono hs (hc.add hb) hq
  change ∫ x, f x ^ 2 ∂ν ≤ ∫ x, 2*f x - 1 + A.indicator (fun _ => δ^2) x ∂ν at h
  rw [integral_add hc hb, integral_sub (hi.const_mul 2) (integrable_const _), integral_const_mul,
    hmean, integral_const, probReal_univ, one_smul, integral_indicator_const _ hA,
    smul_eq_mul] at h
  refine ⟨f,hf,hn,hi,hs,hrn,?_⟩
  exact h.trans (by linarith only [Real.add_one_le_exp (η*δ^2),
    mul_le_mul_of_nonneg_right hη (sq_nonneg δ)])

/-- Adding a common atom has an explicit squared-likelihood cost. -/
def Likelihood.withAtom {r p q H : ℝ} (L : Likelihood μ ν r)
    (hH : ∀ᵐ x ∂ν, x ≠ H)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    Likelihood (replaceLaw μ p H) (replaceLaw ν q H)
      (r + (p-q)^2 / (q*(1-q))) := by
  let a := (1-p)/(1-q)
  let b := p/q
  let g := fun x : ℝ => if x = H then b else a * L.f x
  have hq' := sub_pos.mpr hq.2
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hp.2) hq'.le
  have hb : 0 ≤ b := div_nonneg hp.1 hq.1.le
  have hm : Measurable g := Measurable.ite (measurableSet_singleton H)
    measurable_const (measurable_const.mul L.measurable)
  have hg (x : ℝ) : 0 ≤ g x := by
    unfold g
    split
    · exact hb
    · exact mul_nonneg ha (L.nonneg x)
  have hae : ∀ᵐ x ∂ν, g x = a*L.f x := hH.mono fun _ h => if_neg h
  have hgi : Integrable g ν := (L.integrable.const_mul a).congr (Filter.EventuallyEq.symm hae)
  have hsq : ∀ᵐ x ∂ν, g x ^ 2 = a^2 * L.f x ^ 2 :=
    hae.mono fun x h => by rw [h, mul_pow]
  have hgsi : Integrable (fun x => g x ^ 2) ν :=
    (L.sqIntegrable.const_mul (a^2)).congr (Filter.EventuallyEq.symm hsq)
  have hilo : Integrable g (Measure.dirac H) := integrable_dirac (by finiteness)
  have hisq : Integrable (fun x => g x ^ 2) (Measure.dirac H) := integrable_dirac (by finiteness)
  have hin (f : ℝ → ℝ) (h₁ : Integrable f ν) (h₂ : Integrable f (Measure.dirac H)) :
      Integrable f (replaceLaw ν q H) :=
    (h₁.smul_measure ENNReal.ofReal_ne_top).add_measure (h₂.smul_measure ENNReal.ofReal_ne_top)
  refine ⟨g,hm,hg, hin _ hgi hilo, hin _ hgsi hisq, ?_, ?_⟩
  · have heq : ν.withDensity (fun x => ENNReal.ofReal (g x)) =
        ENNReal.ofReal a • μ := by
      calc
        _ = ν.withDensity (ENNReal.ofReal a • fun x => ENNReal.ofReal (L.f x)) := by
          apply withDensity_congr_ae
          filter_upwards [hae] with x hx
          simp only [hx, ENNReal.ofReal_mul ha, Pi.smul_apply, smul_eq_mul]
        _ = _ := by rw [withDensity_smul _ L.measurable.ennreal_ofReal, ← L.density]
    have hd : (Measure.dirac H).withDensity (fun x => ENNReal.ofReal (g x)) =
        ENNReal.ofReal b • Measure.dirac H := by
      rw [← withDensity_const]
      apply withDensity_congr_ae
      simp [ae_dirac_eq, Filter.EventuallyEq, g]
    have ham : (1-q)*a = 1-p := mul_div_cancel₀ _ hq'.ne'
    have hbm : q*b = p := mul_div_cancel₀ _ hq.1.ne'
    unfold replaceLaw
    rw [withDensity_add_measure, withDensity_smul_measure, withDensity_smul_measure, heq, hd,
      smul_smul, smul_smul, ← ENNReal.ofReal_mul hq'.le, ← ENNReal.ofReal_mul hq.1.le, ham, hbm]
  · unfold replaceLaw
    rw [integral_add_measure (hgsi.smul_measure ENNReal.ofReal_ne_top)
           (hisq.smul_measure ENNReal.ofReal_ne_top),
         integral_smul_measure, integral_smul_measure, integral_dirac,
         ENNReal.toReal_ofReal hq'.le, ENNReal.toReal_ofReal hq.1.le, smul_eq_mul, smul_eq_mul,
         integral_congr_ae (show (fun x => g x ^ 2) =ᵐ[ν] (fun x => a^2 * L.f x^2) from hsq),
         integral_const_mul, show g H = b by simp [g]]
    have hmean : (∫ x, L.f x ∂ν) = 1 := by simpa using (L.event_real MeasurableSet.univ).symm
    have hv : 1 ≤ ∫ x, L.f x ^ 2 ∂ν := by
      have hpoint (x : ℝ) : 2*L.f x - 1 ≤ L.f x ^ 2 := by nlinarith [sq_nonneg (L.f x-1)]
      have his : Integrable (fun x => 2*L.f x - 1) ν :=
        (L.integrable.const_mul _).sub (integrable_const _)
      have hh := integral_mono his L.sqIntegrable hpoint
      rw [integral_sub (L.integrable.const_mul _) (integrable_const _), integral_const_mul,
        hmean, integral_const, probReal_univ, one_smul] at hh
      linarith
    have hem : 1 ≤ Real.exp r := hv.trans L.moment
    have he : (1-q)*a^2 + q*b^2 = 1 + (p-q)^2 / (q*(1-q)) := by
      dsimp [a,b]
      have hqn := hq.1.ne'
      field_simp
      ring
    rw [Real.exp_add]
    calc
      _ ≤ (1-q) * (a^2 * Real.exp r) + q*b^2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left L.moment (sq_nonneg _)) hq'.le) _
      _ ≤ ((1-q)*a^2 + q*b^2) * Real.exp r := by
        nlinarith only [mul_le_mul_of_nonneg_left hem (mul_nonneg hq.1.le (sq_nonneg b))]
      _ ≤ _ := by
        rw [he, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((p-q)^2/(q*(1-q)))])
          (Real.exp_pos _).le

end FreeOrder.Lower
