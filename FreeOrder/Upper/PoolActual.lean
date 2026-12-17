import FreeOrder.Upper.PoissonGap
noncomputable section
open Set MeasureTheory
namespace FreeOrder.Upper.Pooling
variable {b : ℝ}
open FreeOrder.Model
variable {n : ℕ} (P : Instance n)

lemma tail_vanishes (hB : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) {t : ℝ} (ht : 1 ≤ t) :
    P.tailCount t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have h : ∀ᵐ x ∂P.law i, x ≤ t := (hB i).mono (fun _ h => h.trans ht)
  have hz : P.law i (Ioi t) = 0 := by simpa only [ae_iff,not_le,Ioi] using h
  simp [hz]

lemma tail_supported (hB : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    IntegrableOn P.tailCount (Ioi 0) := by
  have hu : IntegrableOn P.tailCount (Ioc 0 1) := by
    apply Integrable.of_bound P.tailCount_antitone.measurable.aestronglyMeasurable n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (P.tailCount_nonnegative x)]
    exact P.tailCount_le_card x
  have he : Ioi (0:ℝ) ∩ Iic 1 = Ioc 0 1 := rfl
  have hz : IntegrableOn ((Iic 1).indicator P.tailCount) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Iic]
    rw [inter_comm,he]; exact hu
  apply hz.congr
  filter_upwards with t
  by_cases ht : t ≤ 1
  · exact indicator_of_mem (show t ∈ Iic 1 from ht) _
  · rw [indicator_of_notMem (show t ∉ Iic 1 from ht),tail_vanishes P hB (not_le.mp ht).le]

lemma poissonValue_eq (hB : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    poissonValue P.tailCount = poissonMaximum P := by
  have hh := max_integrable (tail_supported P hB) P.tailCount_nonnegative
    P.tailCount_antitone.measurable
  unfold poissonValue
  rw [split_tail _ hh le_rfl (zero_le_one : (0:ℝ) ≤ 1)]
  have hz : (∫ x in Ioi (1:ℝ), 1 - Real.exp (-P.tailCount x)) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    simp [tail_vanishes P hB (mem_Ioi.mp hx).le]
  rw [hz,zero_add]
  rfl

/-- The low-value CDF bound now follows from the actual value of the
positive-rate stopping problem. The only input is a bounded product. -/
theorem pooling_with_surplus (hB : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    {a a₀ d : ℝ} (ha : 0 ≤ a) (ha₀ : 0 < a₀) (haa : 2*a ≤ a₀) (ha₁ : a₀ ≤ 1)
    (hd : 0 ≤ d) (hdm : ∀ i, moment P i ≤ d) (hb : 0 < b) :
    let Y := censored P a
    let K := 8*(1+2/b)
    ∃ v : ℝ → ℝ, Continuous v ∧ StrictMono v ∧ v 0 = 0 ∧
      (∀ t, HasDerivAt v (comparisonRate Y.tailCount b (v t)) t) ∧
      (∀ t, elapsedTime (comparisonRate Y.tailCount b) (v t) = t) ∧
      let F := v 1 - Cert.IID.Scalar.fraction * (poissonMaximum Y + b)
      0 ≤ F ∧ (∀ x ≥ 0, poissonCDF Y x ≤ K*(x+Real.sqrt F)) ∧
      P.expectedMaximum - poissonMaximum Y ≤
        2*a*(K*(2*a+Real.sqrt F)) + F/4 + (K+4*K^2)*cappedMass Y a₀ +
        ((∫ x in Icc a₀ 1, poissonCDF Y x * (∑ i, (tail Y x i)^2)/2) +
        d/(2*a₀^3) * squareMass P) := by
  let Y := censored P a
  have hY := censored_bounded P a hB
  obtain ⟨v,hv,hmono,h0,hdv,he,hF,hcdf⟩ := poisson_comparison
    (tail_supported Y hY) Y.tailCount_nonnegative Y.tailCount_antitone hb
  unfold surplus at hF hcdf
  rw [poissonValue_eq Y hY] at hF hcdf
  refine ⟨v,hv,hmono,h0,hdv,he,hF,hcdf,?_⟩
  exact censor_and_pool P hB ha ha₀ haa ha₁ hd hdm (by positivity) hF (fun x hx => hcdf x hx.1)

end FreeOrder.Upper.Pooling
end
