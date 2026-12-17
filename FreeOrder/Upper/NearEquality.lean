import FreeOrder.Upper.PathStability

/-! Uniform near-equality theorem with a common tolerance for all
finite products. Both the threshold and the survival conclusion compare
to the exact Hill--Kertz profile at the current scale. -/
noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock FreeOrder.FullInfo FreeOrder.Lower.HillKertz
variable {N v : ℝ → ℝ} {V b b₀ B ε η δ t : ℝ}

lemma reference_denom (t : ℝ) :
    referenceSurvival t = denom Cert.IID.Scalar.fraction (Z t) := by
  rw [referenceSurvival,velocity_eq,denom,mul_sub,mul_inv_cancel₀ fraction_pos.ne']

lemma reference_coordinate_deriv (b : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun u => b * coordinate Cert.IID.Scalar.fraction (Z u))
      (b / referenceSurvival t) t := by
  have h1 : Cert.IID.Scalar.fraction < 1 := by linarith only [Cert.IID.Scalar.fractionBounds.2]
  have h := ((coordinate_deriv fraction_pos h1 (Z_interior ht)).comp t (Z_deriv ht)).const_mul b
  have hp := (reference_survival_positive t).ne'
  have he : b * (speed Cert.IID.Scalar.fraction (Z t) * velocity (Z t)) =
      b / referenceSurvival t := by
    rw [speed,← reference_denom]
    have hx : Cert.IID.Scalar.fraction * velocity (Z t) = referenceSurvival t := rfl
    field_simp
    rw [mul_assoc,hx]
  rw [he] at h
  exact h

theorem reference_coordinate (b : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    referencePath b t = b * coordinate Cert.IID.Scalar.fraction (Z t) := by
  have h1 : Cert.IID.Scalar.fraction < 1 := by linarith only [Cert.IID.Scalar.fractionBounds.2]
  have hc : Continuous (fun u => b * coordinate Cert.IID.Scalar.fraction (Z u)) :=
    continuous_const.mul ((coordinate_continuous fraction_pos h1).comp_continuous Z_continuous Z_range)
  have hu : Continuous (fun u => b / referenceSurvival u) :=
    continuous_const.div reference_survival_continuous (fun u => (reference_survival_positive u).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc.continuousOn
    (fun u hu' => reference_coordinate_deriv b ⟨hu'.1,hu'.2.trans_le ht.2⟩)
    (hu.intervalIntegrable 0 t)
  rw [Z_zero,coordinate_zero,mul_zero,sub_zero] at h
  exact h

def tolerance (b₀ η δ : ℝ) :=
  min (δ * (1-Real.exp (-δ)) / 2) (δ * b₀ * Z η * (1-Real.exp (-δ)) / 2)

lemma tolerance_pos (hb₀ : 0 < b₀) (hη : η ∈ Ioc (0:ℝ) 1) (hδ : 0 < δ) :
    0 < tolerance b₀ η δ := by
  have hp := Z_positive hη
  have hq := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  unfold tolerance
  positivity

lemma errors_small (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hB : 0 < B)
    (hη : η ∈ Ioc (0:ℝ) 1) (hδ : 0 < δ) (hF : surplus N b V ≤ tolerance b₀ η δ) :
    stabilityError N b V η δ ≤ 2*δ ∧ rateError N b V B η δ ≤ 16*(B+1)*δ := by
  have hp := Z_positive hη
  have hq := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  have hst : stabilityError N b V η δ ≤ 2*δ := by
    rw [stabilityError,two_mul δ]
    apply add_le_add le_rfl
    rw [div_le_iff₀ (mul_pos hp hq),div_le_iff₀ (hb₀.trans_le hb)]
    have hv := mul_le_mul_of_nonneg_left hb (mul_nonneg hδ.le (mul_pos hp hq).le)
    linarith only [hv,hF.trans (min_le_right _ _)]
  have ht : 2 * surplus N b V / (1-Real.exp (-δ)) ≤ δ := by
    rw [div_le_iff₀ hq]
    linarith only [hF.trans (min_le_left _ _)]
  refine ⟨hst,?_⟩
  unfold rateError
  linarith only [mul_le_mul_of_nonneg_left hst hB.le,ht,hδ]

/-- One threshold works for all inputs, all rates in the prescribed range,
and all times of the relevant prefix. -/
theorem near_equality (hb₀ : 0 < b₀) (hB : 0 < B) (hε : 0 < ε)
    (hη : η ∈ Ioc (0:ℝ) 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ N v : ℝ → ℝ, ∀ b : ℝ,
      IntegrableOn N (Ioi 0) → (∀ t, 0 ≤ N t) → Measurable N → (∀ u > 1, N u = 0) →
      b₀ ≤ b → Continuous v → v 0 = 0 →
      (∀ u, HasDerivAt v (comparisonRate N b (v u)) u) →
      (∀ u, elapsedTime (comparisonRate N b) (v u) = u) →
      b + (∫ u in Ioi 0, N u) ≤ B → surplus N b (v 1) ≤ τ →
      (∀ t ∈ Icc (0:ℝ) 1,
        |v t - b * coordinate Cert.IID.Scalar.fraction (Z t)| ≤ ε) ∧
      ∀ t ∈ Icc η 1, |flowSurvival N v t - referenceSurvival t| ≤ ε ∧
        |pathRate N b v t - b/referenceSurvival t| ≤ ε := by
  let a := min η (ε/(8*B))
  let d := ε/(32*(B+1))
  have ha : a ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_min hη.1 (by positivity),(min_le_left _ _).trans hη.2⟩
  have hd : 0 < d := by unfold d; positivity
  have ha' : 4*B*a ≤ ε/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8*B)).mp
      (show a ≤ ε/(8*B) from min_le_right _ _)
    linarith only [hh]
  have hd' : 16*(B+1)*d ≤ ε/2 := by
    unfold d
    apply le_of_eq
    field_simp
    ring
  have hd'' : 2*d ≤ ε := by linarith only [hd',mul_pos hB hd,hd]
  refine ⟨tolerance b₀ a d,tolerance_pos hb₀ ha hd,?_⟩
  intro N v b hN hn hm hs hb hv h0 hder he hmass hF
  have hp := hb₀.trans_le hb
  obtain ⟨hS,hR⟩ := errors_small hb₀ hb hB ha hd hF
  constructor
  · intro t ht
    rw [← reference_coordinate b ht]
    have h := path_uniform hN hn hm hs hp hv h0 hder he hmass ha hd ht
    exact h.trans (by linarith only [ha',hR,hd'])
  intro t ht
  have ht' : t ∈ Icc a 1 := ⟨(min_le_left _ _).trans ht.1,ht.2⟩
  exact ⟨(uniform_survival hN hn hm hp hv h0 hder he ha hd ht').trans (hS.trans hd''),
    (path_rate_stability hN hn hm hs hp hv h0 hder he hmass ha hd ht').trans
      (hR.trans (hd'.trans (half_le_self hε.le)))⟩

end FreeOrder.Upper.Pooling
end
