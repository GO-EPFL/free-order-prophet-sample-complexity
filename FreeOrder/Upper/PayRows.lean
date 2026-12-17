import FreeOrder.Upper.RowLoss

/-! Sum the per-row comparison in reward units. A zero-mean row
incurs no pooling cost. Error terms in the realized Bellman correction
may include a multiple of the action loss. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Pooling
local notation "C₀" => Cert.IID.Scalar.fraction

def idealNet (η p q D δ : ℝ) (z : State) :=
  crossBase η (liftPair δ z) + D*crossProjection η (liftPair δ z) -
    (p*z.2.1+q*z.2.2.1)*(∫ u in Icc η 1, observed z.1 u)

variable {n : ℕ} (P : Instance n) (i : Fin n)
    {a x b b₀ p q e K D δ η κ ε L R T : ℝ}

def reserveChance (a x p q : ℝ) := p*deletedMean P i a + q*keptLowMean P i a x

lemma row_score_identity (hP : ∀ j, ∀ᵐ t ∂P.law j, t ≤ 1) (hp : 0 < moment P i)
    (a x b η p q e K D δ : ℝ) :
    let z := rowState P i hP hp a x b
    (moment P i)^2 * elevatedScore η x p q e K D δ z =
      (moment P i)^2 * idealNet η p q D δ z -
      (moment P i)^2 * profileLoss (normalizedExcess P i) b x +
      (terminalCoefficient-e) * (reserveChance P i a x p q * moment P i) -
      K*(cappedMoment (censored P a) x i)^2 := by
  intro z
  have h1 : (p*z.2.1+q*z.2.2.1) = reserveChance P i a x p q / moment P i := by
    dsimp only [z,rowState,reserveChance]
    rw [add_div,mul_div_assoc,mul_div_assoc]
  have h2 : z.2.2.1+z.2.2.2 = cappedMoment (censored P a) x i / moment P i := by
    dsimp only [z,rowState,keptLowMean]
    rw [← add_div,sub_add_cancel]
  rw [elevatedScore,idealNet,h1,h2]
  have h3 : profileLoss z.1.1.val z.1.2 x = profileLoss (normalizedExcess P i) b x := rfl
  rw [h3]
  field_simp
  ring

lemma pay_row (hP : ∀ j, ∀ᵐ t ∂P.law j, t ≤ 1) (hp : 0 < moment P i)
    (ha : 0 ≤ a) (hax : 2*a ≤ x) (hx : 0 < x) (hb : b ∈ Icc b₀ (1/4))
    (hclose : (∫ t in Ioc (0:ℝ) 1, |poissonCDF (censored P a) t - refCDF b t|) ≤ ε*x^2)
    (hmargin : ∀ z ∈ admissible b₀ x, κ ≤ elevatedScore η x p q e K D δ z)
    (hactual : (moment P i)^2 * idealNet η p q D δ (rowState P i hP hp a x b) -
      ε*(moment P i)^2 - L ≤ R) :
    (κ-2*ε)*(moment P i)^2 + highCharge (censored P a) i x +
      K*(cappedMoment (censored P a) x i)^2 - L ≤
        R + (terminalCoefficient-e) * (reserveChance P i a x p q * moment P i) := by
  have hm := mul_le_mul_of_nonneg_left
    (hmargin _ (row_admissible P i hP hp ha hax hx hb)) (sq_nonneg (moment P i))
  rw [row_score_identity] at hm
  linarith only [hm,hactual,high_charge_bound P i hP hp ha hax hx hclose]

lemma zero_charge (hP : ∀ j, ∀ᵐ t ∂P.law j, t ≤ 1) (hp : moment P i = 0)
    (a : ℝ) (hx : 0 < x) :
    highCharge (censored P a) i x = 0 ∧ cappedMoment (censored P a) x i = 0 := by
  let Y := censored P a
  have hY := censored_bounded P a hP
  have hzero : moment Y i ≤ 0 := (moment_censored_le P a i hP).trans_eq hp
  have hcap : cappedMoment Y x i = 0 := by
    have hi := (Y.integrable_maximum_iff.mp (Y.integrable_maximum_of_bounded hY)) i
    exact le_antisymm ((integral_mono (capped_integrable Y _ hx.le i) hi
      (fun z => min_le_left z x)).trans hzero) (cappedMoment_nonneg Y hx.le i)
  refine ⟨?_,hcap⟩
  have he : (∫ t in Icc x 1, poissonCDF Y t * (tail Y t i)^2) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have h := cappedMoment_markov Y (show t ∈ Ioc (0:ℝ) 1 from ⟨hx.trans_le ht.1,ht.2⟩) i
    rw [cappedMoment_one Y hY] at h
    have htail : tail Y t i = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right (h.trans hzero) (hx.trans_le ht.1)) measureReal_nonneg
    simp only [htail,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
  unfold highCharge
  change C₀/2 * (∫ t in Icc x 1, poissonCDF Y t * (tail Y t i)^2) = 0
  rw [he,mul_zero]

lemma sum_highCharge (x : ℝ) :
    (∑ i, highCharge P i x) =
      C₀ * ∫ t in Icc x 1, poissonCDF P t * (∑ i, (tail P t i)^2)/2 := by
  have hi (i : Fin n) : IntegrableOn (fun t => poissonCDF P t * (tail P t i)^2) (Icc x 1) := by
    have hm : Antitone (fun t => tail P t i) := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
    apply Integrable.of_bound ((poissonCDF_measurable P).mul (hm.measurable.pow_const 2)).aestronglyMeasurable 1
    filter_upwards with t
    change ‖poissonCDF P t * (tail P t i)^2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (poissonCDF_unit P t).1 (sq_nonneg _))]
    exact mul_le_one₀ (poissonCDF_unit P t).2 (sq_nonneg _) (pow_le_one₀ measureReal_nonneg measureReal_le_one)
  simp only [highCharge,← Finset.mul_sum]
  rw [← integral_finsetSum _ (fun i _ => hi i),integral_div]
  simp only [← Finset.mul_sum]
  ring

theorem pay_rows (hP : ∀ j, ∀ᵐ t ∂P.law j, t ≤ 1)
    (ha : 0 ≤ a) (hax : 2*a ≤ x) (hx : 0 < x) (hb : b ∈ Icc b₀ (1/4))
    (hclose : (∫ t in Ioc (0:ℝ) 1, |poissonCDF (censored P a) t - refCDF b t|) ≤ ε*x^2)
    (D R L : Fin n → ℝ) (K' : ℝ)
    (hmargin : ∀ i, ∀ z ∈ admissible b₀ x, κ ≤ elevatedScore η x p q e K (D i) δ z)
    (hactual : ∀ i, ∀ hp : 0 < moment P i,
      (moment P i)^2 * idealNet η p q (D i) δ (rowState P i hP hp a x b) -
        ε*(moment P i)^2 - K'*L i ≤ R i)
    (hzero : ∀ i, moment P i = 0 → -K'*L i ≤ R i)
    (hterminal : (terminalCoefficient-e) * (∑ i, reserveChance P i a x p q * moment P i) ≤ T) :
    (κ-2*ε)*squareMass P +
      C₀*(∫ t in Icc x 1, poissonCDF (censored P a) t * (∑ i, (tail (censored P a) t i)^2)/2) +
      K*cappedMass (censored P a) x - K'*(∑ i, L i) ≤ (∑ i, R i) + T := by
  have h (i : Fin n) :
      (κ-2*ε)*(moment P i)^2 + highCharge (censored P a) i x +
        K*(cappedMoment (censored P a) x i)^2 - K'*L i ≤
          R i + (terminalCoefficient-e) * (reserveChance P i a x p q * moment P i) := by
    have hmi : 0 ≤ moment P i := integral_nonneg_of_ae (P.nonnegative i)
    rcases hmi.eq_or_lt with he|he
    · obtain ⟨h₁,h₂⟩ := zero_charge P i hP he.symm a hx
      rw [← he,h₁,h₂]
      linarith only [hzero i he.symm]
    exact pay_row P i hP he ha hax hx hb hclose (hmargin i) (hactual i he)
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,sum_highCharge] at hu
  exact hu.trans (add_le_add le_rfl hterminal)

end FreeOrder.Upper.Pooling
end
