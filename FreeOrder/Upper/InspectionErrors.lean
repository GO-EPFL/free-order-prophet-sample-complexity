import FreeOrder.Upper.InspectedGuarantee

/-! One scalar controls the deviations of the pilot, multiplier and
largest row mean. The constants are independent of the horizon. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock.TimeLaw
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main
local notation "C₀" => Cert.IID.Scalar.fraction
variable {n k : ℕ} (P : Instance n) (y : Reservoir n k)
    {l b θ K τ a : ℝ}

def inspectionCost (l K : ℝ) :=
  6*productError (l/2) K + 24*(6/l+1)/l + 27/l

lemma deviation_le (hl : 0 < l) (hb : l ≤ b) (ht : |θ| ≤ 2)
    (hp : pilotError P y ≤ τ) (hθ : |θ-1| ≤ τ) :
    relativeDeviation P y b θ ≤ (6/l+1)*τ := by
  have hD : 0 ≤ pilotError P y := integral_nonneg fun _ => abs_nonneg _
  have hτ := hD.trans hp
  have hu := div_le_div₀ (by positivity) (mul_le_mul ht (mul_le_mul_of_nonneg_left hp
    (by norm_num : (0:ℝ) ≤ 3)) (by positivity) (by norm_num)) hl hb
  unfold relativeDeviation
  exact (add_le_add hu hθ).trans_eq (by ring)

theorem inspection_costs (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1)
    (hM : P.totalFirstMoment ≤ 6) (hl : 0 < l) (hb : l ≤ b) (hK : 0 ≤ K)
    (ht : |θ| ≤ 2) (hp : pilotError P y ≤ τ) (hθ : |θ-1| ≤ τ)
    (hμ : ∀ i, moment P i ≤ τ) :
    squareMass P ≤ 6*τ ∧
    inspectionError P y b l θ K ≤ inspectionCost l K*τ ∧
    pilotInspectionError P y b l θ K ≤ inspectionCost l K*τ := by
  have hτ : 0 ≤ τ := (abs_nonneg _).trans hθ
  have hM₀ : 0 ≤ P.totalFirstMoment :=
    Finset.sum_nonneg fun i _ => integral_nonneg_of_ae (P.nonnegative i)
  have hQ := (squareMass_le P hP hμ).trans ((mul_le_mul_of_nonneg_left hM hτ).trans_eq
    (mul_comm _ _))
  have hc : 0 ≤ productError (l/2) K := by unfold productError intensityError; positivity
  have hQ' := mul_le_mul_of_nonneg_left hQ hc
  have hd := deviation_le P y hl hb ht hp hθ
  have hT := div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4))
    hM hM₀ (by positivity)) hl hb
  have hU := div_le_div₀ (by positivity) (add_le_add (mul_le_mul
    (mul_le_mul_of_nonneg_left hθ (by norm_num : (0:ℝ) ≤ 4)) hM hM₀ (by positivity))
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 3))) hl hb
  have h₁ : 0 ≤ 24*(6/l+1)/l*τ := by positivity
  have h₂ : 0 ≤ 27/l*τ := by positivity
  unfold inspectionError pilotInspectionError inspectionCost
  refine ⟨hQ,?_,?_⟩
  · exact (add_le_add hQ' hT).trans ((le_add_of_nonneg_right h₂).trans_eq (by ring))
  exact (add_le_add hQ' hU).trans ((le_add_of_nonneg_right h₁).trans_eq (by ring))

theorem empirical_mass_bound (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1)
    (hM : P.totalFirstMoment ≤ 6) (hb : b ≤ 1/4)
    (hd : tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y)
    (hp : pilotError P y ≤ 1/4) :
    b + (∫ t in Ioi 0, empiricalTail y a t) ≤ 8 ∧
    b + (∫ t in Ioi 0, (censored P a).tailCount t) ≤ 8 := by
  let Y := censored P a
  have hY := censored_bounded P a hP
  have hY' : Y.totalFirstMoment ≤ P.totalFirstMoment :=
    Finset.sum_le_sum (fun i _ => moment_censored_le P a i hP)
  have hm := (intensity_bound Y hY).trans (hY'.trans hM)
  have he : |(∫ t in Ioi 0, empiricalTail y a t)-(∫ t in Ioi 0, Y.tailCount t)| ≤
      3*pilotError P y := by
    rw [← integral_sub (empirical_integrable y a) (tail_supported Y hY)]
    exact abs_integral_le_integral_abs.trans hd
  change _ ∧ b + (∫ t in Ioi 0, Y.tailCount t) ≤ 8
  constructor
  · linarith only [hm,(abs_le.mp he).2,hp,hb]
  linarith only [hm,hb]

theorem objective_small (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hb : 0 < b)
    (hd : tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y)
    (hp : pilotError P y ≤ τ) (hobj : objective (empiricalTail y a) b ≤ τ) :
    objective (censored P a).tailCount b ≤ 7*τ := by
  let Y := censored P a
  have hh := objective_transfer (empirical_integrable y a) (empirical_nonneg y a)
    (empirical_antitone y a).measurable (tail_supported Y (censored_bounded P a hP))
    Y.tailCount_nonnegative Y.tailCount_antitone.measurable hb
  have h₀ : 0 ≤ tailDistance (empiricalTail y a) Y.tailCount := integral_nonneg fun _ => abs_nonneg _
  have hk := mul_le_mul_of_nonneg_right fraction_lt.le h₀
  change objective Y.tailCount b ≤ _
  change tailDistance (empiricalTail y a) Y.tailCount ≤ _ at hd
  linarith only [(abs_le.mp hh).1,hobj,hk,hd,hp]

end FreeOrder.Upper.Clock.TimeLaw
end
