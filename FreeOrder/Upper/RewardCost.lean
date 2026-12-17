import FreeOrder.Upper.RewardTarget

/-! Absorb the deployment loss and the cost of censoring in one
quadratic error term. The coefficient is fixed by the design. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock.Design
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main TimeLaw
local notation "C₀" => Cert.IID.Scalar.fraction
variable {l b L M E d : ℝ} (D : Design l)

def deploymentPenalty (l : ℝ) := 2*(8/l)*(72/l^2+2)*6

def rewardPenalty := D.pilotPenalty+deploymentPenalty l

lemma pilotPenalty_pos : 0 < D.pilotPenalty := by
  have := D.hl
  have := D.hA
  unfold pilotPenalty cutoffPenalty K₀
  positivity

lemma rewardPenalty_pos : 0 < D.rewardPenalty := by
  have := D.hl
  have := D.pilotPenalty_pos
  unfold rewardPenalty deploymentPenalty
  positivity

lemma quadratic_loss (hl : 0 < l) (hb : l ≤ b) (hM : M ∈ Icc (0:ℝ) 6)
    (hL : L ≤ (8/b)*(72*E^2/b^2+2*d^2)*M) :
    2*L ≤ deploymentPenalty l*(E^2+d^2) := by
  have hp := hl.trans_le hb
  have hu : 72*E^2/b^2 ≤ 72/l^2*(E^2+d^2) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hl.le hb 2)).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  have hv : 2*d^2 ≤ 2*(E^2+d^2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by norm_num)
  have hh := mul_le_mul (mul_le_mul (div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 8) hl hb) (add_le_add hu hv) (by positivity) (by positivity))
    hM.2 hM.1 (by positivity)
  exact (mul_le_mul_of_nonneg_left (hL.trans hh) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by unfold deploymentPenalty; ring)

lemma joint_penalty (hb : l ≤ b) (hM : M ∈ Icc (0:ℝ) 6)
    (hL : L ≤ (8/b)*(72*E^2/b^2+2*d^2)*M) :
    D.pilotPenalty*E^2 + 2*L ≤ D.rewardPenalty*E^2 + D.rewardPenalty*d^2 := by
  unfold rewardPenalty
  linarith only [quadratic_loss D.hl hb hM hL,mul_nonneg D.pilotPenalty_pos.le (sq_nonneg d)]

variable {n k : ℕ} (P : Instance n) (y : Reservoir n k) {a θ R T : ℝ}

theorem absorb (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hM : P.totalFirstMoment ≤ 6)
    (ha : 0 ≤ a) (hb : b ∈ Icc l (1/4)) (hroot : a = D.A*objective (empiricalTail y a) b)
    (hd : tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y)
    (hobj : objective (empiricalTail y a) b ≤ D.τ)
    (hpilot : pilotError P y ≤ D.τ) (hμ : ∀ i, moment P i ≤ D.τ)
    (hL : deployedLoss P y a b θ ≤
      (8/b)*(72*(pilotError P y)^2/b^2+2*(θ-1)^2)*P.totalFirstMoment)
    (hpay : let Y := censored P a
      threshold Y.tailCount b 1 + D.κ/2*squareMass P +
        C₀*(∫ t in Icc D.x 1, poissonCDF Y t * (∑ i, (tail Y t i)^2)/2) +
        K₂ l*cappedMass Y D.x - 2*deployedLoss P y a b θ ≤ R+b*T) :
    C₀*P.expectedMaximum + D.κ/4*squareMass P - D.rewardPenalty*(pilotError P y)^2 -
      D.rewardPenalty*(θ-1)^2 + b*(C₀-T) ≤ R := by
  let Y := censored P a
  have hY := censored_bounded P a hP
  have hN := tail_supported Y hY
  have hn := Y.tailCount_nonnegative
  have hF := (entropy_comparison hN hn Y.tailCount_antitone.measurable
    (D.hl.trans_le hb.1) ((threshold_flow hN hn (D.hl.trans_le hb.1)).2.2.2.1 1)).1
  have hpool := D.low_loss P y hP ha hb hroot hd hobj hpilot hμ
  have hJ := D.joint_penalty hb.1 ⟨Finset.sum_nonneg fun i _ =>
    integral_nonneg_of_ae (P.nonnegative i),hM⟩ hL
  have hq := mul_nonneg D.hκ.1.le (squareMass_nonneg P)
  dsimp only [objective,surplus,Y] at hpay hpool hF
  rw [poissonValue_eq _ hY] at hF hpool
  linarith only [hpool,hpay,hJ,hF,hq]

theorem estimate_of_target (h : D.RewardTarget) : FreeOrder.Upper.Small.Near.Estimate D := by
  obtain ⟨τ,hτ,hmain⟩ := h
  refine ⟨D.rewardPenalty,τ,D.rewardPenalty_pos,hτ.1,?_⟩
  intro n m S _ T ν _ B P y a b θ hP hT H hM hμ hpilot hθ ha hroot hobj hd hL _ hr _ L hterminal
  have hh := hmain B P y hP hT H hM hμ hpilot hθ ha hroot hobj hd hr hterminal
  exact D.absorb P y hP.1 hM ha.le H.hb hroot hd (hobj.trans hτ.2) (hpilot.trans hτ.2)
    (fun i => (hμ i).trans hτ.2) hL hh

end FreeOrder.Upper.Clock.Design
end
