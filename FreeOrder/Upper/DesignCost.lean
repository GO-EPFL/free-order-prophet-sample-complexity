import FreeOrder.Upper.DesignChoice

/-! Paying for censoring and pooling. A quarter of the surplus and
seven eighths of the uniform quadratic margin remain available. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock.Design
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main TimeLaw
local notation "C₀" => Cert.IID.Scalar.fraction
variable {l a b F f d : ℝ} (D : Design l)
variable {n k : ℕ} (P : Instance n) (y : Reservoir n k)

def pilotPenalty := 72*cutoffPenalty l*D.A^2

lemma x_le_one : D.x ≤ 1 := by
  rw [D.x_eq]
  linarith only [D.hη.2]

lemma cutoff_size (hl₁ : l ≤ 1) (hroot : a = D.A*f) (hf : f ≤ D.τ) :
    2*a ≤ D.x ∧ 2*a ≤ l*D.η/4 ∧ 2*a < 1 := by
  have hu : 2*a ≤ l*D.η/8 := by
    linarith only [hroot,D.cutoff,mul_le_mul_of_nonneg_left hf D.hA.le]
  have hη := D.hη.1
  have hl := D.hl
  refine ⟨?_,hu.trans (by linarith only [mul_pos hl hη]),?_⟩
  · rw [D.x_eq]
    linarith only [hu,mul_le_mul_of_nonneg_right hl₁ hη.le,hη]
  exact hu.trans_lt (by linarith only [D.hη.2,mul_le_mul_of_nonneg_right hl₁ hη.le])

lemma cutoff_charge (hroot : a = D.A*f) (hd : |f-F| ≤ 6*d)
    (hF : F ∈ Icc 0 (7*D.τ)) :
    2*a*(K₀ l*(2*a+Real.sqrt F)) ≤ F/2 + D.pilotPenalty*d^2 := by
  have hl := D.hl
  have hL : 0 < cutoffPenalty l := by unfold cutoffPenalty K₀; positivity
  have hs := (mul_le_mul_of_nonneg_left hF.2 (show 0 ≤ 8*cutoffPenalty l*D.A^2 by positivity)).trans D.charge
  have hu := cutoff_square hL hroot hd hs hF.1
  have hv := sq_nonneg (2*K₀ l*a-Real.sqrt F/2)
  unfold pilotPenalty
  unfold cutoffPenalty at hu ⊢
  linarith only [hu,hv,Real.sq_sqrt hF.1]

theorem low_loss (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (ha : 0 ≤ a)
    (hb : b ∈ Icc l (1/4)) (hroot : a = D.A*objective (empiricalTail y a) b)
    (hd : tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y)
    (hobj : objective (empiricalTail y a) b ≤ D.τ)
    (hpilot : pilotError P y ≤ D.τ) (hμ : ∀ i, moment P i ≤ D.τ) :
    let Y := censored P a
    let F := objective Y.tailCount b
    C₀*(P.expectedMaximum-poissonMaximum Y) ≤
      3*F/4 + D.pilotPenalty*(pilotError P y)^2 + K₂ l*cappedMass Y D.x +
      C₀*(∫ t in Icc D.x 1, poissonCDF Y t * (∑ i, (tail Y t i)^2)/2) +
      D.κ/8*squareMass P := by
  intro Y F
  have hl := D.hl
  have hb' := hl.trans_le hb.1
  have hY := censored_bounded P a hP
  have hi := tail_supported Y hY
  have hn := Y.tailCount_nonnegative
  have hm := Y.tailCount_antitone
  have hv := (threshold_flow hi hn hb').2.2.2.1 1
  have hF : 0 ≤ F := (entropy_comparison hi hn hm.measurable hb' hv).1
  have hu := objective_small P y hP hb' hd hpilot hobj
  have he := objective_transfer (empirical_integrable y a) (empirical_nonneg y a)
    (empirical_antitone y a).measurable hi hn hm.measurable hb'
  have hcost := D.cutoff_charge hroot (d:=pilotError P y) (F:=F)
    (he.trans ((mul_le_mul (add_le_add le_rfl fraction_lt.le) hd
      (integral_nonneg fun _ => abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1+1)).trans_eq
      (by ring))) ⟨hF,hu⟩
  have hK : 0 < K₀ l := by unfold K₀; positivity
  have hlow (t : ℝ) (ht : t ∈ Icc 0 D.x) :
      poissonCDF Y t ≤ K₀ l*(t+Real.sqrt F) := by
    have hkb : 8*(1+2/b) ≤ K₀ l := by
      unfold K₀
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (div_le_div_of_nonneg_left (by norm_num) hl hb.1)) (by norm_num)
    exact (low_cdf hi hn hm hb' hv ht.1).trans
      (mul_le_mul_of_nonneg_right hkb (add_nonneg ht.1 (Real.sqrt_nonneg _)))
  have hpool := censor_and_pool P hP ha D.x_pos (D.cutoff_size (hb.1.trans (hb.2.trans (by norm_num))) hroot hobj).1 D.x_le_one
    D.hτ.le hμ hK.le hF hlow
  have hpaid := mul_le_mul_of_nonneg_left hpool fraction_pos.le
  have hc := mul_le_of_le_one_left
    (show 0 ≤ 2*a*(K₀ l*(2*a+Real.sqrt F)) by positivity) fraction_lt.le
  have hf := mul_le_of_le_one_left (show 0 ≤ F/4 by positivity) fraction_lt.le
  have hk := mul_le_mul_of_nonneg_right D.coefficient
    (show 0 ≤ cappedMass Y D.x from Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hτ : D.τ/(2*D.x^3) ≤ D.κ/8 := by
    have := D.x_pos
    rw [div_le_iff₀ (by positivity : 0 < 2*D.x^3)]
    linarith only [D.mass]
  have x0 := D.x_pos
  have hQ := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left
    (div_nonneg D.hτ.le (by positivity : 0 ≤ 2*D.x^3)) fraction_lt.le).trans hτ)
      (squareMass_nonneg P)
  linarith only [hpaid,hc,hf,hk,hQ,hcost]

end FreeOrder.Upper.Clock.Design
end
