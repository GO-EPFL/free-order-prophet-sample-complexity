import FreeOrder.Upper.RealizedReward

/-! A numerical error bound in units of the squared row mean. All
coefficients depend on the chosen design, independently of the horizon. -/
noncomputable section
open MeasureTheory Set
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main
namespace FreeOrder.Upper.Clock.Design
variable {l : ℝ} (D : Design l)
def floor := l*D.η/4
def maxRate := 1/(l/2)+intensityError (l/2) D.K
def tailError := 2/l*(1/D.floor)
def tiltError := 4/5*D.tailError+D.K*(1/D.floor)
def coeffError := D.tiltError+intensityError (l/2) D.K+D.tailError
def valueError := D.maxRate+1+2/D.floor
def sizeBound := 2*D.K+D.maxRate+D.coeffError
def lossFactor := D.coeffError+D.K^2+D.sizeBound*D.valueError

lemma floor_pos : 0 < D.floor := by
  have := D.hl
  have := D.hη.1
  unfold floor
  positivity
lemma rate_pos : 0 < D.maxRate := by
  have := D.hl
  have := D.positive_K
  unfold maxRate intensityError
  positivity
lemma coeff_pos : 0 < D.coeffError := by
  have := D.hl
  have := D.positive_K
  have := D.floor_pos
  unfold coeffError tiltError tailError intensityError
  positivity
lemma factor_pos : 0 < D.lossFactor := by
  have := D.positive_K
  have := D.coeff_pos
  have := D.rate_pos
  have := D.floor_pos
  unfold lossFactor sizeBound valueError
  positivity

def precision := min 1 (min D.floor (D.κ/8 / D.lossFactor))
lemma precision_pos : 0 < D.precision :=
  lt_min zero_lt_one (lt_min D.floor_pos (div_pos (div_pos D.hκ.1 (by norm_num)) D.factor_pos))

variable {ε m u q c d ρ r h L W A x y v : ℝ}
lemma point_bound (he : ε ∈ Icc 0 D.precision) (hm : m ∈ Icc 0 ε)
    (hu : u ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) (hrm : r ≤ D.K*m)
    (hρ : ρ ∈ Icc (0:ℝ) 2) (htilt : |ρ-1| ≤ D.K*m)
    (hq : q = u*(1-c-d)) (hh : h ∈ Icc 0 m) (hL : 0 ≤ L)
    (hpay : x-y*v = (1-r)*ρ*(h-L))
    (hs : |ρ-1+(c+d)-r| ≤ (2*D.K+D.maxRate)*m)
    (ha : |ρ-1+(c+d)-r-A| ≤ D.coeffError*ε*m)
    (hw : |u*h-W| ≤ D.valueError*ε*m) :
    W*A - D.κ/8*m^2 - 2*L ≤ u*(x-y*v)-q*h := by
  have hε := he.1
  have hε₁ := he.2.trans (min_le_left _ _)
  have h₀ := hm.1
  have hK := D.positive_K
  have hC := D.coeff_pos
  have hA : |A| ≤ D.sizeBound*m := by
    have h1 := abs_sub_le A (ρ-1+(c+d)-r) 0
    rw [sub_zero,sub_zero,abs_sub_comm A] at h1
    have hc' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le hε₁) h₀
    unfold sizeBound
    linarith only [h1,ha,hs,hc']
  have hcross : |r*(ρ-1)| ≤ D.K^2*ε*m := by
    rw [abs_mul,abs_of_nonneg hr.1]
    refine (mul_le_mul hrm htilt (abs_nonneg _) (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm.2 h₀) (sq_nonneg D.K)
    linarith only [h]
  have hprod : q = u*(1-0-(c+d)) := by rw [hq]; ring
  have hstep := row_on_prefix hu hr hρ (le_refl (0:ℝ)) hprod hh hL hpay ha hcross hw hA
  have hx := (le_div_iff₀ D.factor_pos).mp
    (he.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hm' := mul_le_mul_of_nonneg_right hx (sq_nonneg m)
  unfold lossFactor at hm'
  linarith only [hstep,hm']

lemma scaled_hazard {b : ℝ} (hb : l ≤ b) (he : 0 ≤ ε) (hm : 0 ≤ m) :
    (2*ε/b)*(m/(b*D.η/4)) ≤ D.tailError*ε*m := by
  have hl := D.hl
  have h := D.hη.1
  have hf : D.floor ≤ b*D.η/4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb h.le) (by norm_num)
  refine (mul_le_mul (div_le_div_of_nonneg_left (by positivity) hl hb)
    (div_le_div_of_nonneg_left hm D.floor_pos hf) (by have := hl.trans_le hb; positivity)
    (by positivity)).trans_eq ?_
  unfold tailError
  ring

lemma scaled_excess {b : ℝ} (hb : l ≤ b) (he : 0 ≤ ε) (hm : 0 ≤ m) :
    2*(m*(ε/(b*D.η/4))) ≤ (2/D.floor)*ε*m := by
  have hf : D.floor ≤ b*D.η/4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb D.hη.1.le) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left he D.floor_pos hf) hm) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end FreeOrder.Upper.Clock.Design
end
