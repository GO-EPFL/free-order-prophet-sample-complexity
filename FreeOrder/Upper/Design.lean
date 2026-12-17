import FreeOrder.Upper.PrefixChoice

/-! All parameters of the order and reserve rules are fixed before
choosing the horizon or the number of samples. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main TimeLaw
local notation "C₀" => Cert.IID.Scalar.fraction

def K₀ (l : ℝ) := 8*(1+2/l)
def K₂ (l : ℝ) := K₀ l + 4*(K₀ l)^2
def cutoffPenalty (l : ℝ) := 4*K₀ l + 4*(K₀ l)^2

structure Design (l : ℝ) where
  q : ℝ
  e : ℝ
  ξ : ℝ
  p : ℝ
  κ : ℝ
  η : ℝ
  x : ℝ
  ζ : ℝ
  m : ℕ
  δ : ℝ
  K : ℝ
  A : ℝ
  τ : ℝ
  ε : ℝ
  hl : 0 < l
  hq : 0 < q
  he : 0 < e
  hξ : 0 < ξ
  hp : p ∈ Ioc (0:ℝ) q
  hκ : κ ∈ Ioc (0:ℝ) 1
  hη : η ∈ Ioc (0:ℝ) (1/100)
  x_eq : x = 16*η
  hx : x ≤ l
  hqx : q*x ≤ 1
  hηq : η*q ≤ κ/8
  hz : 0 < ζ
  hζ : |ζ| * (projectionNorm η*2) ≤ 1/5
  hm : 0 < m
  hδ : δ ∈ Ioc (0:ℝ) 1
  hK : 2/5/l+2*(|ζ| *m)*projectionNorm η ≤ K
  hqK : q ≤ K
  hA : 0 < A
  limits : InspectionLimits l η K ξ p q x A τ ε
  split : terminalCoefficient-e ≤ terminalSplit ξ*(1-C₀-ξ/2)
  cutoff : 4*A*τ ≤ l*η/4
  charge : 8*cutoffPenalty l*A^2*(7*τ) ≤ 1
  mass : τ ≤ κ*x^3/4
  score : ∀ s ∈ Icc (0:ℝ) τ, ∀ z ∈ admissible l x,
    κ ≤ elevatedScore η x p q e (K₂ l) (ζ*amplification m s) δ z

namespace Design
variable {l : ℝ} (D : Design l)

lemma hτ : 0 < D.τ := D.limits.positive
lemma x_pos : 0 < D.x := by rw [D.x_eq]; exact mul_pos (by norm_num) D.hη.1
lemma positive_K : 0 < D.K := D.hq.trans_le D.hqK
lemma prefix_mem : D.η ∈ Ico (0:ℝ) 1 := ⟨D.hη.1.le,D.hη.2.trans_lt (by norm_num)⟩
include D in
lemma coefficient : C₀*(K₀ l+4*(K₀ l)^2) ≤ K₂ l := by
  have := D.hl
  exact mul_le_of_le_one_left (by unfold K₀; positivity) fraction_lt.le

end Design
end FreeOrder.Upper.Clock
end
