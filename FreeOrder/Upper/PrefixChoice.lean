import FreeOrder.Upper.TrainedModel

/-! Choice of the discarded suffix. The loss off the tilted prefix
has coefficient at most q times its length. -/
noncomputable section
open Set Filter
open scoped Topology
namespace FreeOrder.Upper.Clock
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main TimeLaw
variable {l u v p q κ ξ : ℝ}

theorem choose_prefix (hl : 0 < l) (hu : 0 < u) (hv : 0 < v)
    (hκ : 0 < κ) (hξ : 0 < ξ) (hp : p*6 ≤ ξ/8) (q : ℝ) :
    ∃ η ∈ Ioo (0:ℝ) u, η ≤ 1/100 ∧ 16*η ≤ v ∧ 16*η ≤ l ∧
      q*(16*η) ≤ 1 ∧ η*q ≤ κ/8 ∧ p*6+q*smallRemainder 8 (16*η) ≤ ξ/4 := by
  have hs (f : ℝ → ℝ) (hf : Continuous f) {b : ℝ} (h : f 0 < b) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), f t < b :=
    (hf.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have hc : Continuous (fun t : ℝ => p*6+q*smallRemainder 8 (16*t)) :=
    continuous_const.add (continuous_const.mul
      ((small_remainder_continuous 8).comp (continuous_const.mul continuous_id)))
  have hr : p*6+q*smallRemainder 8 (16*0) < ξ/4 := by
    simp only [smallRemainder,mul_zero,zero_mul,add_zero]
    linarith only [hξ,hp]
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) u ∧ t ≤ 1/100 ∧ 16*t ≤ v ∧ 16*t ≤ l ∧
      q*(16*t) ≤ 1 ∧ t*q ≤ κ/8 ∧ p*6+q*smallRemainder 8 (16*t) ≤ ξ/4 := by
    filter_upwards [self_mem_nhdsWithin,hs id continuous_id hu,
      hs id continuous_id (by norm_num : id (0:ℝ) < 1/100),
      hs (fun t => 16*t) (continuous_const.mul continuous_id) (by simpa using hv),
      hs (fun t => 16*t) (continuous_const.mul continuous_id) (by simpa using hl),
      hs (fun t => q*(16*t)) (by fun_prop) (by simp : q*(16*0) < 1),
      hs (fun t => t*q) (by fun_prop) (by simp; positivity : (0:ℝ)*q < κ/8),
      hs _ hc hr] with t ht h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨⟨ht,h₁⟩,h₂.le,h₃.le,h₄.le,h₅.le,h₆.le,h₇.le⟩
  exact h.exists

lemma choose_reserve (hq : 0 < q) (hξ : 0 < ξ) :
    ∃ p ∈ Ioc (0:ℝ) q, p*6 ≤ ξ/8 := by
  refine ⟨min q (ξ/48),⟨by positivity,min_le_left _ _⟩,?_⟩
  linarith only [min_le_right q (ξ/48)]

lemma choose_projection {η : ℝ} (hη : η ∈ Ico (0:ℝ) 1) :
    ∃ ζ > 0, |ζ| * (projectionNorm η*2) ≤ 1/5 := by
  have hp := zero_lt_one.trans_le (projectionNorm_one hη)
  refine ⟨(1/5)/(projectionNorm η*2),by positivity,?_⟩
  rw [abs_of_pos (by positivity : 0 < (1/5)/(projectionNorm η*2)),div_mul_cancel₀ _ (by positivity)]

end FreeOrder.Upper.Clock
end
