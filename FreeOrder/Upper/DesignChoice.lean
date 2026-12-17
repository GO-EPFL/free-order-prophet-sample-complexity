import FreeOrder.Upper.Design

/-! Existence and refinement of the parameters. The final cutoff
tolerance can be made arbitrarily small without changing the learner. -/
noncomputable section
open Set Filter MeasureTheory FreeOrder.Model FreeOrder.Statistics
open scoped Topology
namespace FreeOrder.Upper.Clock
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main TimeLaw
variable {l K ξ p q κ x η ζ A τ ε d : ℝ}

lemma refine_limits (hl : 0 < l) (hK : 0 ≤ K) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (h : InspectionLimits l η K ξ p q x A τ ε) (hd : d ∈ Ioc (0:ℝ) τ) :
    InspectionLimits l η K ξ p q x A d ε := by
  have he : 0 ≤ inspectionCost l K := by
    unfold inspectionCost productError intensityError
    positivity
  refine ⟨hd.1,hd.2.trans h.small,
    (mul_le_mul_of_nonneg_left hd.2 (by positivity)).trans h.path,
    (mul_le_mul_of_nonneg_left hd.2 hA).trans h.cutoff,
    (mul_le_mul_of_nonneg_left hd.2 hK).trans h.means,
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd.2 (by norm_num)) hK).trans h.caps,
    (mul_le_mul_of_nonneg_left hd.2 he).trans h.error,?_,h.reach,h.factor,?_,?_⟩
  · exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hd.2 he) le_rfl)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hd.2 (by norm_num))) hq))).trans h.terminal
  · intro N b hb hi hn hm hs hB ho
    exact h.prefix_limit N b hb hi hn hm hs hB (ho.trans (mul_le_mul_of_nonneg_left hd.2 (by norm_num)))
  intro N b hb a ha hi hn hm hB hf hr ho
  exact h.terminal_limit N b hb a ha hi hn hm hB hf hr (ho.trans hd.2)

private lemma final_scale (hl : 0 < l) (hη : 0 < η) (hκ : 0 < κ) (hx : 0 < x)
    (hd : 0 < d) (ht : 0 < τ) (A : ℝ) :
    ∃ r ∈ Ioc (0:ℝ) τ, r ≤ d ∧ 4*A*r ≤ l*η/4 ∧
      8*cutoffPenalty l*A^2*(7*r) ≤ 1 ∧ r ≤ κ*x^3/4 := by
  have hs (f : ℝ → ℝ) (hf : Continuous f) {b : ℝ} (h : f 0 < b) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), f t < b :=
    (hf.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have h : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) τ ∧ r ≤ d ∧ 4*A*r ≤ l*η/4 ∧
      8*cutoffPenalty l*A^2*(7*r) ≤ 1 ∧ r ≤ κ*x^3/4 := by
    filter_upwards [self_mem_nhdsWithin,hs id continuous_id ht,hs id continuous_id hd,
      hs (fun r => 4*A*r) (by fun_prop) (by simp; positivity : 4*A*0 < l*η/4),
      hs (fun r => 8*cutoffPenalty l*A^2*(7*r)) (by fun_prop)
        (by simp : 8*cutoffPenalty l*A^2*(7*0) < 1),
      hs id continuous_id (by simp; positivity : id (0:ℝ) < κ*x^3/4)] with r hr h₁ h₂ h₃ h₄ h₅
    exact ⟨⟨hr,h₁.le⟩,h₂.le,h₃.le,h₄.le,h₅.le⟩
  exact h.exists

namespace Design

theorem exists_design (hl : 0 < l) : Nonempty (Design l) := by
  let q := 2*(2*K₂ l+1)/terminalCoefficient
  have ht := terminal_positive
  have h₂ : 0 ≤ K₂ l := by unfold K₂ K₀; positivity
  have hq : 0 < q := by unfold q; positivity
  have hpay : 2*K₂ l+1 ≤ terminalCoefficient*q/2 := by
    unfold q
    rw [mul_div_cancel₀ _ ht.ne']
    linarith
  obtain ⟨e,u,v,he,hu,hv,hscore⟩ := positive_elevated h₂ hq hl hpay
  obtain ⟨ξ,hξ,hsplit⟩ := terminalSplit_margin he
  obtain ⟨p,hp,hp'⟩ := choose_reserve hq hξ
  obtain ⟨k,hk,hchoose⟩ := hscore p hp
  let κ := min k 1
  have hκ : κ ∈ Ioc (0:ℝ) 1 := ⟨lt_min hk zero_lt_one,min_le_right _ _⟩
  obtain ⟨η,hη,hη',hxv,hxl,hqx,hηq,hsmall⟩ := choose_prefix hl hu hv hκ.1 hξ hp' q
  let x := 16*η
  have hx : η < x := by unfold x; linarith only [hη.1]
  have hx' := hη.1.trans hx
  have hη₀ : η ∈ Ico (0:ℝ) 1 := ⟨hη.1.le,hη'.trans_lt (by norm_num)⟩
  obtain ⟨ζ,hz,hζ⟩ := choose_projection hη₀
  obtain ⟨m,hm,w,hw,hh⟩ := hchoose η hη x ⟨hx,hxv⟩ e ⟨he.le,le_rfl⟩ ζ hz
  let δ := min 1 (w/2)
  have hδ : δ ∈ Ioc (0:ℝ) 1 := ⟨lt_min zero_lt_one (half_pos hw),min_le_left _ _⟩
  have hδ' : |δ| < w := by
    rw [abs_of_pos hδ.1]
    exact (min_le_right _ _).trans_lt (half_lt_self hw)
  obtain ⟨d,hd,hamp⟩ := amplitude_window m ζ hw
  let K := max q (2/5/l+2*(|ζ| *m)*projectionNorm η)
  have hqK : q ≤ K := le_max_left _ _
  obtain ⟨A,hA,hlim⟩ := inspection_limits hl ⟨hη.1,hη₀.2.le⟩ hξ hx' hsmall K
  obtain ⟨τ,ε,hlm⟩ := hlim A le_rfl
  obtain ⟨r,hr,hrd,hrc,hrp,hrm⟩ := final_scale hl hη.1 hκ.1 hx' hd hlm.positive A
  have hr' := refine_limits hl (hq.le.trans hqK) hq.le hA.le hlm hr
  refine ⟨⟨q,e,ξ,p,κ,η,x,ζ,m,δ,K,A,r,ε,hl,hq,he,hξ,hp,hκ,⟨hη.1,hη'⟩,rfl,hxl,
    hqx,hηq,hz,hζ,hm,hδ,le_max_right _ _,hqK,hA,hr',hsplit,hrc,hrp,hrm,?_⟩⟩
  intro s hs z hzs
  exact (min_le_left _ _).trans (hh _ _ (hamp s ⟨hs.1,hs.2.trans hrd⟩) hδ' z hzs).le

end Design
end FreeOrder.Upper.Clock
end
