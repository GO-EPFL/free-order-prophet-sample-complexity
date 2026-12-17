import FreeOrder.Upper.Terminal

/-! Choose the cutoff multiplier once, before the sample size, and then
make the pilot surplus sufficiently small. The same parameters control
all finite horizons. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace FreeOrder.Upper.Pooling
variable {N v : ℝ → ℝ} {b b₀ B ε A a η δ t x : ℝ}

def smallRemainder (B x : ℝ) := 2*x * (2+Real.log (4*B)-Real.log x)

lemma small_remainder_continuous (B : ℝ) : Continuous (smallRemainder B) := by
  have he : smallRemainder B = fun x => 2*x*(2+Real.log (4*B)) - 2*(x * Real.log x) := by
    funext x
    unfold smallRemainder
    ring
  rw [he]
  exact ((continuous_const.mul continuous_id).mul continuous_const).sub
    (continuous_const.mul Real.continuous_mul_log)

theorem exists_prefix (hb₀ : 0 < b₀) (B : ℝ) (hε : 0 < ε) :
    ∃ η ∈ Ioc (0:ℝ) 1, B*η ≤ b₀ ∧
      smallRemainder B (B*η) ≤ ε*b₀/4 ∧
      |referenceSurvival η - referenceSurvival 0| ≤ ε/4 := by
  have h₁ : Continuous (fun t : ℝ => B*t) := continuous_const.mul continuous_id
  have h₂ := (small_remainder_continuous B).comp h₁
  have h₃ : Continuous (fun t => |referenceSurvival t - referenceSurvival 0|) :=
    (reference_survival_continuous.sub continuous_const).abs
  have hf : ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioc (0:ℝ) 1 ∧ B*η ≤ b₀ ∧
      smallRemainder B (B*η) ≤ ε*b₀/4 ∧
      |referenceSurvival η - referenceSurvival 0| ≤ ε/4 := by
    have h₁' : ∀ᶠ t in 𝓝 (0:ℝ), B*t < b₀ :=
      h₁.continuousAt.eventually (gt_mem_nhds (by simpa using hb₀))
    have h₂' : ∀ᶠ t in 𝓝 (0:ℝ), smallRemainder B (B*t) < ε*b₀/4 :=
      h₂.continuousAt.eventually (gt_mem_nhds (by
        simp only [Function.comp_apply,mul_zero,smallRemainder,zero_mul]; positivity))
    have h₃' : ∀ᶠ t in 𝓝 (0:ℝ), |referenceSurvival t - referenceSurvival 0| < ε/4 :=
      h₃.continuousAt.eventually (gt_mem_nhds (by simp; positivity))
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      h₁'.filter_mono nhdsWithin_le_nhds,h₂'.filter_mono nhdsWithin_le_nhds,
      h₃'.filter_mono nhdsWithin_le_nhds] with t ht h1 h2 h3 h4
    exact ⟨⟨ht,le_of_lt h1⟩,h2.le,h3.le,h4.le⟩
  exact hf.exists

theorem terminal_limit (hb₀ : 0 < b₀) (hB : 0 < B) (hε : 0 < ε) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A ≥ A₀, ∃ τ : ℝ, 0 < τ ∧
      ∀ N v : ℝ → ℝ, ∀ b a : ℝ,
      IntegrableOn N (Ioi 0) → (∀ t, 0 ≤ N t) → Antitone N →
      b₀ ≤ b → Continuous v → v 0 = 0 →
      (∀ u, HasDerivAt v (comparisonRate N b (v u)) u) →
      (∀ u, elapsedTime (comparisonRate N b) (v u) = u) →
      b + (∫ u in Ioi 0, N u) ≤ B →
      0 < a → (∀ t ∈ Ioc 0 a, N t = N 0) → a = A * surplus N b (v 1) →
      surplus N b (v 1) ≤ τ →
      |flowSurvival N v 0 - (1-Cert.IID.Scalar.fraction)| ≤ ε := by
  obtain ⟨η,hη,hx,hj,hq⟩ := exists_prefix hb₀ B hε
  let A₀ := 32*B/(ε*b₀/4)
  have ha₀ : 0 < A₀ := by unfold A₀; positivity
  refine ⟨A₀,ha₀,?_⟩
  intro A hA
  have ha := ha₀.trans_le hA
  have hδ : 0 < ε/8 := by positivity
  have hη₀ := hη.1
  refine ⟨min (B*η/A) (tolerance b₀ η (ε/8)),
    lt_min (by positivity) (tolerance_pos hb₀ hη hδ),?_⟩
  intro N v b a hN hn hm hb hv hz hd he hmass ha' hflat hroot hF
  have hp := hb₀.trans_le hb
  have hcut : a ≤ B*η := by
    rw [hroot,mul_comm]
    exact (le_div_iff₀ ha).mp (hF.trans (min_le_left _ _))
  have hs := (errors_small hb₀ hb hB hη hδ (hF.trans (min_le_right _ _))).1
  have hterm := terminal_bound hN hn hm hp hv hz hd he hmass ha' hflat ha hroot
    hη hδ hcut (hx.trans hb)
  have hlarge : 32*B/A ≤ ε*b₀/4 := by
    rw [div_le_iff₀ ha,mul_comm (ε*b₀/4)]
    have hh := (div_le_iff₀ (by positivity : 0 < ε*b₀/4)).mp hA
    linarith only [hh]
  have hmain : (32*B/A + smallRemainder B (B*η))/b ≤ ε/2 := by
    rw [div_le_iff₀ hp]
    linarith only [hlarge,hj,mul_le_mul_of_nonneg_left hb hε.le]
  unfold smallRemainder at hmain
  linarith only [hmain,hq,hs,hterm]

end FreeOrder.Upper.Pooling
end
