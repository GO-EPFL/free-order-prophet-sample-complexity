import FreeOrder.Upper.MinSelector
import FreeOrder.Upper.TerminalLimit

/-! A measurable cutoff even when the post-censor gap is nonmonotone.
One searches over the fixed interval [0,1], retaining the first zero.
For small input gaps the crossing occurs by twice the initial scale. -/
noncomputable section
open Set MeasureTheory
namespace FreeOrder.Upper.Selector
variable {A K t : ℝ} {Ω : Type*} [MeasurableSpace Ω]

theorem crossing_scale (hA : 0 < A) (hK : 0 < K) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioc 0 t₀, 2*A*t ≤ 1 ∧
      t + K*(2*A*t)*(2*A*t+Real.sqrt t) ≤ 2*t := by
  let u := 1/(4*K*A)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨min (1/(2*A)) (min (u/(2*A)) (u^2)),by positivity,?_⟩
  intro t ht
  obtain ⟨ht₀,ht₁⟩ := ht
  have h1 := (le_div_iff₀ (by positivity : 0 < 2*A)).mp (ht₁.trans (min_le_left _ _))
  have h2 := (le_div_iff₀ (by positivity : 0 < 2*A)).mp
    (ht₁.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 := (Real.sqrt_le_iff.mpr ⟨hu.le,ht₁.trans ((min_le_right _ _).trans (min_le_right _ _))⟩)
  have h4 : 2*A*t + Real.sqrt t ≤ 2*u := by linarith only [h2,h3]
  have he : K*(2*A*t)*(2*u) = t := by unfold u; field_simp; norm_num
  exact ⟨by linarith only [h1],by
    linarith only [he,mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ K*(2*A*t))]⟩

theorem crossing_exists {F : ℝ → ℝ} (hA : 0 < A)
    (hc : ContinuousOn F (Icc 0 1)) (hpos : 0 < F 0)
    (hsmall : 2*A*F 0 ≤ 1) (hbound : F (2*A*F 0) ≤ 2*F 0) :
    ∃ x ∈ Icc (0:ℝ) (2*A*F 0), x - A*F x = 0 := by
  have ht : 0 < 2*A*F 0 := by positivity
  have hsub : Icc (0:ℝ) (2*A*F 0) ⊆ Icc 0 1 := Icc_subset_Icc_right hsmall
  have h := intermediate_value_Icc ht.le
    (continuousOn_id.sub (continuousOn_const.mul (hc.mono hsub))
      : ContinuousOn (fun x => x-A*F x) (Icc 0 (2*A*F 0)))
  exact h (show (0:ℝ) ∈ Icc (0-A*F 0) (2*A*F 0-A*F (2*A*F 0)) from
    ⟨sub_nonpos.mpr (mul_pos hA hpos).le,by
      linarith only [mul_le_mul_of_nonneg_left hbound hA.le]⟩)

theorem cutoff_selector (hA : 0 < A) (hK : 0 < K)
    {F : Ω → ℝ → ℝ} (hc : ∀ ω, ContinuousOn (F ω) (Icc 0 1))
    (hm : ∀ x ∈ Icc (0:ℝ) 1, Measurable (fun ω => F ω x)) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ a : Ω → ℝ, Measurable a ∧
      (∀ ω, a ω ∈ Icc (0:ℝ) 1) ∧
      ∀ ω, F ω 0 ∈ Ioc 0 t₀ →
      (∀ x ∈ Icc (0:ℝ) 1, F ω x ≤ F ω 0 + K*x*(x + Real.sqrt (F ω 0))) →
      a ω ∈ Ioc 0 (2*A*F ω 0) ∧ a ω = A*F ω (a ω) ∧ F ω (a ω) ≤ 2*F ω 0 ∧
      ∀ y ∈ Icc (0:ℝ) 1, y = A*F ω y → a ω ≤ y := by
  obtain ⟨t₀,hpos,hsmall⟩ := crossing_scale hA hK
  let G := fun ω x => x - A * F ω x
  have hg (ω : Ω) : ContinuousOn (G ω) (Icc 0 1) :=
    continuousOn_id.sub (continuousOn_const.mul (hc ω))
  obtain ⟨a,ha,hs⟩ := first_zero isCompact_Icc (nonempty_Icc.mpr zero_le_one)
    hg (fun x hx => measurable_const.sub (measurable_const.mul (hm x hx)))
  refine ⟨t₀,hpos,a,ha,fun ω => (hs ω).1,?_⟩
  intro ω ht hbound
  obtain ⟨hs₁,hs₂⟩ := hsmall _ ht
  have ht₀ := ht.1
  obtain ⟨u,hu,hzero⟩ := crossing_exists hA (hc ω) ht₀ hs₁
    ((hbound _ ⟨by positivity,hs₁⟩).trans hs₂)
  have hmem : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans hs₁⟩
  have hr := (hs ω).2 ⟨u,hmem,hzero⟩
  have he : a ω = A*F ω (a ω) := sub_eq_zero.mp hr.1.2
  have hne : a ω ≠ 0 := by
    intro hz
    rw [hz] at he
    exact (mul_pos hA ht₀).ne he
  have hle : a ω ≤ 2*A*F ω 0 := (hr.2 ⟨hmem,hzero⟩).trans hu.2
  refine ⟨⟨lt_of_le_of_ne (hs ω).1.1 hne.symm,hle⟩,he,?_,?_⟩
  · exact le_of_mul_le_mul_left (by linarith only [hle,he]) hA
  · exact fun y hy he' => hr.2 ⟨hy,sub_eq_zero.mpr he'⟩

end FreeOrder.Upper.Selector
end
