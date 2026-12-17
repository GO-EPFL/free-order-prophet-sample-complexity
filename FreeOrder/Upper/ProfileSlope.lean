import FreeOrder.Upper.ProfileFamily
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Monotone

/-! The tail of a normalized law is a supporting slope of its excess
curve, with the sign reversed. At a smooth limiting level that slope
is unique, even for a sequence with atoms at the moving level. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace FreeOrder.Upper.Pooling

def SupportsTail (f : ℝ → ℝ) (x p : ℝ) :=
  ∀ y > 0, f x + p * (x-y) ≤ f y

namespace ProfileSpace
variable {p : ProfileSpace} {x w : ℝ}

theorem smooth_support (hx : 0 < x) (hd : DifferentiableAt ℝ p.val x) :
    SupportsTail p.val x (profileTail p.val x) := by
  intro y hy
  unfold profileTail
  rcases lt_trichotomy x y with h|h|h
  · have hh := p.convex.deriv_le_slope hx hy h hd
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hh
    linarith only [hh]
  · subst x; simp
  · have hh := p.convex.slope_le_deriv hy hx h hd
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hh
    linarith only [hh]

theorem support_bounds (hx : 0 < x) (h : SupportsTail p.val x w) :
    0 ≤ w ∧ w ≤ 2/x := by
  have h1 := h (x+1) (by positivity)
  have h2 := h (x/2) (by positivity)
  have hl := p.mono hx (show 0 < x + 1 by positivity) (by linarith)
  have hu := (p.range (x/2)).2
  refine ⟨by linarith only [h1,hl], (le_div_iff₀ hx).mpr ?_⟩
  linarith only [h2,hu,(p.range x).1]

theorem tail_bounds (p : ProfileSpace) (hx : 0 < x) :
    0 ≤ profileTail p.val x ∧ profileTail p.val x ≤ 2/x := by
  by_cases h : DifferentiableAt ℝ p.val x
  · exact support_bounds hx (smooth_support hx h)
  simp only [profileTail,deriv_zero_of_not_differentiableAt h,neg_zero,le_refl,true_and]
  positivity

theorem support_unique (hx : 0 < x) (h : SupportsTail p.val x w)
    (hd : DifferentiableAt ℝ p.val x) : w = profileTail p.val x := by
  obtain ⟨h₁,h₂⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt
  have hu : deriv p.val x ≤ -w := by
    apply le_of_tendsto h₁
    filter_upwards [Ioo_mem_nhdsLT hx] with y hy
    rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr hy.2)]
    linarith only [h y hy.1]
  have hl : -w ≤ deriv p.val x := by
    apply ge_of_tendsto h₂
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hxy : x < y := hy
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hxy)]
    linarith only [h y (hx.trans hxy)]
  unfold profileTail
  linarith only [hu,hl]

theorem ae_smooth (p : ProfileSpace) : ∀ᵐ x : ℝ, 0 < x → DifferentiableAt ℝ p.val x := by
  have hm : MonotoneOn (fun x => -p.val x) (Ioi 0) :=
    fun _ hx _ hy h => neg_le_neg (p.mono hx hy h)
  filter_upwards [hm.ae_differentiableWithinAt_of_mem] with x hx h
  have hd := (hx h).differentiableAt (Ioi_mem_nhds h)
  simpa only [Pi.neg_def,neg_neg] using hd.neg

theorem support_closed {ι : Type*} {L : Filter ι} [NeBot L]
    {P : ι → ProfileSpace} {X W : ι → ℝ} (hP : Tendsto P L (𝓝 p)) (hX : Tendsto X L (𝓝 x))
    (hW : Tendsto W L (𝓝 w)) (hx : 0 < x)
    (hs : ∀ᶠ i in L, SupportsTail (P i).val (X i) (W i)) :
    SupportsTail p.val x w := by
  intro y hy
  have hf : Tendsto (fun i => (P i).val (X i)) L (𝓝 (p.val x)) :=
    (p.eval_continuous hx).tendsto.comp (hP.prodMk_nhds hX)
  have hg : Tendsto (fun i => (P i).val y) L (𝓝 (p.val y)) :=
    ((continuous_apply y).comp continuous_subtype_val).continuousAt.tendsto.comp hP
  exact le_of_tendsto_of_tendsto (hf.add (hW.mul (hX.sub_const y))) hg
    (hs.mono fun _ h => h y hy)

theorem support_tendsto {ι : Type*} {L : Filter ι}
    {P : ι → ProfileSpace} {X W : ι → ℝ} (hP : Tendsto P L (𝓝 p)) (hX : Tendsto X L (𝓝 x))
    (hx : 0 < x) (hd : DifferentiableAt ℝ p.val x)
    (hs : ∀ᶠ i in L, SupportsTail (P i).val (X i) (W i)) :
    Tendsto W L (𝓝 (profileTail p.val x)) := by
  have hxc : Tendsto (fun i => (P i).val (X i)) L (𝓝 (p.val x)) :=
    (p.eval_continuous hx).tendsto.comp (hP.prodMk_nhds hX)
  have hyc (y : ℝ) : Tendsto (fun i => (P i).val y) L (𝓝 (p.val y)) :=
    ((continuous_apply y).comp continuous_subtype_val).continuousAt.tendsto.comp hP
  obtain ⟨h₁,h₂⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt
  apply tendsto_order.mpr
  constructor
  · intro a ha
    change a < -deriv p.val x at ha
    obtain ⟨y,hy,hya⟩ := ((eventually_mem_nhdsWithin.and
      (h₂.eventually (gt_mem_nhds (show deriv p.val x < -a by linarith))))).exists
    have hxy : x < y := hy
    rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hxy)] at hya
    have hgap : p.val y < p.val x + a*(x-y) := by linarith only [hya]
    have ht := (hyc y).eventually_lt (hxc.add ((hX.sub_const y).const_mul a)) hgap
    filter_upwards [hs,ht,hX.eventually (gt_mem_nhds hxy)] with i hi hi' hi''
    by_contra! h
    have hmul := mul_le_mul_of_nonpos_right h (sub_nonpos.mpr (le_of_lt hi''))
    linarith only [hi y (hx.trans hxy),hmul,hi']
  · intro a ha
    change -deriv p.val x < a at ha
    obtain ⟨y,hy,hya⟩ := ((show ∀ᶠ y in 𝓝[<] x, y ∈ Ioo 0 x from Ioo_mem_nhdsLT hx).and
      (h₁.eventually (lt_mem_nhds (show -a < deriv p.val x by linarith)))).exists
    rw [slope_def_field,lt_div_iff_of_neg (sub_neg.mpr hy.2)] at hya
    have hgap : p.val y < p.val x + a*(x-y) := by linarith only [hya]
    have ht := (hyc y).eventually_lt (hxc.add ((hX.sub_const y).const_mul a)) hgap
    filter_upwards [hs,ht,hX.eventually (lt_mem_nhds hy.2)] with i hi hi' hi''
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (le_of_lt hi''))
    linarith only [hi y hy.1,hmul,hi']

end ProfileSpace
end FreeOrder.Upper.Pooling
end
