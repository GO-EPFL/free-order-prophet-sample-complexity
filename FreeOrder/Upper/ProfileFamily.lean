import FreeOrder.Upper.NullSurplus

/-! Compactness of normalized profiles. Pointwise compactness suffices
because the common slope bound makes evaluation jointly continuous at
every positive level. Rational coordinates then give second countability. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology
namespace FreeOrder.Upper.Pooling

def profiles : Set (ℝ → ℝ) := {f |
  (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ (∀ x ≤ 0, f x = 0) ∧
  (∀ x ≥ 1, f x = 0) ∧ (∀ x y, 0 < x → x ≤ y → f y ≤ f x) ∧
  (∀ x y, 0 < x → x ≤ y → x * (f x - f y) ≤ y-x) ∧
  ∀ x y a b : ℝ, 0 < x → 0 < y → 0 ≤ a → 0 ≤ b → a+b=1 →
    f (a*x+b*y) ≤ a*f x + b*f y}

theorem profiles_compact : IsCompact profiles := by
  unfold profiles
  apply IsCompact.inter_right (isCompact_pi_infinite (s:=fun _ : ℝ => Icc (0:ℝ) 1)
    (fun _ => isCompact_Icc))
  refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ ?_)))
  · simp only [setOf_forall]
    exact isClosed_iInter (fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply x) continuous_const)
  · simp only [setOf_forall]
    exact isClosed_iInter (fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply x) continuous_const)
  · simp only [setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le (continuous_apply y) (continuous_apply x)
  · simp only [setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le (continuous_const.mul
        ((continuous_apply x).sub (continuous_apply y))) continuous_const
  · simp only [setOf_forall]
    repeat' apply isClosed_iInter; intro
    exact isClosed_le (continuous_apply _) (by fun_prop)

abbrev ProfileSpace := ↥profiles

instance : CompactSpace ProfileSpace := isCompact_iff_compactSpace.mp profiles_compact

namespace ProfileSpace
variable (p : ProfileSpace)

theorem range (x : ℝ) : p.val x ∈ Icc (0:ℝ) 1 := p.property.1 x

theorem zero {x : ℝ} (hx : x ≤ 0) : p.val x = 0 := p.property.2.1 x hx

theorem top {x : ℝ} (hx : 1 ≤ x) : p.val x = 0 := p.property.2.2.1 x hx

theorem mono : AntitoneOn p.val (Ioi 0) :=
  fun _ hx _ _ h => p.property.2.2.2.1 _ _ hx h

theorem convex : ConvexOn ℝ (Ioi 0) p.val :=
  ⟨convex_Ioi _,fun x hx y hy a b ha hb hab =>
    p.property.2.2.2.2.2 x y a b hx hy ha hb hab⟩

theorem increment {x y u : ℝ} (hu : 0 < u) (hx : u ≤ x) (hy : u ≤ y) :
    u * |p.val x-p.val y| ≤ |x-y| := by
  rcases le_total x y with h|h
  · have hp := sub_nonneg.mpr (p.mono (hu.trans_le hx) (hu.trans_le hy) h)
    rw [abs_of_nonneg hp,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact (mul_le_mul_of_nonneg_right hx hp).trans
      (p.property.2.2.2.2.1 x y (hu.trans_le hx) h)
  · have hp := sub_nonneg.mpr (p.mono (hu.trans_le hy) (hu.trans_le hx) h)
    rw [abs_sub_comm,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (mul_le_mul_of_nonneg_right hy hp).trans
      (p.property.2.2.2.2.1 y x (hu.trans_le hy) h)

theorem eval_continuous {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun z : ProfileSpace × ℝ => z.1.val z.2) (p,x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : Continuous (fun z : ProfileSpace × ℝ => z.1.val x) :=
    (continuous_apply x).comp (continuous_subtype_val.comp continuous_fst)
  have hv := Metric.tendsto_nhds.mp (hu.continuousAt (x:=(p,x))) (ε/2) (half_pos hε)
  have hpr := continuous_snd.continuousAt (x:=(p,x))
  have hh := Metric.tendsto_nhds.mp hpr (x/2*(ε/2)) (by positivity)
  have hleft := hpr.eventually (lt_mem_nhds (show x/2 < (p,x).2 from half_lt_self hx))
  filter_upwards [hv,hh,hleft] with z hz hdist hlow
  refine lt_of_le_of_lt (dist_triangle _ (z.1.val x) _) ?_
  have hinc := z.1.increment (half_pos hx) (show x/2 ≤ z.2 from hlow.le) (half_le_self hx.le)
  rw [Real.dist_eq] at hdist
  have hstep := lt_of_mul_lt_mul_left (hinc.trans_lt hdist) (half_pos hx).le
  rw [Real.dist_eq]
  linarith only [hstep,hz]

theorem continuous : ContinuousOn p.val (Ioi 0) := by
  intro x hx
  have h := (p.eval_continuous hx).comp (show ContinuousAt (fun y => (p,y)) x from
    continuousAt_const.prodMk_nhds continuousAt_id)
  exact h.continuousWithinAt

def sampled (p : ProfileSpace) (q : ℚ) := p.val q

theorem sampled_continuous : Continuous sampled :=
  continuous_pi fun q => (continuous_apply (q:ℝ)).comp continuous_subtype_val

theorem sampled_injective : Function.Injective sampled := by
  intro f g h
  apply Subtype.ext
  funext x
  rcases le_or_gt x 0 with hx|hx
  · rw [f.zero hx,g.zero hx]
  by_contra! hne
  let ε := |f.val x - g.val x|
  have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨q,hxq,hq⟩ := exists_rat_btwn (lt_add_of_pos_right x
    (show 0 < x*(ε/2) from mul_pos hx (half_pos hε)))
  have hf := f.increment hx le_rfl hxq.le
  have hg := g.increment hx le_rfl hxq.le
  have he : f.val q = g.val q := congrFun h q
  rw [abs_of_nonpos (sub_nonpos.mpr hxq.le),neg_sub] at hf hg
  have hgap : x*ε ≤ x*(|f.val x-f.val q|+|g.val x-g.val q|) := by
    apply mul_le_mul_of_nonneg_left _ hx.le
    unfold ε
    rw [he,abs_sub_comm (g.val x) (g.val q)]
    exact abs_sub_le _ _ _
  linarith only [hf,hg,hgap,hq]

instance : SecondCountableTopology ProfileSpace :=
  (sampled_continuous.isClosedEmbedding sampled_injective).isEmbedding.secondCountableTopology

end ProfileSpace
end FreeOrder.Upper.Pooling
end
