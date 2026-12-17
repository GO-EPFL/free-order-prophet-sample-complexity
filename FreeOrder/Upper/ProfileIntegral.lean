import FreeOrder.Upper.ActualProfile

/-! Passing to the limit in the quadratic pooling charge. Supporting
slopes converge at every differentiability point of the limiting curve.
The cutoff keeps the common integrable bound independent of the row. -/
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology
namespace FreeOrder.Upper.Pooling
open FreeOrder.Lower.HillKertz

namespace ProfileSpace

def rightTail (p : ProfileSpace) (x : ℝ) := -derivWithin p.val (Ioi x) x

lemma right_measurable (p : ProfileSpace) : Measurable p.rightTail :=
  (measurable_derivWithin_Ioi p.val).neg

lemma right_eq (p : ProfileSpace) {x : ℝ} (h : DifferentiableAt ℝ p.val x) :
    p.rightTail x = profileTail p.val x := by
  rw [rightTail,profileTail,h.derivWithin (uniqueDiffWithinAt_Ioi _)]

lemma right_support (p : ProfileSpace) {x : ℝ} (hx : 0 < x) :
    SupportsTail p.val x (p.rightTail x) := by
  have hi : x ∈ interior (Ioi (0:ℝ)) := by rw [isOpen_Ioi.interior_eq]; exact hx
  intro y hy
  unfold rightTail
  rcases lt_trichotomy x y with h|h|h
  · have hh := p.convex.rightDeriv_le_slope_of_mem_interior hi hy h
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hh
    linarith only [hh]
  · subst x; simp
  · have hh := (p.convex.slope_le_leftDeriv_of_mem_interior hy hi h).trans
      (p.convex.leftDeriv_le_rightDeriv_of_mem_interior hi)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hh
    linarith only [hh]

lemma right_bounds (p : ProfileSpace) {x : ℝ} (hx : 0 < x) :
    0 ≤ p.rightTail x ∧ p.rightTail x ≤ 2/x :=
  support_bounds hx (p.right_support hx)

end ProfileSpace
variable {a b : ℝ} {p : ProfileSpace}

theorem limit_high_loss {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {P : ι → ProfileSpace} {W G : ι → ℝ → ℝ} (ha : 0 < a)
    (hP : Tendsto P L (𝓝 p))
    (hG : ∀ᵐ x ∂volume.restrict (Ioo a 1), Tendsto (fun i => G i x) L (𝓝 (refCDF b x)))
    (hGm : ∀ i, Measurable (G i)) (hGn : ∀ i x, G i x ∈ Icc (0:ℝ) 1)
    (hWm : ∀ i, Measurable (W i))
    (hW : ∀ i x, 0 < x → SupportsTail (P i).val x (W i x)) :
    Tendsto (fun i => Cert.IID.Scalar.fraction / 2 *
      ∫ x in Ioo a 1, G i x * (W i x)^2) L (𝓝 (profileLoss p.val b a)) := by
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _ => (2/a)^2)
  · exact Filter.Eventually.of_forall fun i =>
      ((hGm i).mul ((hWm i).pow_const 2)).aestronglyMeasurable
  · filter_upwards with i
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hp := ha.trans hx.1
    obtain ⟨hl,hu⟩ := ProfileSpace.support_bounds hp (hW i x hp)
    have hq := hu.trans (div_le_div_of_nonneg_left (by norm_num) ha hx.1.le)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hGn i x).1 (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (hGn i x).2).trans
      (pow_le_pow_left₀ hl hq 2)
  · haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a 1)) :=
      ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    exact integrable_const _
  filter_upwards [hG,ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (s:=Ioo a 1) p.ae_smooth] with x hg hx hd
  have hp := ha.trans hx.1
  exact hg.mul ((ProfileSpace.support_tendsto hP tendsto_const_nhds hp (hd hp)
    (Filter.Eventually.of_forall fun i => hW i x hp)).pow 2)

theorem high_loss_continuous (ha : 0 < a) (hb : 0 < b) (p : ProfileSpace) :
    ContinuousAt (fun z : ProfileSpace × ℝ => profileLoss z.1.val z.2 a) (p,b) := by
  let G := fun z : ProfileSpace × ℝ => refCDF z.2
  have hG (z : ProfileSpace × ℝ) : Measurable (G z) :=
    (curve fraction_pos fraction_lt).continuous.measurable.comp (measurable_id.div_const z.2)
  have hG' (x : ℝ) : ContinuousAt (fun z : ProfileSpace × ℝ => G z x) (p,b) :=
    (curve fraction_pos fraction_lt).continuous.continuousAt.comp
      (continuousAt_const.div continuousAt_snd hb.ne')
  let W := fun z : ProfileSpace × ℝ => z.1.rightTail
  have he (z : ProfileSpace × ℝ) : Cert.IID.Scalar.fraction / 2 *
      (∫ x in Ioo a 1, G z x * (W z x)^2) = profileLoss z.1.val z.2 a := by
    apply congrArg (Cert.IID.Scalar.fraction / 2 * ·)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (s:=Ioo a 1) z.1.ae_smooth] with x hx hd
    simp only [W,G,z.1.right_eq (hd (ha.trans hx.1))]
  exact (limit_high_loss (P:=fun z : ProfileSpace × ℝ => z.1) (W:=W) (G:=G)
    ha (continuousAt_fst (p:=(p,b))).tendsto
    (Filter.Eventually.of_forall fun x => (hG' x).tendsto) hG
    (fun z x => (curve fraction_pos fraction_lt).range _)
    (fun z => z.1.right_measurable) (fun z _ hx => z.1.right_support hx)).congr'
      (Filter.Eventually.of_forall he)

end FreeOrder.Upper.Pooling
end
