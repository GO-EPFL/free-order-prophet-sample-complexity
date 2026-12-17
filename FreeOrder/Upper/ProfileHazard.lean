import FreeOrder.Upper.ProfileIntegral

/-! The countable exceptional levels of a convex profile stay negligible
along a strictly increasing clock, even with moving threshold levels. -/
noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology
namespace FreeOrder.Upper.Pooling
namespace ProfileSpace

theorem countable_corners (p : ProfileSpace) :
    Set.Countable {x : ℝ | 0 < x ∧ ¬ DifferentiableAt ℝ p.val x} := by
  let l := fun x => derivWithin p.val (Iio x) x
  let r := fun x => derivWithin p.val (Ioi x) x
  let E := {x : ℝ | 0 < x ∧ ¬ DifferentiableAt ℝ p.val x}
  have hin {x : ℝ} (hx : 0 < x) : x ∈ interior (Ioi (0:ℝ)) := by rw [isOpen_Ioi.interior_eq]; exact hx
  have hlt (x : ℝ) (hx : x ∈ E) : l x < r x := by
    refine lt_of_le_of_ne (p.convex.leftDeriv_le_rightDeriv_of_mem_interior (hin hx.1)) ?_
    intro he
    have hd : HasDerivAt p.val (r x) x := by
      rw [hasDerivAt_iff_tendsto_slope_left_right,← he]
      exact ⟨(hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
          (p.convex.hasDerivWithinAt_leftDeriv_of_mem_interior (hin hx.1)),
        he.symm ▸ (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
          (p.convex.hasDerivWithinAt_rightDeriv_of_mem_interior (hin hx.1))⟩
    exact hx.2 hd.differentiableAt
  have hpair (x y : ℝ) (hx : x ∈ E) (hy : y ∈ E) (hxy : x < y) :
      Disjoint (Ioo (l x) (r x)) (Ioo (l y) (r y)) := by
    have h : r x ≤ l y := (p.convex.rightDeriv_le_slope_of_mem_interior (hin hx.1) hy.1 hxy).trans
      (p.convex.slope_le_leftDeriv_of_mem_interior hx.1 (hin hy.1) hxy)
    exact Set.disjoint_left.mpr fun _ ht hu => not_lt.mpr h (hu.1.trans ht.2)
  have hdis : E.PairwiseDisjoint (fun x => Ioo (l x) (r x)) := by
    intro x hx y hy hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact hpair x y hx hy h
    exact (hpair y x hy hx h).symm
  exact hdis.countable_of_isOpen (fun _ _ => isOpen_Ioo) (fun x hx => nonempty_Ioo.mpr (hlt x hx))

theorem path_smooth (p : ProfileSpace) {v : ℝ → ℝ} (hv : StrictMono v) :
    ∀ᵐ t : ℝ, 0 < v t → DifferentiableAt ℝ p.val (v t) := by
  have hs := (p.countable_corners.preimage hv.injective).measure_zero volume
  rw [ae_iff]
  apply measure_mono_null _ hs
  intro t ht
  exact Classical.not_imp.mp ht

end ProfileSpace
variable {η b t : ℝ} {p : ProfileSpace}

lemma scaled_reference_lower (hb : 0 < b) (ht : 0 ≤ t) : b/2*t ≤ referencePath b t := by
  rcases ht.eq_or_lt with h|h
  · subst t; simp [referencePath]
  obtain ⟨u,_,he⟩ := exists_hasDerivAt_eq_slope (referencePath b)
    (fun t => b/referenceSurvival t) h (reference_path_continuous b).continuousOn
    (fun _ _ => reference_path_derivative _ _)
  rw [show referencePath b 0 = 0 by simp [referencePath],sub_zero,sub_zero] at he
  exact (le_div_iff₀ h).mp ((div_le_div_of_nonneg_left hb.le (reference_survival_positive _)
    (reference_range _).2).trans_eq he)

theorem hazard_limit {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {P : ι → ProfileSpace} {X W : ι → ℝ → ℝ} {u : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hu : 0 < u)
    (hP : Tendsto P L (𝓝 p))
    (hX : ∀ z ∈ Icc t 1, Tendsto (fun i => X i z) L (𝓝 (referencePath b z)))
    (hlow : ∀ᶠ i in L, ∀ z ∈ Icc t 1, u ≤ X i z)
    (hWm : ∀ i, Measurable (W i))
    (hW : ∀ i z, 0 < X i z → SupportsTail (P i).val (X i z) (W i z)) :
    Tendsto (fun i => ∫ z in Icc t 1, W i z) L (𝓝 (profileHazard p.val b t)) := by
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _ => 2/u)
  · exact Filter.Eventually.of_forall fun i => (hWm i).aestronglyMeasurable
  · filter_upwards [hlow] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    have hx := hu.trans_le (hi z hz)
    obtain ⟨hn,hbnd⟩ := ProfileSpace.support_bounds hx (hW i z hx)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact hbnd.trans (div_le_div_of_nonneg_left (by norm_num) hu (hi z hz))
  · exact integrable_const _
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (s:=Icc t 1) (p.path_smooth (reference_path_strict hb))] with z hz hd
  have hp := reference_value_pos hb (ht.1.trans_le hz.1)
  exact ProfileSpace.support_tendsto hP (hX z hz) hp (hd hp)
    (hlow.mono fun i hi => hW i z (hu.trans_le (hi z hz)))

lemma right_hazard (p : ProfileSpace) (hb : 0 < b) (ht : t ∈ Ioc (0:ℝ) 1) :
    (∫ z in Icc t 1, p.rightTail (referencePath b z)) = profileHazard p.val b t := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (s:=Icc t 1) (p.path_smooth (reference_path_strict hb))] with z hz hd
  exact p.right_eq (hd (reference_value_pos hb (ht.1.trans_le hz.1)))

theorem hazard_continuous_at (p : ProfileSpace) (hb : 0 < b) (ht : t ∈ Ioc (0:ℝ) 1) :
    ContinuousAt (fun z : ProfileSpace × ℝ => profileHazard z.1.val z.2 t) (p,b) := by
  let L := 𝓝 (p,b)
  have hpos : ∀ᶠ z in L, b/2 < z.2 :=
    continuousAt_snd.eventually (lt_mem_nhds (half_lt_self hb))
  let X := fun z : ProfileSpace × ℝ => referencePath z.2
  let W := fun (z : ProfileSpace × ℝ) (u : ℝ) => z.1.rightTail (X z u)
  have hx (u : ℝ) (hu : u ∈ Icc t 1) :
      Tendsto (fun z => X z u) L (𝓝 (referencePath b u)) := by
    have he (c : ℝ) : referencePath c u =
        c * FreeOrder.Lower.HillKertz.coordinate Cert.IID.Scalar.fraction (DualClock.Z u) :=
      reference_coordinate c ⟨ht.1.le.trans hu.1,hu.2⟩
    simp only [X,he]
    exact continuousAt_snd.tendsto.mul_const _
  have hlow : ∀ᶠ z in L, ∀ u ∈ Icc t 1, b/2/2*t ≤ X z u := by
    filter_upwards [hpos] with z hz u hu
    have hp := (half_pos hb).trans hz
    exact (mul_le_mul (div_le_div_of_nonneg_right hz.le (by norm_num : (0:ℝ) ≤ 2))
      hu.1 ht.1.le (half_pos hp).le).trans (scaled_reference_lower hp (ht.1.le.trans hu.1))
  have h := hazard_limit (P:=fun z : ProfileSpace × ℝ => z.1) (W:=W)
    ht hb (mul_pos (half_pos (half_pos hb)) ht.1) (continuousAt_fst (p:=(p,b))).tendsto
    hx hlow (fun z => z.1.right_measurable.comp (reference_path_continuous _).measurable)
    (fun z _ h => z.1.right_support h)
  exact h.congr' (hpos.mono fun z hz => right_hazard z.1 ((half_pos hb).trans hz) ht)

end FreeOrder.Upper.Pooling
end
