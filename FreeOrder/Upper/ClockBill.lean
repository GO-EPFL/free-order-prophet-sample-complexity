import FreeOrder.Upper.LiveClock

/-! Averaging the actual cap, strict threshold and terminal decisions over
the deletion mark. The same calculation treats probability and reward. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open scoped Classical
namespace FreeOrder.Upper.Clock
open FreeOrder.Upper.Pooling
variable {n : ℕ} {S : Type} [MeasurableSpace S]
variable (P : Instance n) (i : Fin n) (a : ℝ) {w : ℝ → ℝ}

def liveSet (a : ℝ) (w : ℝ → ℝ) (t : ℝ) :=
  {z : ℝ × ℝ | live a w t z.1 z.2}

theorem live_measurable (hw : Measurable w) :
    MeasurableSet {z : ℝ × (ℝ × ℝ) | live a w z.1 z.2.1 z.2.2} := by
  have ht : Measurable (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) := measurable_fst
  have hx : Measurable (fun z : ℝ × (ℝ × ℝ) => z.2.2) := measurable_snd.comp measurable_snd
  exact (measurableSet_le measurable_const hx).union ((measurableSet_lt measurable_const hx).inter
    ((measurableSet_lt measurable_const ht).union ((measurableSet_le measurable_const ht).inter
    (measurableSet_lt (hw.comp ht) ((measurable_retain a).comp measurable_snd)))))

theorem liveSet_meas (hw : Measurable w) (t : ℝ) : MeasurableSet (liveSet a w t) :=
  (live_measurable a hw).preimage measurable_prodMk_left

theorem bill_meas (hw : Measurable w) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (bill P i a w f) := by
  have hm := ((hf.comp (measurable_snd.comp measurable_snd)).indicator
    (live_measurable a hw)).stronglyMeasurable.integral_prod_right' (ν:=cutoffLaw.prod (P.law i))
  exact hm.measurable

theorem bill_unit {f : ℝ → ℝ} (hf : ∀ᵐ x ∂P.law i, f x ∈ Icc (0:ℝ) 1) (t : ℝ) :
    bill P i a w f t ∈ Icc (0:ℝ) 1 := by
  have he : ∀ᵐ z ∂cutoffLaw.prod (P.law i),
      (liveSet a w t).indicator (fun y => f y.2) z ∈ Icc (0:ℝ) 1 := by
    have h : ∀ᵐ z ∂cutoffLaw.prod (P.law i), f z.2 ∈ Icc (0:ℝ) 1 :=
      measurePreserving_snd.quasiMeasurePreserving.ae hf
    filter_upwards [h] with z hz
    rw [Set.indicator_apply]
    split
    · exact hz
    · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨integral_nonneg_of_ae (he.mono fun _ h => h.1),
    (integral_mono_of_nonneg (he.mono fun _ h => h.1) (integrable_const (1:ℝ))
      (he.mono fun _ h => h.2)).trans (by simp)⟩

theorem bill_avg (hw : Measurable w) {f : ℝ → ℝ} (hf : Integrable f (P.law i)) (t : ℝ) :
    (∫ u, ∫ x, {x | live a w t u x}.indicator f x ∂P.law i ∂cutoffLaw) =
      bill P i a w f t := by
  have hi : Integrable (fun z : ℝ × ℝ => f z.2) (cutoffLaw.prod (P.law i)) :=
    measurePreserving_snd.integrable_comp_of_integrable hf
  have h := (hi.indicator (liveSet_meas a hw t))
  exact (integral_prod _ h).symm

theorem seed_avg (ν : Measure S) [IsProbabilityMeasure ν] {T : S → ℝ} (hT : Measurable T)
    (hw : Measurable w) {f : ℝ → ℝ} (hf : Measurable f)
    (hfu : ∀ᵐ x ∂P.law i, f x ∈ Icc (0:ℝ) 1)
    {g : ℝ → ℝ} (hg : Measurable g) (hgu : ∀ t, g t ∈ Icc (0:ℝ) 1) :
    (∫ z, g (T z.1) * (∫ x, {x | live a w (T z.1) z.2 x}.indicator f x ∂P.law i)
       ∂ν.prod cutoffLaw) = ∫ s, g (T s) * bill P i a w f (T s) ∂ν := by
  have hu (x : ℝ) (h : f x ∈ Icc (0:ℝ) 1) : ‖f x‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2
  have hfi := Integrable.of_bound hf.aestronglyMeasurable 1 (hfu.mono hu)
  let F := fun z : (S × ℝ) × ℝ => {x | live a w (T z.1.1) z.1.2 x}.indicator f z.2
  have hm : Measurable F := by
    have h := (live_measurable a hw).preimage
      ((hT.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (hf.comp measurable_snd).indicator h
  have hI : Integrable (fun z : S × ℝ => g (T z.1)*(∫ x, F (z,x) ∂P.law i))
      (ν.prod cutoffLaw) := by
    have hm' := hm.stronglyMeasurable.integral_prod_right' (ν:=P.law i)
    apply Integrable.of_bound (((hg.comp (hT.comp measurable_fst)).mul hm'.measurable).aestronglyMeasurable) 1
    filter_upwards with z
    change ‖g (T z.1)*(∫ x, F (z,x) ∂P.law i)‖ ≤ 1
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hgu _).1]
    apply mul_le_one₀ (hgu _).2 (norm_nonneg _)
    refine (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) ?_).trans (by simp)
    filter_upwards [hfu] with x hx
    simp only [F,Set.indicator_apply]
    split
    · exact hu x hx
    · simp
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards with s
  change (∫ u, g (T s) * (∫ x, {x | live a w (T s) u x}.indicator f x ∂P.law i) ∂cutoffLaw) = _
  rw [integral_const_mul,bill_avg P i a hw hfi]
end FreeOrder.Upper.Clock
end
