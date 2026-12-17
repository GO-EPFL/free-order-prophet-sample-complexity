import FreeOrder.Statistics.Pilot

/-! The error of the aggregate tail in the integral norm used for the
Poisson pilot. Every estimate is with respect to the training law. -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace FreeOrder.Statistics
open FreeOrder.Model
noncomputable section

variable {n k : ℕ} [NeZero k]

def timeLaw : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

instance timeProbability : IsProbabilityMeasure timeLaw := by
  constructor
  simp [timeLaw, Real.volume_Ioc]

def absErr (P : Instance n) (a : Reservoir n k) (t : ℝ) : ℝ :=
  |estimatedTail t a - P.tailCount t|

def pilotError (P : Instance n) (a : Reservoir n k) : ℝ :=
  ∫ t, absErr P a t ∂timeLaw

omit [NeZero k] in
theorem measurable_absErr (P : Instance n) :
    Measurable (fun z : Reservoir n k × ℝ => absErr P z.1 z.2) := by
  unfold absErr
  apply continuous_abs.measurable.comp
  apply Measurable.sub _ (P.tailCount_antitone.measurable.comp measurable_snd)
  unfold estimatedTail empiricalBlockAverage countAbove
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro j _
  apply Finset.measurable_fun_sum
  intro i _
  have hm : Measurable (fun z : Reservoir n k × ℝ => z.1 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
  change Measurable (fun z : Reservoir n k × ℝ => (Ioi z.2).indicator (1 : ℝ → ℝ) (z.1 i j))
  simp only [Set.indicator, mem_Ioi, Pi.one_apply]
  exact Measurable.ite (measurableSet_lt measurable_snd hm) measurable_const measurable_const

theorem absErr_bound (P : Instance n) (a : Reservoir n k) (t : ℝ) :
    absErr P a t ≤ n := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hu : estimatedTail t a ≤ n := by
    unfold estimatedTail empiricalBlockAverage
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin k) _ =>
      (countAbove_range t (fun i => a i j)).2)
    apply (inv_mul_le_iff₀ hk).mpr
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact hs
  have hl : 0 ≤ estimatedTail t a := by
    exact mul_nonneg (inv_nonneg.mpr hk.le)
      (Finset.sum_nonneg (fun _ _ => (countAbove_range _ _).1))
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (P.tailCount_nonnegative t)).trans hu,
    (sub_le_self _ hl).trans (P.tailCount_le_card t)⟩

theorem integrated_square (P : Instance n) (a : Reservoir n k) :
    (pilotError P a)^2 ≤ ∫ t, (absErr P a t)^2 ∂timeLaw := by
  have hm : Measurable (absErr P a) := by
    have h₀ : Measurable (fun t : ℝ => (a,t)) := measurable_prodMk_left
    have h₁ := (measurable_absErr (k := k) P).comp h₀
    simp only [Function.comp_def] at h₁
    exact h₁
  have hLp : MemLp (absErr P a) 2 timeLaw :=
    MemLp.of_bound hm.aestronglyMeasurable n (Filter.Eventually.of_forall fun t => by
      simpa only [Real.norm_eq_abs, absErr, abs_abs] using absErr_bound P a t)
  have h := variance_nonneg (absErr P a) timeLaw
  rw [variance_eq_sub hLp] at h
  exact sub_nonneg.mp h

theorem tail_integral_bound (P : Instance n)
    (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    (∫ t, P.tailCount t ∂timeLaw) ≤ P.totalFirstMoment := by
  have hm (i : Fin n) : Measurable (fun t => (P.law i (Ioi t)).toReal) := by
    apply Antitone.measurable
    intro s t hst
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi hst))
  have hi (i : Fin n) : Integrable (fun t => (P.law i (Ioi t)).toReal) timeLaw := by
    apply Integrable.of_bound (hm i).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact measureReal_le_one
  unfold Instance.tailCount Instance.totalFirstMoment
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_le_sum
  intro i _
  have hp : Integrable id (P.law i) :=
    (P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hb)) i
  have htail := hp.integral_eq_integral_Ioc_meas_le (P.nonnegative i) (hb i)
  refine le_trans ?_ htail.symm.le
  have hc : Integrable (fun t => (P.law i).real {x | t ≤ id x}) timeLaw := by
    apply Integrable.of_bound (Antitone.measurable (show Antitone
      (fun t => (P.law i).real {x | t ≤ id x}) from fun _ _ h =>
        measureReal_mono (fun _ hx => h.trans hx))).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  apply integral_mono (hi i) hc
  intro t
  exact measureReal_mono (show Ioi t ⊆ {x : ℝ | t ≤ id x} from fun x hx => (show t < x from hx).le)

/-- Paper equation (pilot): the dimension-free integrated mean squared error. -/
theorem pilot_mse (P : Instance n) (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    (∫ a, (pilotError P a)^2 ∂P.reservoirLaw k) ≤ P.totalFirstMoment / k := by
  let f := fun (a : Reservoir n k) (t : ℝ) => (absErr P a t)^2
  have hf : Integrable (Function.uncurry f) ((P.reservoirLaw k).prod timeLaw) := by
    refine Integrable.of_bound ((measurable_absErr P).pow_const 2).aestronglyMeasurable
      ((n:ℝ)^2) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (absErr_bound P z.1 z.2) 2
  have hi : Integrable (fun a : Reservoir n k => (pilotError P a)^2) (P.reservoirLaw k) := by
    have hsm : StronglyMeasurable (fun a : Reservoir n k => pilotError P a) :=
      (measurable_absErr P).stronglyMeasurable.integral_prod_right'
    apply hf.integral_prod_left.mono' (hsm.measurable.pow_const 2).aestronglyMeasurable
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact integrated_square P a
  have htail : Integrable P.tailCount timeLaw := by
    apply Integrable.of_bound P.tailCount_antitone.measurable.aestronglyMeasurable n
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (P.tailCount_nonnegative t)]
      exact P.tailCount_le_card t
  calc
    _ ≤ ∫ a, ∫ t, f a t ∂timeLaw ∂P.reservoirLaw k :=
      integral_mono hi hf.integral_prod_left (integrated_square P)
    _ = ∫ t, ∫ a, f a t ∂P.reservoirLaw k ∂timeLaw := integral_integral_swap hf
    _ ≤ ∫ t, P.tailCount t / k ∂timeLaw := by
      apply integral_mono hf.integral_prod_right (htail.div_const _)
      intro t
      change (∫ a, (absErr P a t)^2 ∂P.reservoirLaw k) ≤ P.tailCount t / k
      simp only [absErr, sq_abs]
      exact empirical_tail_mse (k := k) P t
    _ ≤ _ := by
      rw [integral_div]
      exact div_le_div_of_nonneg_right (tail_integral_bound P hb) (Nat.cast_nonneg _)

end
end FreeOrder.Statistics
