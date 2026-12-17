import FreeOrder.Statistics.IntegratedRisk
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The same pilot can select the censoring cutoff and estimate the retained
tail.  The comparison is pointwise in the array and simultaneous in the cutoff. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Statistics
open FreeOrder.Model

def cutoffLaw : Measure ℝ := volume.restrict (Ioc (1:ℝ) 2)

instance cutoffProbability : IsProbabilityMeasure cutoffLaw := by
  constructor
  norm_num [cutoffLaw, Real.volume_Ioc]

def censor (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∫ t, f (max x (t*a)) ∂cutoffLaw

private theorem max_push (f : ℝ → ℝ) (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) {B : ℝ} (hb : ∀ x, f x ≤ B) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, f (max x r) ∂timeLaw) ≤ (∫ x, f x ∂timeLaw) + r * f r := by
  have hi : Integrable f timeLaw := Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]; exact hb x)
  let g := (Ioc 0 r).indicator (fun _ : ℝ => f r)
  have hg : Integrable g timeLaw := (integrable_const _).indicator measurableSet_Ioc
  calc
    _ ≤ ∫ x, (f x + g x) ∂timeLaw := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => hn _) (hi.add hg)
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx
      change f (max x r) ≤ f x + g x
      rcases le_total x r with h | h
      · rw [max_eq_right h, show g x = f r from
          indicator_of_mem (show x ∈ Ioc 0 r from ⟨hx.1,h⟩) _]
        exact le_add_of_nonneg_left (hn _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => hn _) _)
    _ ≤ _ := by
      rw [integral_add hi hg, show (∫ x, g x ∂timeLaw) =
        timeLaw.real (Ioc 0 r) * f r from integral_indicator_const _ measurableSet_Ioc]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ (hn r)
      rw [timeLaw, measureReal_restrict_apply measurableSet_Ioc]
      exact (measureReal_mono inter_subset_left (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).trans (by
        rw [Real.volume_real_Ioc,sub_zero,max_eq_left hr])

theorem censor_abs_le {f : ℝ → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (hs : ∀ x > 1, f x = 0)
    {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, |censor f a x| ∂timeLaw) ≤ 3 * ∫ x, |f x| ∂timeLaw := by
  let g := fun x => |f x|
  have hg : Measurable g := continuous_abs.measurable.comp hf
  have hn (x : ℝ) : 0 ≤ g x := abs_nonneg _
  have hi : Integrable g timeLaw := Integrable.of_bound hg.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]; exact hb x)
  let F := fun (x t : ℝ) => g (max x (t*a))
  have hF : Integrable (Function.uncurry F) (timeLaw.prod cutoffLaw) := by
    have hm : Measurable (Function.uncurry F) :=
      hg.comp (measurable_fst.max (measurable_snd.mul_const a))
    apply Integrable.of_bound hm.aestronglyMeasurable B
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact (abs_of_nonneg (hn _)).trans_le (hb _)
  have hga : Integrable (fun t => g (t*a)) cutoffLaw := by
    apply Integrable.of_bound (hg.comp (measurable_id.mul_const a)).aestronglyMeasurable B
    filter_upwards with t
    change ‖g (t*a)‖ ≤ B
    rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact hb _
  have hscale : a * (∫ t, g (t*a) ∂cutoffLaw) ≤ ∫ x, g x ∂timeLaw := by
    have he := intervalIntegral.smul_integral_comp_mul_right (a:=1) (b:=2) g a
    rw [smul_eq_mul, intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
      one_mul, intervalIntegral.integral_of_le (by linarith : a ≤ 2*a)] at he
    rw [cutoffLaw,he]
    have ht : (∫ x in Ioc a (2*a), g x) = ∫ x in Ioc a (2*a) ∩ Ioc 0 1, g x := by
      rw [inter_comm, ← Measure.restrict_restrict measurableSet_Ioc, ← integral_indicator (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      by_cases h : x ≤ 1
      · exact (indicator_of_mem (show x ∈ Ioc 0 1 from ⟨ha.trans_lt hx.1,h⟩) g).symm
      · rw [indicator_of_notMem (show x ∉ Ioc 0 1 from fun he => h he.2)]
        simp [g,hs x (not_le.mp h)]
    rw [ht]
    exact setIntegral_mono_set hi (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall fun _ hx => hx.2)
  let D := ∫ x, g x ∂timeLaw
  calc
    _ ≤ ∫ x, ∫ t, F x t ∂cutoffLaw ∂timeLaw :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
        hF.integral_prod_left (Filter.Eventually.of_forall fun x =>
          abs_integral_le_integral_abs)
    _ = ∫ t, ∫ x, F x t ∂timeLaw ∂cutoffLaw := integral_integral_swap hF
    _ ≤ ∫ t, (D + 2*a*g (t*a)) ∂cutoffLaw := by
      apply integral_mono_ae hF.integral_prod_right
        ((integrable_const _).add (hga.const_mul _))
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc (a := (1:ℝ)) (b := 2))] with t ht
      exact (max_push g hg hn hb (mul_nonneg (by linarith [ht.1] : 0 ≤ t) ha)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 ha) (hn _)))
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (hga.const_mul _), integral_const,
        probReal_univ,one_smul,integral_const_mul]
      change D + 2*a* _ ≤ 3*D
      dsimp [D]
      linarith

variable {n k : ℕ} [NeZero k]

def tailDifference (P : Instance n) (y : Reservoir n k) (x : ℝ) : ℝ :=
  estimatedTail x y - P.tailCount x

omit [NeZero k] in
theorem tailDifference_measurable (P : Instance n) (y : Reservoir n k) :
    Measurable (tailDifference P y) := by
  apply Measurable.sub _ P.tailCount_antitone.measurable
  unfold estimatedTail empiricalBlockAverage countAbove
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro j _
  apply Finset.measurable_fun_sum
  intro i _
  change Measurable (fun x : ℝ => (Ioi x).indicator (1 : ℝ → ℝ) (y i j))
  simp only [Set.indicator, mem_Ioi, Pi.one_apply]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

omit [NeZero k] in
theorem tailDifference_zero (P : Instance n)
    (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (y : Reservoir n k) (hy : ∀ i j, y i j ≤ 1)
    (x : ℝ) (hx : x > 1) : tailDifference P y x = 0 := by
  have ht : P.tailCount x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have h : P.law i (Ioi x) = 0 := by
      have hle : ∀ᵐ z ∂P.law i, z ≤ x := (hb i).mono (fun _ hz => hz.trans hx.le)
      simpa only [ae_iff,not_le,Ioi] using hle
    simp [h]
  have hE : estimatedTail x y = 0 := by
    have hcount (j : Fin k) : countAbove x (fun i => y i j) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact indicator_of_notMem (show y i j ∉ Ioi x from not_lt.mpr ((hy i j).trans hx.le)) _
    unfold estimatedTail empiricalBlockAverage
    change (k:ℝ)⁻¹ * (∑ j : Fin k, countAbove x (fun i => y i j)) = 0
    rw [Finset.sum_eq_zero (fun j _ => hcount j),mul_zero]
  rw [tailDifference,hE,ht,sub_zero]

def censorError (P : Instance n) (y : Reservoir n k) (a : ℝ) : ℝ :=
  ∫ x, |censor (tailDifference P y) a x| ∂timeLaw

theorem simultaneous_censor (P : Instance n) (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    ∀ᵐ y ∂P.reservoirLaw k, ∀ a ≥ 0, censorError P y a ≤ 3 * pilotError P y := by
  have hY : ∀ᵐ y ∂P.reservoirLaw k, ∀ i j, y i j ≤ 1 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (P.reservoir_coordinate k i j).quasiMeasurePreserving.ae (hb i)
  filter_upwards [hY] with y hy a ha
  exact censor_abs_le (tailDifference_measurable P y) (absErr_bound P y)
    (tailDifference_zero P hb y hy) ha

omit [NeZero k] in
theorem tailDifference_joint (P : Instance n) :
    Measurable (fun z : Reservoir n k × ℝ => tailDifference P z.1 z.2) := by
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

private theorem integrated_censor_measurable {Y : Type} [MeasurableSpace Y]
    (d : Y → ℝ → ℝ) (hd : Measurable (fun z : Y × ℝ => d z.1 z.2))
    (a : Y → ℝ) (ha : Measurable a) :
    Measurable (fun y => ∫ x, |censor (d y) (a y) x| ∂timeLaw) := by
  let H := fun z : (Y × ℝ) × ℝ => (z.1.1, max z.1.2 (z.2 * a z.1.1))
  have hH : Measurable H :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).max
      (measurable_snd.mul (ha.comp (measurable_fst.comp measurable_fst))))
  have h₁ : Measurable (fun z : (Y × ℝ) × ℝ =>
      d z.1.1 (max z.1.2 (z.2 * a z.1.1))) := hd.comp hH
  have h₂ : Measurable (fun z : Y × ℝ => censor (d z.1) (a z.1) z.2) :=
    (h₁.stronglyMeasurable.integral_prod_right' (ν := cutoffLaw)).measurable
  have h₃ : Measurable (fun z : Y × ℝ => |censor (d z.1) (a z.1) z.2|) :=
    continuous_abs.measurable.comp h₂
  exact (h₃.stronglyMeasurable.integral_prod_right' (ν := timeLaw)).measurable

omit [NeZero k] in
theorem censorError_measurable (P : Instance n) {a : Reservoir n k → ℝ}
    (hm : Measurable a) : Measurable (fun y => censorError P y (a y)) :=
  integrated_censor_measurable (tailDifference P) (tailDifference_joint P) a hm

theorem adaptive_censor_mse (P : Instance n) (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    {a : Reservoir n k → ℝ} (hma : Measurable a) (ha : ∀ᵐ y ∂P.reservoirLaw k, 0 ≤ a y) :
    Integrable (fun y => (censorError P y (a y))^2) (P.reservoirLaw k) ∧
    (∫ y, (censorError P y (a y))^2 ∂P.reservoirLaw k) ≤ 9 * (P.totalFirstMoment / k) := by
  have hm : StronglyMeasurable (fun y : Reservoir n k => pilotError P y) :=
    (measurable_absErr P).stronglyMeasurable.integral_prod_right'
  have hi : Integrable (fun y : Reservoir n k => (pilotError P y)^2) (P.reservoirLaw k) := by
    apply Integrable.of_bound (hm.measurable.pow_const 2).aestronglyMeasurable ((n:ℝ)^2)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (integral_nonneg (fun _ => abs_nonneg _)) _ 2
    have hu := integral_mono_of_nonneg
      (μ := timeLaw) (f := absErr P y) (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
      (integrable_const (n:ℝ)) (Filter.Eventually.of_forall (absErr_bound P y))
    simpa [pilotError] using hu
  have hdom : (fun y => (censorError P y (a y))^2) ≤ᵐ[P.reservoirLaw k]
      (fun y => 9 * (pilotError P y)^2) := by
    filter_upwards [simultaneous_censor P hb, ha] with y hy hya
    have hsq := pow_le_pow_left₀ (show 0 ≤ censorError P y (a y) from
      integral_nonneg fun _ => abs_nonneg _) (hy _ hya) 2
    change (censorError P y (a y))^2 ≤ 9 * (pilotError P y)^2
    nlinarith
  have hInt : Integrable (fun y => (censorError P y (a y))^2) (P.reservoirLaw k) := by
    apply (hi.const_mul 9).mono' ((censorError_measurable P hma).pow_const 2).aestronglyMeasurable
    filter_upwards [hdom] with y hy
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ y, 9 * (pilotError P y)^2 ∂P.reservoirLaw k :=
      integral_mono_ae hInt (hi.const_mul _) hdom
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (pilot_mse P hb) (by norm_num)

end FreeOrder.Statistics
end
