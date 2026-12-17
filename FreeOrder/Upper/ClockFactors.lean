import FreeOrder.Upper.LocalClock
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Integrating over the local clock reduces the other labels to their
one-dimensional distributions of qualifying times. -/
noncomputable section
open MeasureTheory Set Finset FreeOrder.Model
open scoped Classical
namespace FreeOrder.Upper.Clock.Local
variable {n : ℕ} {S : Type} [MeasurableSpace S]
variable (D : Local n S) (P : Instance n) (μ : Fin n → Measure S) [∀ j, IsProbabilityMeasure (μ j)]

def mass (j : Fin n) (s : S) := (P.law j).real (Prod.mk s ⁻¹' D.take j)

theorem measurable_mass (j : Fin n) : Measurable (D.mass P j) :=
  (measurable_measure_prodMk_left (ν:=P.law j) (D.mtake j)).ennreal_toReal

def earlier (i j : Fin n) (t : ℝ) : Set ℝ := {u | u < t ∨ u = t ∧ j < i}

theorem measurable_earlier (i j : Fin n) (t : ℝ) : MeasurableSet (earlier i j t) := by
  by_cases h : j < i
  · have he : earlier i j t = Iic t := by ext u; simp [earlier,h,le_iff_lt_or_eq]
    rw [he]; exact measurableSet_Iic
  · have he : earlier i j t = Set.Iio t := by ext u; simp [earlier,h]
    rw [he]; exact measurableSet_Iio

def stop (i j : Fin n) (t : ℝ) :=
  ∫ s, (earlier i j t).indicator (1 : ℝ → ℝ) (D.time j s) * D.mass P j s ∂μ j

def through (i : Fin n) (t : ℝ) := ∏ j ∈ univ.erase i, (1 - D.stop P μ i j t)

theorem stop_integrable (i j : Fin n) (t : ℝ) :
    Integrable (fun s => (earlier i j t).indicator (1 : ℝ → ℝ) (D.time j s) * D.mass P j s)
      (μ j) := by
  have hm := (measurable_const.indicator (measurable_earlier i j t) :
    Measurable ((earlier i j t).indicator (1 : ℝ → ℝ))).comp (D.meas j)
  apply (integrable_const (1:ℝ)).mono' (hm.mul (D.measurable_mass P j)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  change ‖(earlier i j t).indicator (1 : ℝ → ℝ) (D.time j s) * D.mass P j s‖ ≤ 1
  simp only [Real.norm_eq_abs,Set.indicator_apply,Pi.one_apply]
  split
  · rw [one_mul,abs_of_nonneg (show 0 ≤ D.mass P j s from measureReal_nonneg)]
    exact measureReal_le_one
  · simp

theorem stop_unit (i j : Fin n) (t : ℝ) : D.stop P μ i j t ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun s => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
    measureReal_nonneg),?_⟩
  have h := D.stop_integrable P μ i j t
  refine le_trans (integral_mono h (integrable_const (1:ℝ)) ?_) (by simp)
  intro s
  simp only [Set.indicator_apply,Pi.one_apply]
  split
  · rw [one_mul]; exact measureReal_le_one
  · simp

theorem stop_mono (i j : Fin n) : Monotone (D.stop P μ i j) := by
  intro t u h
  refine integral_mono (D.stop_integrable P μ i j t) (D.stop_integrable P μ i j u) ?_
  intro s
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ D.mass P j s from measureReal_nonneg)
  have hs : earlier i j t ⊆ earlier i j u := by
    rintro x (hx|⟨rfl,hj⟩)
    · exact Or.inl (hx.trans_le h)
    exact h.eq_or_lt.elim (fun he => Or.inr ⟨he,hj⟩) Or.inl
  exact indicator_le_indicator_of_subset hs (fun _ => zero_le_one) _

theorem through_unit (i : Fin n) (t : ℝ) : D.through P μ i t ∈ Icc (0:ℝ) 1 := by
  have h (j : Fin n) := sub_nonneg.mpr (D.stop_unit P μ i j t).2
  exact ⟨prod_nonneg (fun j _ => h j),prod_le_one (fun j _ => h j)
    (fun j _ => sub_le_self _ (D.stop_unit P μ i j t).1)⟩

theorem through_antitone (i : Fin n) : Antitone (D.through P μ i) := by
  intro t u h
  exact Finset.prod_le_prod (fun j _ => sub_nonneg.mpr (D.stop_unit P μ i j u).2)
    (fun j _ => sub_le_sub_left (D.stop_mono P μ i j h) _)

theorem reach_through (i : Fin n) (x : S) :
    D.reach P μ i x = D.through P μ i (D.time i x) := by
  apply Finset.prod_congr rfl
  intro j _
  have he (s : S) : D.reject P i j x s = 1 -
      (earlier i j (D.time i x)).indicator (1 : ℝ → ℝ) (D.time j s) * D.mass P j s := by
    by_cases h : D.time j s ∈ earlier i j (D.time i x)
    · rw [indicator_of_mem h,Pi.one_apply,one_mul]
      have hc := probReal_compl_eq_one_sub (μ:=P.law j)
        ((D.mtake j).preimage (measurable_prodMk_left (x:=s)))
      change D.time j s < D.time i x ∨ D.time j s = D.time i x ∧ j < i at h
      simp only [reject,h,true_implies]
      exact hc
    · rw [indicator_of_notMem h,zero_mul,sub_zero]
      change ¬ (D.time j s < D.time i x ∨ D.time j s = D.time i x ∧ j < i) at h
      simp [reject,h]
  simp_rw [he]
  rw [integral_sub (integrable_const _) (D.stop_integrable P μ i j _)]
  simp [stop]

theorem reach_formula (i : Fin n) :
    D.schedule.plan.reachProbability P (Measure.pi μ) i =
      ∫ s, D.through P μ i (D.time i s) ∂μ i := by
  rw [D.reach_eq]
  simp_rw [D.reach_through]

theorem payoff_formula (hP : Integrable Instance.maximum P.valuesLaw) :
    D.schedule.plan.payoff P (Measure.pi μ) =
      ∑ i, ∫ s, D.through P μ i (D.time i s) * D.earn P i s ∂μ i := by
  rw [D.payoff_eq P μ hP]
  simp_rw [D.reach_through]

end FreeOrder.Upper.Clock.Local
end
