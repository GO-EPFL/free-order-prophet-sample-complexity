import FreeOrder.Upper.LocalClock
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Integrate out the first-trigger coins before sampling a time.
The finite weighted sum has no division, even on a row of zero mean. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Clock
variable {X : Type} {m : ℕ}

def term (p f : X → ℝ) (j : Fin m) (y : Fin m → X) :=
  f (y j) * ∏ l ∈ Finset.univ with l < j, (1-p (y l))

def trigger (p f : X → ℝ) (y : Fin m → X) := ∑ j, term p f j y
def amplification (m : ℕ) (s : ℝ) :=
  ∑ j : Fin m, ∏ _l ∈ Finset.univ.filter (fun l => l < j), (1-s)

theorem term_unit {p f : X → ℝ} {y : Fin m → X}
    (hp : ∀ i, p (y i) ∈ Icc (0:ℝ) 1) (hf : ∀ i, f (y i) ∈ Icc 0 (p (y i)))
    (j : Fin m) : term p f j y ∈ Icc (0:ℝ) (term p p j y) := by
  have h := Finset.prod_nonneg (s:=Finset.univ.filter (fun i => i < j))
    (fun i _ => sub_nonneg.mpr (hp i).2)
  exact ⟨mul_nonneg (hf j).1 h,mul_le_mul_of_nonneg_right (hf j).2 h⟩

theorem trigger_unit {p f : X → ℝ} {y : Fin m → X}
    (hp : ∀ i, p (y i) ∈ Icc (0:ℝ) 1) (hf : ∀ i, f (y i) ∈ Icc 0 (p (y i))) :
    trigger p f y ∈ Icc (0:ℝ) 1 := by
  have h := Finset.prod_one_sub_ordered Finset.univ (fun i => p (y i))
  have h0 := Finset.prod_nonneg (s:=Finset.univ) (fun i _ => sub_nonneg.mpr (hp i).2)
  have h1 : trigger p p y ≤ 1 := sub_nonneg.mp (h ▸ h0)
  exact ⟨Finset.sum_nonneg (fun j _ => (term_unit hp hf j).1),
    (Finset.sum_le_sum (fun j _ => (term_unit hp hf j).2)).trans h1⟩

variable [MeasurableSpace X]

lemma term_meas {p f : X → ℝ} (hp : Measurable p) (hf : Measurable f) (j : Fin m) :
    Measurable (term p f j) := by
  unfold term
  exact (hf.comp (measurable_pi_apply j)).mul (Finset.measurable_prod _ (fun i _ =>
    measurable_const.sub (hp.comp (measurable_pi_apply i))))

theorem term_average (μ : Measure X) [IsProbabilityMeasure μ]
    {p : X → ℝ} (hp : Integrable p μ) (f : X → ℝ) (j : Fin m) :
    (∫ y, term p f j y ∂Measure.pi (fun _ => μ)) =
      (∫ z, f z ∂μ) * ∏ _l ∈ Finset.univ.filter (fun l => l < j), (1-∫ z, p z ∂μ) := by
  let G := fun l z => if l = j then f z else if l < j then 1-p z else 1
  have he (y : Fin m → X) : term p f j y = ∏ l, G l (y l) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),term]
    have hs : (Finset.univ.erase j).filter (fun i => i < j) =
        Finset.univ.filter (fun i => i < j) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,true_and]
      exact and_iff_right_of_imp fun h => h.ne
    rw [← hs,Finset.prod_filter]
    exact congrArg₂ (· * ·) (by simp [G]) (Finset.prod_congr rfl (fun i hi => by
      simp only [G,if_neg (Finset.mem_erase.mp hi).1]))
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod G,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hs : (Finset.univ.erase j).filter (fun i => i < j) =
      Finset.univ.filter (fun i => i < j) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,true_and]
    exact and_iff_right_of_imp fun h => h.ne
  rw [← hs,Finset.prod_filter]
  refine congrArg₂ (· * ·) (by simp [G]) (Finset.prod_congr rfl ?_)
  intro i hi
  by_cases h : i < j
  · simp only [G,if_neg (Finset.mem_erase.mp hi).1,if_pos h]
    rw [integral_sub (integrable_const _) hp]
    simp
  simp [G,(Finset.mem_erase.mp hi).1,h]

theorem trigger_average (μ : Measure X) [IsProbabilityMeasure μ]
    {p f : X → ℝ} (hp : Measurable p) (hf : Measurable f)
    (hu : ∀ᵐ z ∂μ, p z ∈ Icc (0:ℝ) 1) (hl : ∀ᵐ z ∂μ, f z ∈ Icc 0 (p z)) (m : ℕ) :
    (∫ y, trigger p f y ∂Measure.pi (fun _ : Fin m => μ)) =
      amplification m (∫ z, p z ∂μ) * ∫ z, f z ∂μ := by
  have hi : Integrable p μ := by
    apply Integrable.of_bound hp.aestronglyMeasurable 1
    filter_upwards [hu] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg hz.1]; exact hz.2
  have hall : ∀ᵐ y ∂Measure.pi (fun _ : Fin m => μ), ∀ j,
      p (y j) ∈ Icc (0:ℝ) 1 ∧ f (y j) ∈ Icc 0 (p (y j)) :=
    ae_all_iff.mpr fun j => (measurePreserving_eval (fun _ => μ) j).quasiMeasurePreserving.ae
      (hu.and hl)
  have ht (j : Fin m) (_ : j ∈ Finset.univ) :
      Integrable (term p f j) (Measure.pi (fun _ => μ)) := by
    apply Integrable.of_bound (term_meas hp hf j).aestronglyMeasurable 1
    filter_upwards [hall] with y hy
    have hn (k : Fin m) := (term_unit (fun l => (hy l).1) (fun l => (hy l).2) k).1
    rw [Real.norm_eq_abs,abs_of_nonneg (hn j)]
    exact (Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ j)).trans
      (trigger_unit (fun l => (hy l).1) (fun l => (hy l).2)).2
  unfold trigger amplification
  rw [integral_finsetSum _ ht,mul_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => term_average μ hi f j)

theorem amplification_identity (m : ℕ) (s : ℝ) :
    s*amplification m s = 1-(1-s)^m := by
  have h := Finset.prod_one_sub_ordered Finset.univ (fun _ : Fin m => s)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  rw [h,sub_sub_cancel,amplification,Finset.mul_sum]

end FreeOrder.Upper.Clock
end
