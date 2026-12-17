import FreeOrder.Upper.BottomEvent
import FreeOrder.Upper.UniformRanks
import Mathlib.Algebra.Order.Floor.Semiring

/-! Finite bracketing for all strict and weak cuts of a pooled measure.
An atom may jump over many grid levels. The open and closed cuts at
that one atom supply the two tests for every skipped level. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Ranks
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Grouping
variable {n k : ℕ} (P : Instance n) (s : Finset (Fin n))

def pooled := ∑ i ∈ s, (P.law i).restrict (Ioi (0:ℝ))

instance pooled_finite : IsFiniteMeasure (pooled P s) := by
  unfold pooled
  infer_instance

lemma pooled_real {A : Set ℝ} (ha : A ⊆ Ioi (0:ℝ)) :
    (pooled P s).real A = groupMass P s A := by
  rw [pooled,measureReal_def,Measure.finsetSum_apply,ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun i _ => by
    change ((P.law i).restrict (Ioi (0:ℝ))).real A = _
    rw [measureReal_restrict_apply' measurableSet_Ioi,inter_eq_left.mpr ha]

lemma pooled_total : (pooled P s).real univ = groupMass P s (Ioi 0) := by
  rw [pooled,measureReal_def,Measure.finsetSum_apply,ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun i _ => measureReal_restrict_apply_univ _

lemma quantile_pair {q : ℝ} (hq : 0 < q) (hM : q < groupMass P s (Ioi 0)) :
    ∃ x : ℝ, 0 < x ∧ groupMass P s (Ioi x) ≤ q ∧ q ≤ groupMass P s (Ici x) := by
  let μ := pooled P s
  let M := μ.real univ
  change _ < groupMass P s (Ioi 0) at hM
  rw [← pooled_total] at hM
  have hm : q < M := hM
  have hpos := hq.trans hm
  let ν := (μ univ)⁻¹ • μ
  have hne : μ univ ≠ 0 := by
    intro e
    have : M = 0 := by simp [M,measureReal_def,e]
    exact hpos.ne' this
  haveI : IsProbabilityMeasure ν := ⟨by
    rw [show ν = (μ univ)⁻¹ • μ from rfl,Measure.smul_apply,smul_eq_mul,
      ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]⟩
  have hscale (A : Set ℝ) : ν.real A = μ.real A / M := by
    rw [show ν = (μ univ)⁻¹ • μ from rfl,measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
      inv_mul_eq_div]
    rfl
  obtain ⟨x,hlo,hhi,_⟩ := exists_cdf_probability_bracket ν
    (show 1-q/M ∈ Ioo (0:ℝ) 1 from
      ⟨sub_pos.mpr ((div_lt_one hpos).mpr hm),sub_lt_self _ (div_pos hq hpos)⟩)
  have hL : ν.real (Ioi x) ≤ q/M := by
    rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic]
    linarith
  have hU : q/M ≤ ν.real (Ici x) := by
    rw [← compl_Iio,probReal_compl_eq_one_sub measurableSet_Iio]
    linarith
  rw [hscale,div_le_div_iff_of_pos_right hpos] at hL hU
  have hx : 0 < x := by
    by_contra! h
    have hbound : μ.real (Ioi 0) ≤ μ.real (Ioi x) := measureReal_mono (Ioi_subset_Ioi h)
    rw [show μ.real (Ioi 0) = M from (pooled_real P s (Subset.refl _)).trans
      (pooled_total P s).symm] at hbound
    exact (not_le.mpr hm) (hbound.trans hL)
  exact ⟨x,hx,(pooled_real P s (Ioi_subset_Ioi hx.le)).symm.trans_le hL,
    hU.trans_eq (pooled_real P s (fun _ h => hx.trans_le h))⟩

def PositiveCut (S : Set ℝ) : Prop := S ⊆ Ioi 0 ∧ IsUpperSet S

structure Bracket (P : Instance n) (s : Finset (Fin n)) (q : ℝ) where
  lo : Set ℝ
  hi : Set ℝ
  lo_meas : MeasurableSet lo
  hi_meas : MeasurableSet hi
  lo_pos : lo ⊆ Ioi 0
  hi_pos : hi ⊆ Ioi 0
  upper : ∀ S, PositiveCut S → groupMass P s S < q → S ⊆ lo ∧ groupMass P s lo ≤ q
  lower : ∀ S, PositiveCut S → q < groupMass P s S → hi ⊆ S ∧ q ≤ groupMass P s hi

def brackets (q : ℝ) (hq : 0 ≤ q) : Bracket P s q := by
  by_cases h : q = 0
  · refine ⟨∅,∅,MeasurableSet.empty,MeasurableSet.empty,empty_subset _,empty_subset _,
      fun S _ he => (not_lt_of_ge (h.trans_le (groupMass_nonneg P s S)) he).elim,?_⟩
    exact fun _ _ _ => ⟨empty_subset _,h.trans_le (groupMass_nonneg P s _)⟩
  by_cases hm : groupMass P s (Ioi 0) ≤ q
  · exact ⟨Ioi 0,∅,measurableSet_Ioi,MeasurableSet.empty,Subset.refl _,empty_subset _,
      fun _ hS _ => ⟨hS.1,hm⟩,fun S hS he =>
        (not_lt_of_ge ((groupMass_mono P s hS.1).trans hm) he).elim⟩
  have hh := quantile_pair P s (lt_of_le_of_ne hq (Ne.symm h)) (not_le.mp hm)
  let x := Classical.choose hh
  obtain ⟨hx,hlo,hhi⟩ := Classical.choose_spec hh
  refine ⟨Ioi x,Ici x,measurableSet_Ioi,measurableSet_Ici,Ioi_subset_Ioi hx.le,
    fun _ hv => hx.trans_le hv,?_,?_⟩
  · intro S hS he
    refine ⟨?_,hlo⟩
    intro y hy
    by_contra hxy
    have hsub : Ici x ⊆ S := fun _ h => hS.2 ((not_lt.mp hxy).trans h) hy
    exact (not_le.mpr he) (hhi.trans (groupMass_mono P s hsub))
  intro S hS he
  refine ⟨?_,hhi⟩
  intro y hy
  by_contra hxy
  have hsub : S ⊆ Ioi x := fun z hz =>
    lt_of_not_ge fun h => hxy (hS.2 (h.trans hy) hz)
  exact (not_le.mpr he) ((groupMass_mono P s hsub).trans hlo)

end FreeOrder.Upper.Grouping
end
