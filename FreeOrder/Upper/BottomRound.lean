import FreeOrder.Upper.BottomDispatch
import Mathlib.MeasureTheory.Function.Floor

/-! Round upward for the statistical existence proof. Only training
codes must be countable. A selected live offer changes by at most
one mesh step regardless of the number of labels. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Grouping FreeOrder.Upper.Bottom
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots

variable {n k : ℕ} {h : ℝ}

def up (h x : ℝ) := min ((⌈x/h⌉₊:ℝ)*h) 1

lemma up_meas (h : ℝ) : Measurable (up h) := by
  have hm : Measurable (fun x : ℝ => ⌈x/h⌉₊) := (measurable_id.div_const h).nat_ceil
  exact (((measurable_of_countable (f:=fun n : ℕ => (n:ℝ))).comp hm).mul_const h).min measurable_const

lemma up_ge (hh : 0 < h) {x : ℝ} (hx : x ≤ 1) : x ≤ up h x :=
  le_min ((div_le_iff₀ hh).mp (Nat.le_ceil (x/h))) hx

lemma up_cap (hh : 0 < h) {x : ℝ} (hx : 1 ≤ x) : 1 ≤ up h x :=
  le_min (hx.trans ((div_le_iff₀ hh).mp (Nat.le_ceil (x/h)))) le_rfl

lemma up_le (hh : 0 < h) {x : ℝ} (hx : 0 ≤ x) : up h x ≤ x+h := by
  have he := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hx hh.le)).le hh.le
  rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at he
  exact (min_le_left _ _).trans he

variable (P : Instance n)
def rounded (hh : 0 < h) : Instance n where
  law i := (P.law i).map (up h)
  probability _ := Measure.isProbabilityMeasure_map (up_meas _).aemeasurable
  nonnegative _ := (ae_map_iff (up_meas _).aemeasurable measurableSet_Ici).mpr
    (Filter.Eventually.of_forall fun x => le_min (by positivity) zero_le_one)

lemma rounded_bounded (hh : 0 < h) (i : Fin n) :
    ∀ᵐ x ∂(rounded P hh).law i, x ≤ 1 :=
  (ae_map_iff (up_meas _).aemeasurable measurableSet_Iic).mpr
    (Filter.Eventually.of_forall fun _ => min_le_right _ _)

lemma up_values (hh : 0 < h) :
    MeasurePreserving (fun x : Values n => fun i => up h (x i)) P.valuesLaw
      (rounded P hh).valuesLaw :=
  measurePreserving_pi P.law (rounded P hh).law
    (f:=fun _ => up h) (fun _ => ⟨up_meas _,rfl⟩)

lemma up_count (hh : 0 < h) : (rounded P hh).positiveCount = P.positiveCount := by
  unfold Instance.positiveCount Instance.tailCount
  apply Finset.sum_congr rfl
  intro i _
  change ((P.law i).map (up h) (Ioi 0)).toReal = _
  have he : up h ⁻¹' Ioi 0 = Ioi 0 := by
    ext x
    change 0 < up h x ↔ 0 < x
    by_cases hx : x ≤ 0
    · simp [up,Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hx hh.le),not_lt.mpr hx]
    exact iff_of_true (lt_min ((not_le.mp hx).trans_le
      ((div_le_iff₀ hh).mp (Nat.le_ceil (x/h)))) zero_lt_one) (not_le.mp hx)
  rw [Measure.map_apply (up_meas _) measurableSet_Ioi,he]

variable (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
include hb in
lemma up_max (hh : 0 < h) :
    P.expectedMaximum ≤ (rounded P hh).expectedMaximum ∧
    (rounded P hh).expectedMaximum ≤ P.expectedMaximum + h := by
  have hp := up_values P hh
  have hi := P.integrable_maximum_of_bounded hb
  have hj := hp.integrable_comp_of_integrable
    ((rounded P hh).integrable_maximum_of_bounded (rounded_bounded P hh))
  have he := integral_map (μ:=P.valuesLaw) hp.measurable.aemeasurable
    Instance.measurable_maximum.aestronglyMeasurable
  rw [hp.map_eq] at he
  unfold Instance.expectedMaximum
  rw [he]
  constructor
  · apply integral_mono_ae hi hj
    have ha : ∀ᵐ x ∂P.valuesLaw, ∀ i, x i ≤ 1 := ae_all_iff.mpr fun i =>
      (measurePreserving_eval P.law i).quasiMeasurePreserving.ae (hb i)
    filter_upwards [ha] with x hx
    exact Instance.maximum_le _ (Instance.maximum_nonnegative _) (fun i =>
      (up_ge hh (hx i)).trans (Instance.le_maximum (fun j => up h (x j)) i))
  have hle := integral_mono_ae hj (hi.add (integrable_const h))
    (P.ae_nonnegative.mono fun x hx =>
      Instance.maximum_le _ (add_nonneg (Instance.maximum_nonnegative _) hh.le) fun i =>
        (up_le hh (hx i)).trans (add_le_add (Instance.le_maximum _ i) le_rfl))
  simp only [Pi.add_apply,integral_add hi (integrable_const h),integral_const,probReal_univ,one_smul] at hle
  exact hle

include hb in
lemma up_mean (hh : 0 < h) (i : Fin n) : means P i ≤ means (rounded P hh) i := by
  have hi := P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hb) i
  have hj := (rounded P hh).integrable_maximum_iff.mp
    ((rounded P hh).integrable_maximum_of_bounded (rounded_bounded P hh)) i
  have hp : MeasurePreserving (up h) (P.law i) ((rounded P hh).law i) := ⟨up_meas _,rfl⟩
  have he := integral_map (μ:=P.law i) hp.measurable.aemeasurable
    (measurable_id (α:=ℝ)).aestronglyMeasurable
  rw [hp.map_eq] at he
  exact (integral_mono_ae hi (hp.integrable_comp_of_integrable hj)
    ((hb i).mono fun _ hx => up_ge hh hx)).trans_eq he.symm

variable {S : Type} [MeasurableSpace S] (π : Plan n S)

def upPlan (h : ℝ) : Plan n S where
  rank := π.rank
  earlier := π.earlier
  accept s x i := π.accept s (fun j => up h (x j)) i
  observable s i _ _ he := π.observable s i _ _ fun j hj => congrArg (up h) (he j hj)
  measurable i := (π.measurable i).preimage
    ((measurable_pi_lambda _ fun j => (up_meas h).comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
      measurable_snd)

lemma upPlan_cap (hh : 0 < h) (ht : π.TakesCap 1) : (upPlan π h).TakesCap 1 :=
  fun s x i hi => ht s (fun j => up h (x j)) i (up_cap hh hi)

lemma upPlan_point (hh : 0 < h) (z : Values n × S) (hz : ∀ i, 0 ≤ z.1 i) (i : Option (Fin n)) :
    test π i ((fun j => up h (z.1 j)),z.2) ≤ test (upPlan π h) i z + h := by
  let z' : Values n × S := (fun j => up h (z.1 j),z.2)
  cases i with
  | none =>
    change π.reward z' ≤ (upPlan π h).reward z + h
    by_cases hex : ∃ j, π.wins z'.2 z'.1 j
    · obtain ⟨j,hj⟩ := hex
      rw [π.reward_of_wins z' j hj,(upPlan π h).reward_of_wins z j hj]
      exact up_le hh (hz j)
    have he : π.reward z' = 0 := Finset.sum_eq_zero fun j _ =>
      indicator_of_notMem (show z' ∉ π.selected j from fun h => hex ⟨j,h⟩) _
    have he' : (upPlan π h).reward z = 0 := Finset.sum_eq_zero fun j _ =>
      indicator_of_notMem (show z ∉ (upPlan π h).selected j from fun h => hex ⟨j,h⟩) _
    rw [he,he',zero_add]; exact hh.le
  | some j =>
    have he : test π (some j) z' = test (upPlan π h) (some j) z := by
      by_cases h₁ : z' ∈ π.reached j
      · exact (indicator_of_mem h₁ (fun _ => (1:ℝ))).trans (indicator_of_mem
          (show z ∈ (upPlan π h).reached j from h₁) (fun _ => (1:ℝ))).symm
      exact (indicator_of_notMem h₁ (fun _ => (1:ℝ))).trans (indicator_of_notMem
          (show z ∉ (upPlan π h).reached j from h₁) (fun _ => (1:ℝ))).symm
    exact he.le.trans (le_add_of_nonneg_right hh.le)

include hb in
lemma upPlan_result (hh : 0 < h) (μ : Measure S) [IsProbabilityMeasure μ] (i : Option (Fin n)) :
    result π (rounded P hh) μ i ≤ result (upPlan π h) P μ i + h := by
  have hp := (up_values P hh).prod (MeasurePreserving.id μ)
  have he := integral_map (μ:=P.valuesLaw.prod μ) hp.measurable.aemeasurable (test_meas π i).aestronglyMeasurable
  rw [hp.map_eq] at he
  rw [result_int,result_int,he]
  have hi := hp.integrable_comp_of_integrable (test_int π _ ((rounded P hh).integrable_maximum_of_bounded
    (rounded_bounded P hh)) μ i)
  have hj := test_int (upPlan π h) P (P.integrable_maximum_of_bounded hb) μ i
  have hh' := integral_mono_ae hi (hj.add (integrable_const h))
    (((measurePreserving_fst (μ:=P.valuesLaw) (ν:=μ)).quasiMeasurePreserving.ae P.ae_nonnegative).mono
      fun z hz => upPlan_point π hh z hz i)
  simp only [Pi.add_apply,integral_add hj (integrable_const h),integral_const,probReal_univ,one_smul] at hh'
  exact hh'

end FreeOrder.Upper.Slots
end
