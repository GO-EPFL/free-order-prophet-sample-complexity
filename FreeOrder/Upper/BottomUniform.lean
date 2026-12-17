import FreeOrder.Upper.BottomGrid

/-! On one measurable good event the empirical masses agree with all
open and closed positive upper cuts. The grid is used only in the proof. -/
open MeasureTheory Set FreeOrder.Model
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Grouping
variable {n k : ℕ} (P : Instance n) (s : Finset (Fin n)) {d L : ℝ}

def cutFailure (P : Instance n) (s : Finset (Fin n)) (d : ℝ) (A : Set ℝ) :
    Set (Reservoir n k) := {y | d < |estimate s y A - groupMass P s A|}

lemma cutFailure_meas (d : ℝ) {A : Set ℝ} (ha : MeasurableSet A) :
    MeasurableSet (cutFailure (k:=k) P s d A) :=
  measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((estimate_measurable s ha).sub measurable_const))

lemma cutFailure_bound (hM : groupMass P s (Ioi 0) ≤ L) (hd : 0 < d)
    (hk : 1 ≤ k) {A : Set ℝ} (ha : MeasurableSet A) (ha' : A ⊆ Ioi 0) :
    (P.reservoirLaw k).real (cutFailure P s d A) ≤ (L+3*L^2)/(k^2*d^4) := by
  have hb := (groupMass_mono P s ha').trans hM
  refine (group_event_bad P s ha hk hd).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact add_le_add hb (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (groupMass_nonneg P s _) hb 2) (by norm_num))

def grid (hd : 0 < d) (j : ℕ) := brackets P s (j*d) (mul_nonneg (Nat.cast_nonneg _) hd.le)

def failAt (hd : 0 < d) (j : ℕ) : Set (Reservoir n k) :=
  cutFailure P s d (grid P s hd j).lo ∪ cutFailure P s d (grid P s hd j).hi

def failedGrid (L : ℝ) (hd : 0 < d) : Set (Reservoir n k) :=
  ⋃ j ∈ Finset.range (⌊L/d⌋₊+2), failAt P s hd j

lemma failedGrid_meas (L : ℝ) (hd : 0 < d) :
    MeasurableSet (failedGrid (k:=k) P s L hd) :=
  MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    (cutFailure_meas P s d (grid P s hd j).lo_meas).union
    (cutFailure_meas P s d (grid P s hd j).hi_meas)

lemma failedGrid_bound (hM : groupMass P s (Ioi 0) ≤ L) (hd : 0 < d) (hk : 1 ≤ k) :
    (P.reservoirLaw k).real (failedGrid P s L hd) ≤ (L/d+2)*(2*((L+3*L^2)/(k^2*d^4))) := by
  have hL := (groupMass_nonneg P s _).trans hM
  let R := Finset.range (⌊L/d⌋₊+2)
  refine (measureReal_biUnion_finset_le (μ:=P.reservoirLaw k) R (failAt P s hd)).trans ?_
  have hf (j : ℕ) : (P.reservoirLaw k).real (failAt P s hd j) ≤ 2*((L+3*L^2)/(k^2*d^4)) := by
    rw [two_mul]
    exact (measureReal_union_le _ _).trans
      (add_le_add (cutFailure_bound P s hM hd hk (grid P s hd j).lo_meas (grid P s hd j).lo_pos)
        (cutFailure_bound P s hM hd hk (grid P s hd j).hi_meas (grid P s hd j).hi_pos))
  refine (Finset.sum_le_sum (s:=R) fun j _ => hf j).trans ?_
  simp only [R,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (Nat.floor_le (div_nonneg hL hd.le)) le_rfl) (by positivity)

theorem simultaneous_cuts (hM : groupMass P s (Ioi 0) ≤ L) (hd : 0 < d)
    (y : Reservoir n k) (hy : y ∉ failedGrid P s L hd)
    (S : Set ℝ) (hS : PositiveCut S) : |estimate s y S-groupMass P s S| ≤ 3*d := by
  let p := groupMass P s S
  let j := ⌊p/d⌋₊
  have hp : 0 ≤ p := groupMass_nonneg P s S
  have hL : p ≤ L := (groupMass_mono P s hS.1).trans hM
  have hj : j ≤ ⌊L/d⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hL hd.le)
  have hlow : (j:ℝ)*d ≤ p := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hp hd.le))
  have hhigh : p < ((j:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have htest (i : ℕ) (hi : i ≤ j+1) : y ∉ failAt P s hd i := fun h =>
    hy (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),h⟩⟩)
  apply abs_sub_le_iff.mpr
  constructor
  · have hpi : p < ((j+1:ℕ):ℝ)*d := by simpa using hhigh
    obtain ⟨hs,hu⟩ := (grid P s hd (j+1)).upper S hS hpi
    have he : |estimate s y (grid P s hd (j+1)).lo-groupMass P s (grid P s hd (j+1)).lo| ≤ d :=
      le_of_not_gt fun h => htest _ le_rfl (Or.inl h)
    push_cast at hu
    change _ - p ≤ _
    linarith only [hd,hlow,hu,(abs_le.mp he).2,estimate_mono s y hs]
  · have he0 : 0 ≤ estimate s y S := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num
    change p - _ ≤ _
    by_cases hj0 : j = 0
    · rw [hj0,Nat.cast_zero] at hhigh
      linarith
    have hcast : ((j-1:ℕ):ℝ) = j-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hpi : ((j-1:ℕ):ℝ)*d < p := by rw [hcast]; linarith
    obtain ⟨hs,hu⟩ := (grid P s hd (j-1)).lower S hS hpi
    have he : |estimate s y (grid P s hd (j-1)).hi-groupMass P s (grid P s hd (j-1)).hi| ≤ d :=
      le_of_not_gt fun h => htest (j-1) (by omega) (Or.inr h)
    linarith only [hhigh,hu,(abs_le.mp he).1,estimate_mono s y hs,congrArg (·*d) hcast]


lemma groupMass_le_total (hp : P.positiveCount ≤ L) : groupMass P s (Ioi 0) ≤ L :=
  le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun _ _ _ => measureReal_nonneg)) hp

def groupedFailure (P : Instance n) (J : Finset (Fin n)) (L : ℝ) (hd : 0 < d) :
    Set (Reservoir n k) :=
  failedGrid P Jᶜ L hd ∪ ⋃ i ∈ J, failedGrid P {i} L hd

theorem grouped_bound (J : Finset (Fin n)) (hp : P.positiveCount ≤ L)
    (hd : 0 < d) (hk : 1 ≤ k) :
    MeasurableSet (groupedFailure (k:=k) P J L hd) ∧
    (P.reservoirLaw k).real (groupedFailure P J L hd) ≤
      (J.card+1 : ℝ)*((L/d+2)*(2*((L+3*L^2)/(k^2*d^4)))) := by
  refine ⟨(failedGrid_meas _ _ _ _).union
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => failedGrid_meas P {i} L hd),?_⟩
  refine (measureReal_union_le _ _).trans ?_
  rw [add_mul,one_mul,add_comm]
  refine add_le_add ?_ (failedGrid_bound P _ (groupMass_le_total P _ hp) hd hk)
  apply (measureReal_biUnion_finset_le (μ:=P.reservoirLaw k) J
    (fun i => failedGrid P {i} L hd)).trans
  refine (Finset.sum_le_sum (s:=J) fun i _ =>
    failedGrid_bound P {i} (groupMass_le_total P _ hp) hd hk).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]

theorem grouped_cuts (J : Finset (Fin n)) (hp : P.positiveCount ≤ L)
    (hd : 0 < d) (y : Reservoir n k) (hy : y ∉ groupedFailure P J L hd)
    (A : Fin n → Set ℝ) (hA : ∀ i ∈ J, PositiveCut (A i)) (B : Set ℝ) (hB : PositiveCut B) :
    (∑ i ∈ J, |estimate {i} y (A i) - groupMass P {i} (A i)|) +
     |estimate Jᶜ y B - groupMass P Jᶜ B| ≤ (J.card+1 : ℝ)*(3*d) := by
  have hs (i : Fin n) (hi : i ∈ J) : y ∉ failedGrid P {i} L hd :=
    fun h => hy (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,h⟩⟩))
  have h := Finset.sum_le_sum (s:=J) (fun i hi => simultaneous_cuts P {i}
    (groupMass_le_total P _ hp) hd y (hs i hi) (A i) (hA i hi))
  rw [Finset.sum_const,nsmul_eq_mul] at h
  rw [add_mul,one_mul]
  exact add_le_add h (simultaneous_cuts P _ (groupMass_le_total P _ hp) hd y
    (fun h => hy (Or.inl h)) B hB)

end FreeOrder.Upper.Grouping
end
