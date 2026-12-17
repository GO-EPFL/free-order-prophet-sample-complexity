import FreeOrder.FullInfo.Split

/-! A reserve of labels can use any order. Its Bellman value dominates
the rule accepting the first positive offer. -/
open MeasureTheory Finset Cert.Order
noncomputable section
namespace FreeOrder.FullInfo.Split

variable {I : Type*} [DecidableEq I] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : I → Ω → ℝ} {c : I → ℝ}

def mean (μ : Measure Ω) (X : I → Ω → ℝ) (i : I) := ∫ w, X i w ∂μ
def positive (μ : Measure Ω) (X : I → Ω → ℝ) (i : I) := μ.real {w | 0 < X i w}

omit [DecidableEq I] in
lemma step_value (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hc : ∀ i, 0 ≤ c i) (i : I) (x : ℝ) :
    mean μ X i + (1 - positive μ X i)*x ≤ bonusStep (option μ X) c i x := by
  let s := {w | 0 < X i w}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (hm i)
  have h : (∫ w, X i w + sᶜ.indicator (fun _ => x) w ∂μ) ≤ option μ X i x := by
    refine integral_mono ((hi i).add ((integrable_const x).indicator hs.compl))
      ((integrable_const x).sup (hi i)) ?_
    intro w
    change X i w + sᶜ.indicator (fun _ => x) w ≤ max x (X i w)
    by_cases he : w ∈ s
    · rw [Set.indicator_of_notMem (show w ∉ sᶜ from fun h => h he),add_zero]
      exact le_max_right _ _
    · rw [Set.indicator_of_mem (show w ∈ sᶜ from he)]
      exact (add_le_of_nonpos_left (not_lt.mp he)).trans (le_max_left _ _)
  rw [integral_add (hi i) ((integrable_const _).indicator hs.compl),
    integral_indicator_const x hs.compl,measureReal_compl hs,probReal_univ,smul_eq_mul] at h
  exact h.trans (le_add_of_nonneg_right (hc i))

omit [DecidableEq I] in
lemma eval_nonneg (hi : ∀ i, Integrable (X i) μ) (hc : ∀ i, 0 ≤ c i) (l : List I) :
    0 ≤ evaluate (bonusStep (option μ X) c) l := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => exact ih.trans ((priceOption hi i _).trans (le_add_of_nonneg_right (hc i)))

def rawGain (s : Finset I) (m p : I → ℝ) :=
  ∑ i ∈ s, m i * (1 - ∑ j ∈ s.erase i, p j)

theorem rawGain_insert {s : Finset I} {i : I} (hs : i ∉ s) (m p : I → ℝ)
    (hm : ∀ j, 0 ≤ m j) (hp : ∀ j, 0 ≤ p j) :
    rawGain (insert i s) m p ≤ m i + (1-p i)*rawGain s m p := by
  rw [rawGain,sum_insert hs,erase_insert hs,rawGain,Finset.mul_sum]
  apply add_le_add
  · exact mul_le_of_le_one_right (hm _) (sub_le_self _ (sum_nonneg fun j _ => hp j))
  apply sum_le_sum
  intro j hj
  have hne : j ≠ i := by rintro rfl; contradiction
  rw [Finset.erase_insert_of_ne hne.symm,Finset.sum_insert (by simp [hs])]
  have hsum := sum_nonneg (s:=s.erase j) (fun t _ => hp t)
  linarith only [mul_nonneg (mul_nonneg (hm j) (hp i)) hsum]

theorem reserve_order (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hc : ∀ i, 0 ≤ c i)
    (l : List I) (hl : l.Nodup) :
    rawGain l.toFinset (mean μ X) (positive μ X) ≤ evaluate (bonusStep (option μ X) c) l := by
  induction l with
  | nil => simp [evaluate,rawGain]
  | cons i l ih =>
    have hu : positive μ X i ≤ 1 := measureReal_le_one
    obtain ⟨hnot,hl'⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,evaluate]
    exact (rawGain_insert (by simpa using hnot : i ∉ l.toFinset) _ _
      (fun j => integral_nonneg_of_ae (hn j)) (fun _ => measureReal_nonneg)).trans
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih hl') (sub_nonneg.mpr hu))).trans
        (step_value hm hi hc i _))

variable [Fintype I]

lemma gain_raw (s : Finset I) (m p : I → ℝ) : gain s m p = rawGain s m p := by
  have he (i : I) : (∑ j ∈ univ.erase i, pick s j*p j) = ∑ j ∈ s.erase i, p j := by
    have hf : ((univ : Finset I).erase i).filter (fun j => j ∈ s) = s.erase i := by
      ext j
      simp [and_comm]
    simp only [pick,ite_mul,one_mul,zero_mul,← Finset.sum_filter,hf]
  unfold gain rawGain
  simp_rw [he]
  simp [pick,ite_mul]

theorem reserve_value (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hc : ∀ i, 0 ≤ c i) (s : Finset I) :
    gain s (mean μ X) (positive μ X) ≤ evaluate (bonusStep (option μ X) c) s.toList := by
  rw [gain_raw]
  simpa using reserve_order hm hi hn hc s.toList (Finset.nodup_toList _)

end FreeOrder.FullInfo.Split
end
