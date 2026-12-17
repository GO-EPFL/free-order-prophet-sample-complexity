import FreeOrder.Upper.BottomSlotTransfer
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The auxiliary product is made of one independent offer per slot.
Each nonzero component is a weighted copy of the corresponding
positive part of the true law. No zero observation can qualify. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Clock
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots
variable {n m : ℕ} (R : Rule m) (P : Instance n) (μ : Fin n → Measure (Fin m))

def piece (j : Fin m) (i : Fin n) :=
  ENNReal.ofReal (w μ i j) • (P.law i).restrict (Ioi (0:ℝ))

def auxiliaryLaw (j : Fin m) : Measure ℝ :=
  (∑ i, piece P μ j i) + ENNReal.ofReal (1-slotMass P μ j) • Measure.dirac 0

lemma auxiliary_prob (hM : ∀ j, slotMass P μ j ≤ 1) (j : Fin m) :
    IsProbabilityMeasure (auxiliaryLaw P μ j) := by
  constructor
  have he : (∑ i, piece P μ j i) univ = ENNReal.ofReal (slotMass P μ j) := by
    rw [Measure.finsetSum_apply,slotMass,ENNReal.ofReal_sum_of_nonneg
      (fun i _ => mul_nonneg (w_nonneg μ i j) measureReal_nonneg)]
    apply Finset.sum_congr rfl
    intro i _
    rw [piece,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.ofReal_mul (w_nonneg μ i j),measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hn : 0 ≤ slotMass P μ j :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (w_nonneg _ _ _) measureReal_nonneg
  rw [auxiliaryLaw,Measure.add_apply,he,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
    ← ENNReal.ofReal_add hn (sub_nonneg.mpr (hM j)),add_sub_cancel,ENNReal.ofReal_one]

def auxiliary (hM : ∀ j, slotMass P μ j ≤ 1) : Instance m where
  law := auxiliaryLaw P μ
  probability := auxiliary_prob P μ hM
  nonnegative j := by
    rw [auxiliaryLaw,ae_add_measure_iff,ae_finsetSum_measure_iff]
    constructor
    · intro i _
      exact Measure.ae_smul_measure ((P.nonnegative i).filter_mono ae_restrict_le) _
    apply Measure.ae_smul_measure
    simp [ae_dirac_eq]

lemma auxiliary_bounded (hM : ∀ j, slotMass P μ j ≤ 1)
    (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (j : Fin m) :
    ∀ᵐ x ∂(auxiliary P μ hM).law j, x ≤ 1 := by
  change ∀ᵐ x ∂auxiliaryLaw P μ j, x ≤ 1
  rw [auxiliaryLaw,ae_add_measure_iff,ae_finsetSum_measure_iff]
  constructor
  · intro i _
    exact Measure.ae_smul_measure ((hb i).filter_mono ae_restrict_le) _
  apply Measure.ae_smul_measure
  simp [ae_dirac_eq]

lemma auxiliary_mass (hM : ∀ j, slotMass P μ j ≤ 1) (j : Fin m)
    {A : Set ℝ} (ha : A ⊆ Ioi 0) :
    ((auxiliary P μ hM).law j).real A = ∑ i, w μ i j * (P.law i).real A := by
  have hzero : 0 ∉ A := fun h => lt_irrefl (0:ℝ) (ha h)
  change (auxiliaryLaw P μ j).real A = _
  rw [measureReal_def,auxiliaryLaw,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,
    indicator_of_notMem hzero,smul_zero,add_zero,Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun i _ => by unfold piece; rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [piece,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (w_nonneg _ _ _),Measure.restrict_apply' measurableSet_Ioi,inter_eq_left.mpr ha]
    rfl

lemma auxiliary_income (hM : ∀ j, slotMass P μ j ≤ 1) (j : Fin m)
    (hP : Integrable Instance.maximum P.valuesLaw) :
    income R (auxiliary P μ hM) j j = slotIncome R P μ j := by
  let f := (R.take j).indicator (id : ℝ → ℝ)
  have hf (i : Fin n) : Integrable f (P.law i) :=
    (P.integrable_maximum_iff.mp hP i).indicator (R.measurable j)
  have hi (i : Fin n) : Integrable f (piece P μ j i) :=
    (hf i).integrableOn.smul_measure ENNReal.ofReal_ne_top
  have hd : Integrable f (Measure.dirac 0) := integrable_dirac (by finiteness)
  change (∫ x, f x ∂auxiliaryLaw P μ j) = _
  rw [auxiliaryLaw,integral_add_measure (integrable_finsetSum_measure.mpr fun i _ => hi i)
    (hd.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_dirac,
    show f 0 = 0 from indicator_of_notMem (fun h => lt_irrefl (0:ℝ) (R.positive j h)) _,
    smul_zero,add_zero,integral_finsetSum_measure (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [piece,integral_smul_measure, ENNReal.toReal_ofReal (w_nonneg _ _ _),smul_eq_mul]
  unfold f income
  rw [integral_indicator (R.measurable _),Measure.restrict_restrict (R.measurable _),
    inter_eq_left.mpr (R.positive _),integral_indicator (R.measurable _)]


def baseSchedule : Schedule m Unit where
  time _ := R.time
  measurable_time _ := measurable_const
  take s := Prod.snd ⁻¹' R.take s
  measurable_take s := (R.measurable s).preimage measurable_snd

theorem base_reach (hM : ∀ j, slotMass P μ j ≤ 1) (s : Fin m) :
    (baseSchedule R).plan.reachProbability (auxiliary P μ hM) (Measure.dirac ()) s =
      expectedReach R P μ s := by
  rw [Schedule.reachProbability_eq,integral_dirac,expectedReach,survive]
  apply Finset.prod_congr rfl
  intro t _
  have he : before ((baseSchedule R).time ()) t s ↔ R.time t < R.time s := by
    refine ⟨fun h => h.elim id (fun hp => ((ne_of_lt hp.2) (R.inj hp.1)).elim),Or.inl⟩
  by_cases h : R.time t < R.time s
  · have hset : (baseSchedule R).rejectBefore () s t = (R.take t)ᶜ := by
      ext x
      simp only [Schedule.rejectBefore,mem_setOf_eq,he,h,true_implies]
      rfl
    rw [hset,probReal_compl_eq_one_sub (R.measurable t),auxiliary_mass P μ hM t (R.positive t)]
    simp only [col,beforeSlot,h,if_true,p]
  have hset : (baseSchedule R).rejectBefore () s t = univ := by
    ext x
    simp only [Schedule.rejectBefore,mem_setOf_eq,he,h,false_implies,mem_univ]
  rw [hset,probReal_univ]
  simp only [col,beforeSlot,if_neg h,Finset.sum_const_zero,sub_zero]

theorem base_payoff (hM : ∀ j, slotMass P μ j ≤ 1) (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    (baseSchedule R).plan.payoff (auxiliary P μ hM) (Measure.dirac ()) =
      ∑ s, expectedReach R P μ s * slotIncome R P μ s := by
  have hi := (auxiliary P μ hM).integrable_maximum_of_bounded (auxiliary_bounded P μ hM hb)
  rw [Schedule.payoff_eq _ _ hi,integral_dirac]
  apply Finset.sum_congr rfl
  intro s _
  have h := base_reach R P μ hM s
  rw [Schedule.reachProbability_eq,integral_dirac,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ s),Schedule.rejectBefore_self,probReal_univ,mul_one] at h
  rw [h]
  exact congrArg (expectedReach R P μ s * ·)
    (auxiliary_income R P μ hM s (P.integrable_maximum_of_bounded hb))

variable [∀ i, IsProbabilityMeasure (μ i)]

theorem total_income (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    (∑ s, slotIncome R P μ s) ≤ P.positiveCount := by
  have hi := P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hb)
  unfold slotIncome
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  have he : (P.law i).real (Ioi 0) = ∑ s, w μ i s * (P.law i).real (Ioi 0) := by
    rw [← Finset.sum_mul,w_sum,one_mul]
  change _ ≤ (P.law i).real (Ioi 0)
  rw [he]
  apply Finset.sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (w_nonneg _ _ _)
  rw [← integral_indicator_one measurableSet_Ioi]
  apply integral_mono_ae ((hi i).indicator (R.measurable s))
    ((integrable_const _).indicator measurableSet_Ioi)
  filter_upwards [hb i] with x hx
  by_cases h : x ∈ R.take s
  · rw [indicator_of_mem h,indicator_of_mem (R.positive s h)]
    exact hx
  rw [indicator_of_notMem h]
  exact indicator_nonneg (fun _ _ => zero_le_one) _

end FreeOrder.Upper.Slots
end
