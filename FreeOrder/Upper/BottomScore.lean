import FreeOrder.Upper.BottomSlotRate
import FreeOrder.Upper.BottomCutoff
import FreeOrder.Upper.HeavyScore

/-! Stability of every ordered cut policy, using no continuity of the laws.
The Bellman comparison charges each marginal only once. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Grouping FreeOrder.Upper.Clock
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots
variable {n : ℕ} (P Q : Instance n) (R : Rule n) {D : ℝ}

def CutError (D : ℝ) : Prop :=
  ∀ A : Fin n → Set ℝ, (∀ i, PositiveCut (A i)) →
    (∑ i, |(P.law i).real (A i) - (Q.law i).real (A i)|) ≤ D

lemma cut_product (h : CutError P Q D) (A : Fin n → Set ℝ) (hA : ∀ i, PositiveCut (A i)) :
    survive (fun i => (P.law i).real (A i)) - survive (fun i => (Q.law i).real (A i)) ≤ D := by
  refine le_trans (b := ∑ i, |(P.law i).real (A i) - (Q.law i).real (A i)|) ?_ (h A hA)
  apply product_error _ _ _ _
    (fun _ _ => sub_nonneg.mpr measureReal_le_one) (fun _ _ => sub_le_self _ measureReal_nonneg)
    (fun _ _ => sub_nonneg.mpr measureReal_le_one) (fun _ _ => sub_le_self _ measureReal_nonneg)
    (fun _ _ => abs_nonneg _)
  intro i _
  linarith only [neg_le_abs ((P.law i).real (A i) - (Q.law i).real (A i))]

lemma symmetry (h : CutError P Q D) : CutError Q P D := by
  intro A hA
  simpa only [abs_sub_comm] using h A hA

theorem max_error (h : CutError P Q D) (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (hQ : ∀ i, ∀ᵐ x ∂Q.law i, x ≤ 1) :
    P.expectedMaximum - Q.expectedMaximum ≤ D := by
  rw [max_by_tails P hP,max_by_tails Q hQ]
  have hi : IntegrableOn (fun x => 1-survive (Pooling.tail P x)) (Ioc (0:ℝ) 1) :=
    Pooling.actual_integrable P
  have hj : IntegrableOn (fun x => 1-survive (Pooling.tail Q x)) (Ioc (0:ℝ) 1) :=
    Pooling.actual_integrable Q
  rw [← integral_sub hi hj]
  have hx (x : ℝ) (hx : x ∈ Ioc 0 1) :
      (1-survive (Pooling.tail P x)) - (1-survive (Pooling.tail Q x)) ≤ D := by
    rw [sub_sub_sub_cancel_left]
    exact cut_product Q P (symmetry P Q h) (fun _ => Ioi x)
      (fun _ => ⟨Ioi_subset_Ioi hx.1.le,isUpperSet_Ioi _⟩)
  have hh := setIntegral_mono_on (hi.sub hj) (integrable_const (μ:=volume.restrict (Ioc (0:ℝ) 1)) D)
    measurableSet_Ioc hx
  simpa only [Pi.sub_apply,setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,
    one_smul] using hh

def acceptedTail (i : Fin n) (x : ℝ) :=
  (P.law i).real (R.take i ∩ Ioi x)

lemma accepted_integral (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (i : Fin n) :
    income R P i i = ∫ t in Ioc (0:ℝ) 1, acceptedTail P R i t := by
  let f := (R.take i).indicator (id : ℝ → ℝ)
  have hfi : Measurable f := measurable_id.indicator (R.measurable i)
  have hfb : ∀ᵐ x ∂P.law i, f x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [P.nonnegative i,hP i] with x hx hy
    by_cases h : x ∈ R.take i
    · rw [show f x = x from indicator_of_mem h _]; exact ⟨hx,hy⟩
    rw [show f x = 0 from indicator_of_notMem h _]; exact ⟨le_rfl,zero_le_one⟩
  have he := Ranks.integral_eq_bounded_strict_layercake (P.law i) hfi 1 hfb
  refine he.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  apply congrArg (P.law i).real
  ext x
  by_cases hx : x ∈ R.take i
  · simp [hx,f]
  simp [hx,f,not_lt.mpr (le_of_lt ht.1)]

lemma accepted_integrable (i : Fin n) :
    IntegrableOn (acceptedTail P R i) (Ioc (0:ℝ) 1) := by
  have hm : Antitone (acceptedTail P R i) := fun _ _ h =>
    measureReal_mono (inter_subset_inter (Subset.refl _) (Ioi_subset_Ioi h))
  apply Integrable.of_bound hm.measurable.aestronglyMeasurable 1
  filter_upwards with x
  unfold acceptedTail
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem income_error (h : CutError P Q D) (hu : ∀ i, IsUpperSet (R.take i))
    (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (hQ : ∀ i, ∀ᵐ x ∂Q.law i, x ≤ 1) :
    (∑ i, |income R P i i-income R Q i i|) ≤ D := by
  let f := fun i t => |acceptedTail P R i t - acceptedTail Q R i t|
  have hi (i : Fin n) : IntegrableOn (f i) (Ioc (0:ℝ) 1) :=
    ((accepted_integrable P R i).sub (accepted_integrable Q R i)).abs
  have he (i : Fin n) : |income R P i i-income R Q i i| ≤ ∫ t in Ioc (0:ℝ) 1, f i t := by
    rw [accepted_integral P R hP,accepted_integral Q R hQ,← integral_sub
      (accepted_integrable P R i) (accepted_integrable Q R i)]
    exact abs_integral_le_integral_abs
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)).trans ?_
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have hh := integral_mono (integrable_finsetSum Finset.univ (fun i _ => hi i)) (integrable_const D)
    (fun t => h (fun i => R.take i ∩ Ioi t) (fun i => ⟨inter_subset_left.trans (R.positive i),
      (hu i).inter (isUpperSet_Ioi _)⟩))
  simpa only [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,
    one_smul] using hh

def proceeds (S : Finset (Fin n)) :=
  ∑ i ∈ S, (∏ j ∈ S, if R.time j < R.time i then 1-p R P j j else 1) * income R P i i

lemma proceeds_step {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (ht : ∀ j ∈ S, R.time i ≤ R.time j) :
    proceeds P R S = income R P i i + (1-p R P i i)*proceeds P R (S.erase i) := by
  unfold proceeds
  rw [← Finset.add_sum_erase S _ hi,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · rw [Finset.prod_eq_one (fun j hj => if_neg (not_lt.mpr (ht j hj))),one_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hlt := lt_of_le_of_ne (ht j (Finset.mem_erase.mp hj).2)
    (R.inj.ne (Finset.mem_erase.mp hj).1.symm)
  rw [← Finset.mul_prod_erase S _ hi, if_pos hlt,mul_assoc]

lemma income_cap (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (i : Fin n) :
    income R P i i ≤ p R P i i := by
  have hi := P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hP) i
  unfold income p
  rw [← integral_indicator_one (R.measurable i)]
  apply integral_mono_ae (hi.indicator (R.measurable i)) ((integrable_const _).indicator (R.measurable i))
  filter_upwards [hP i] with x hx
  by_cases h : x ∈ R.take i
  · rw [indicator_of_mem h,indicator_of_mem h]
    exact hx
  rw [indicator_of_notMem h,indicator_of_notMem h]

theorem proceeds_unit (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (S : Finset (Fin n)) :
    proceeds P R S ∈ Icc (0:ℝ) 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · simp [he,proceeds]
    obtain ⟨i,hi,ht⟩ := Finset.exists_min_image S R.time he
    have hh := ih (S.erase i) (Finset.erase_ssubset hi)
    rw [proceeds_step P R hi ht]
    have hp : 0 ≤ 1-p R P i i := sub_nonneg.mpr measureReal_le_one
    exact ⟨add_nonneg (income_nonneg R P i i) (mul_nonneg hp hh.1),
      (add_le_add (income_cap P R hP i) (mul_le_of_le_one_right hp hh.2)).trans_eq (by ring)⟩

theorem proceeds_error (hQ : ∀ i, ∀ᵐ x ∂Q.law i, x ≤ 1) (S : Finset (Fin n)) :
    proceeds P R S - proceeds Q R S ≤
      ∑ i ∈ S, (|income R P i i-income R Q i i| + |p R P i i - p R Q i i|) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · simp [he,proceeds]
    obtain ⟨i,hi,ht⟩ := Finset.exists_min_image S R.time he
    have hh := ih (S.erase i) (Finset.erase_ssubset hi)
    rw [proceeds_step P R hi ht,proceeds_step Q R hi ht,← Finset.add_sum_erase S _ hi]
    have hpp : 0 ≤ p R P i i := measureReal_nonneg
    have hp : 0 ≤ 1-p R P i i := sub_nonneg.mpr measureReal_le_one
    have hm := mul_le_mul_of_nonneg_left hh hp
    have hsum := Finset.sum_nonneg (s:=S.erase i)
      (fun j _ => add_nonneg (abs_nonneg (income R P j j-income R Q j j)) (abs_nonneg (p R P j j-p R Q j j)))
    have hb := mul_le_of_le_one_left hsum (sub_le_self _ hpp)
    have hz := proceeds_unit Q R hQ (S.erase i)
    have hl := mul_le_mul_of_nonneg_right (neg_le_abs (p R P i i-p R Q i i)) hz.1
    have hu := mul_le_of_le_one_right (abs_nonneg (p R P i i-p R Q i i)) hz.2
    linarith only [hm,hb,hl,hu,le_abs_self (income R P i i - income R Q i i)]

def reachesAt (i : Fin n) :=
  ∏ j, if R.time j < R.time i then 1-p R P j j else 1

lemma base_reach_eq (i : Fin n) :
    (baseSchedule R).plan.reachProbability P (Measure.dirac ()) i = reachesAt P R i := by
  rw [Schedule.reachProbability_eq,integral_dirac]
  apply Finset.prod_congr rfl
  intro j _
  have he : before ((baseSchedule R).time ()) j i ↔ R.time j < R.time i := by
    refine ⟨fun h => h.elim id (fun hp => ((ne_of_lt hp.2) (R.inj hp.1)).elim),Or.inl⟩
  by_cases h : R.time j < R.time i
  · have hset : (baseSchedule R).rejectBefore () i j = (R.take j)ᶜ := by
      ext x
      simp only [Schedule.rejectBefore,mem_setOf_eq,he,h,true_implies]
      rfl
    rw [hset,probReal_compl_eq_one_sub (R.measurable j),if_pos h]
    rfl
  have hset : (baseSchedule R).rejectBefore () i j = univ := by
    ext x
    simp only [Schedule.rejectBefore,mem_setOf_eq,he,h,false_implies,mem_univ]
  rw [hset,probReal_univ,if_neg h]

lemma base_value_eq (hP : Integrable Instance.maximum P.valuesLaw) :
    (baseSchedule R).plan.payoff P (Measure.dirac ()) = proceeds P R Finset.univ := by
  rw [Schedule.payoff_eq _ _ hP,integral_dirac]
  apply Finset.sum_congr rfl
  intro i _
  have h := base_reach_eq P R i
  rw [Schedule.reachProbability_eq,integral_dirac,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    Schedule.rejectBefore_self,probReal_univ,mul_one] at h
  rw [h]
  rfl

theorem reward_error (h : CutError P Q D) (hu : ∀ i, IsUpperSet (R.take i))
    (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (hQ : ∀ i, ∀ᵐ x ∂Q.law i, x ≤ 1) :
    (baseSchedule R).plan.payoff P (Measure.dirac ()) -
      (baseSchedule R).plan.payoff Q (Measure.dirac ()) ≤ 2*D := by
  rw [base_value_eq P R (P.integrable_maximum_of_bounded hP),
    base_value_eq Q R (Q.integrable_maximum_of_bounded hQ),two_mul]
  have hh := proceeds_error P Q R hQ Finset.univ
  rw [Finset.sum_add_distrib] at hh
  exact hh.trans (add_le_add (income_error P Q R h hu hP hQ)
    (h R.take (fun i => ⟨R.positive i,hu i⟩)))

theorem reach_error (h : CutError P Q D) (hu : ∀ i, IsUpperSet (R.take i)) (i : Fin n) :
    (baseSchedule R).plan.reachProbability P (Measure.dirac ()) i -
      (baseSchedule R).plan.reachProbability Q (Measure.dirac ()) i ≤ D := by
  let A := fun j => if R.time j < R.time i then R.take j else ∅
  have ha (j : Fin n) : PositiveCut (A j) := by
    unfold A
    split
    · exact ⟨R.positive _,hu _⟩
    exact ⟨empty_subset _, isUpperSet_empty⟩
  have he (X : Instance n) : reachesAt X R i = survive (fun j => (X.law j).real (A j)) := by
    apply Finset.prod_congr rfl
    intro j _
    unfold A p
    by_cases h : R.time j < R.time i <;> simp [h]
  rw [base_reach_eq,base_reach_eq,he,he]
  exact cut_product P Q h A ha

theorem all_score_errors (h : CutError P Q D) (hu : ∀ i, IsUpperSet (R.take i))
    (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (hQ : ∀ i, ∀ᵐ x ∂Q.law i, x ≤ 1)
    {C : ℝ} (hC : C ∈ Icc (0:ℝ) 1) (i : Option (Fin n)) :
    |score P C (baseSchedule R).plan i - score Q C (baseSchedule R).plan i| ≤ 3*D := by
  have hn : 0 ≤ D := (Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans
    (h R.take (fun i => ⟨R.positive i,hu i⟩))
  have hs := symmetry P Q h
  cases i with
  | none =>
    have e1 := reward_error P Q R h hu hP hQ
    have e2 := reward_error Q P R hs hu hQ hP
    have e3 := mul_le_mul_of_nonneg_left (max_error Q P hs hQ hP) hC.1
    have e4 := mul_le_mul_of_nonneg_left (max_error P Q h hP hQ) hC.1
    simp only [score]
    exact abs_sub_le_iff.mpr ⟨by linarith only [e1,e3,mul_le_of_le_one_left hn hC.2],
      by linarith only [e2,e4,mul_le_of_le_one_left hn hC.2]⟩
  | some i =>
    simp only [score]
    rw [sub_sub_sub_cancel_right]
    exact (abs_sub_le_iff.mpr ⟨reach_error P Q R h hu i,reach_error Q P R hs hu i⟩).trans (by linarith)

end FreeOrder.Upper.Slots
end
