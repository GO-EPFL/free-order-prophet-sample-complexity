import FreeOrder.Upper.BottomSlots

/-! A random map of labels into slots induces a valid plan, even when
several labels are assigned the same slot. Sorting by the label resolves
these ties before the first live observation. -/
noncomputable section
open MeasureTheory ProbabilityTheory FreeOrder.Model FreeOrder.Upper.Clock Set
open scoped Classical
namespace FreeOrder.Upper.Slots
variable {n m : ℕ}

structure Rule (m : ℕ) where
  time : Fin m → ℝ
  inj : Function.Injective time
  take : Fin m → Set ℝ
  measurable : ∀ s, MeasurableSet (take s)
  positive : ∀ s, take s ⊆ Ioi 0
  cap : ∀ s x, 1 ≤ x → x ∈ take s

abbrev Assignment (n m : ℕ) := Fin n → Fin m

variable (R : Rule m) (P : Instance n) (μ : Fin n → Measure (Fin m)) [∀ i, IsProbabilityMeasure (μ i)]

def schedule : Schedule n (Assignment n m) where
  time a i := R.time (a i)
  measurable_time _ := measurable_of_finite _
  take i := {z | z.2 ∈ R.take (z.1 i)}
  measurable_take i := by
    have he : {z : Assignment n m × ℝ | z.2 ∈ R.take (z.1 i)} =
        ⋃ s : Fin m, {a : Assignment n m | a i = s} ×ˢ R.take s := by ext; simp
    rw [he]
    exact MeasurableSet.iUnion fun s =>
      ((measurableSet_singleton s).preimage (measurable_pi_apply i)).prod (R.measurable s)

theorem schedule_cap : (schedule (n:=n) R).plan.TakesCap 1 :=
  fun _ _ _ h => R.cap _ _ h

theorem schedule_zero (a : Assignment n m) (x : Values n) (i : Fin n) (hi : x i = 0) :
    ¬ (schedule R).plan.accept a x i := fun h => (lt_irrefl (0:ℝ)) (hi ▸ R.positive (a i) h)

def w (i : Fin n) (s : Fin m) := (μ i).real {s}

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem w_nonneg (i : Fin n) (s : Fin m) : 0 ≤ w μ i s := measureReal_nonneg

theorem average (i : Fin n) (f : Fin m → ℝ) :
    (∫ s, f s ∂μ i) = ∑ s, w μ i s * f s := by
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul,w]

theorem w_sum (i : Fin n) : ∑ s, w μ i s = 1 := by
  simpa using (average μ i (fun _ => 1)).symm

def p (i : Fin n) (s : Fin m) := (P.law i).real (R.take s)
def income (i : Fin n) (s : Fin m) := ∫ x, (R.take s).indicator id x ∂P.law i

def through (s : Fin m) (i : Fin n) (t : Fin m) :=
  if R.time t ≤ R.time s then w μ i t * p R P i t else 0

def beforeSlot (s : Fin m) (i : Fin n) (t : Fin m) :=
  if R.time t < R.time s then w μ i t * p R P i t else 0

def pass (s : Fin m) (i : Fin n) (t : Fin m) :=
  if R.time t ≤ R.time s then 1-p R P i t else 1

theorem pass_unit (s : Fin m) (i : Fin n) (t : Fin m) : pass R P s i t ∈ Icc (0:ℝ) 1 := by
  unfold pass p
  split
  · exact ⟨sub_nonneg.mpr measureReal_le_one,sub_le_self _ measureReal_nonneg⟩
  exact ⟨zero_le_one,le_rfl⟩

theorem reject_bound (a : Assignment n m) (i j : Fin n) :
    pass R P (a i) j (a j) ≤ (P.law j).real ((schedule R).rejectBefore a i j) := by
  by_cases h : R.time (a j) ≤ R.time (a i)
  · rw [pass,if_pos h,p,← probReal_compl_eq_one_sub (R.measurable _)]
    exact measureReal_mono (fun x hx _ => hx)
  rw [pass,if_neg h]
  have he : (schedule R).rejectBefore a i j = univ := by
    apply eq_univ_of_forall
    intro x hx
    exact (h (hx.elim (fun ht => ht.le) (fun ht => ht.1.le))).elim
  rw [he,probReal_univ]

theorem pass_mean (s : Fin m) (j : Fin n) :
    (∫ t, pass R P s j t ∂μ j) = 1-row (through R P μ s) j := by
  rw [average,row,← w_sum μ j,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  unfold pass through
  split <;> ring

theorem event_integral (i : Fin n) (s : Fin m) :
    (∫ a : Assignment n m,
      (if a i = s then (1:ℝ) else 0) *
        (∏ j ∈ Finset.univ.erase i, pass R P s j (a j)) ∂Measure.pi μ) =
    w μ i s * (∏ j ∈ Finset.univ.erase i, (1-row (through R P μ s) j)) := by
  let f := fun j t => if j = i then (if t = s then (1:ℝ) else 0) else pass R P s j t
  have he (a : Assignment n m) : (if a i = s then (1:ℝ) else 0) *
      (∏ j ∈ Finset.univ.erase i, pass R P s j (a j)) = ∏ j, f j (a j) := by
    rw [← Finset.mul_prod_erase _ (fun j => f j (a j)) (Finset.mem_univ i)]
    refine congrArg₂ (· * ·) (by simp [f]) (Finset.prod_congr rfl ?_)
    exact fun j hj => (if_neg (Finset.mem_erase.mp hj).1).symm
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply congrArg₂ (· * ·)
  · simpa only [f,w,if_true,Set.indicator_apply,mem_singleton_iff,Pi.one_apply] using
      (integral_indicator_one (μ:=μ i) (measurableSet_singleton s))
  apply Finset.prod_congr rfl
  intro j hj
  simpa only [f,if_neg (Finset.mem_erase.mp hj).1] using pass_mean R P μ s j

def survivalAfter (s : Fin m) := survive (row (through R P μ s))

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem through_nonneg (s : Fin m) (i : Fin n) (j : Fin m) : 0 ≤ through R P μ s i j := by
  unfold through p
  split
  · exact mul_nonneg (w_nonneg μ i j) measureReal_nonneg
  exact le_rfl

theorem through_row (s : Fin m) (i : Fin n) :
    row (through R P μ s) i ≤ (P.law i).real (Ioi 0) := by
  have he : (P.law i).real (Ioi 0) = ∑ t, w μ i t * (P.law i).real (Ioi 0) := by
    rw [← Finset.sum_mul,w_sum,one_mul]
  rw [he,row]
  apply Finset.sum_le_sum
  intro j _
  unfold through p
  split
  · exact mul_le_mul_of_nonneg_left (measureReal_mono (R.positive _)) (w_nonneg _ _ _)
  exact mul_nonneg (w_nonneg _ _ _) measureReal_nonneg

theorem omit_self (s : Fin m) (i : Fin n) :
    survivalAfter R P μ s ≤ ∏ j ∈ Finset.univ.erase i, (1-row (through R P μ s) j) := by
  have hn (j : Fin n) : 0 ≤ row (through R P μ s) j :=
    Finset.sum_nonneg fun _ _ => through_nonneg _ _ _ _ _ _
  unfold survivalAfter survive
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_right
    (Finset.prod_nonneg fun j _ => sub_nonneg.mpr
      ((through_row R P μ s j).trans measureReal_le_one)) (sub_le_self _ (hn i))

def others (s : Fin m) (i : Fin n) :=
   ∏ j ∈ Finset.univ.erase i, (1-row (through R P μ s) j)

theorem conditional_lower (i : Fin n) (f : Fin m → ℝ) (hf : ∀ s, 0 ≤ f s) :
    (∑ s, w μ i s * others R P μ s i * f s) ≤
      ∫ a : Assignment n m, (∏ j ∈ Finset.univ.erase i, (P.law j).real
        ((schedule R).rejectBefore a i j)) * f (a i) ∂Measure.pi μ := by
  let F := fun s (a : Assignment n m) => ((if a i=s then (1:ℝ) else 0) *
    (∏ j ∈ Finset.univ.erase i, pass R P s j (a j))) * f s
  have hh (s : Fin m) : w μ i s * others R P μ s i * f s ≤
      ∫ a, F s a ∂Measure.pi μ := by
    unfold F
    rw [integral_mul_const,event_integral]
    exact le_rfl
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun s _ => hh s
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at hs
  refine hs.trans (integral_mono Integrable.of_finite Integrable.of_finite ?_)
  intro a
  dsimp only
  rw [Finset.sum_eq_single (a i)]
  · simp only [F,if_true,one_mul]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod
      (fun _ _ => (pass_unit _ _ _ _ _).1) (fun j _ => reject_bound R P a i j)) (hf _)
  · intro s _ he
    simp only [F,if_neg (Ne.symm he),zero_mul]
  · simp

theorem reach_after (i : Fin n) :
    (∑ s, w μ i s * others R P μ s i) ≤
      (schedule R).plan.reachProbability P (Measure.pi μ) i := by
  have h := conditional_lower R P μ i (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one] at h
  rw [Schedule.reachProbability_eq]
  refine h.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun a => ?_))
  exact ((schedule R).reaches_product_erase P a i).symm.trans ((schedule R).reaches_product P a i)

theorem income_nonneg (i : Fin n) (s : Fin m) : 0 ≤ income R P i s := by
  apply integral_nonneg
  intro x
  by_cases hx : x ∈ R.take s
  · rw [indicator_of_mem hx]
    exact le_of_lt (R.positive s hx)
  rw [indicator_of_notMem hx]
  exact le_rfl

def slotIncome (s : Fin m) := ∑ i, w μ i s * income R P i s

theorem payoff_after (hP : Integrable Instance.maximum P.valuesLaw) :
    (∑ i, ∑ s, w μ i s * others R P μ s i * income R P i s) ≤
      (schedule R).plan.payoff P (Measure.pi μ) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    conditional_lower R P μ i (income R P i) (income_nonneg R P i))
  rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at h
  rw [Schedule.payoff_eq _ _ hP]
  exact h

end FreeOrder.Upper.Slots
end
