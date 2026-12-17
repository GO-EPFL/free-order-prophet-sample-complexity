import FreeOrder.Upper.BottomSlotLaw

/-! Uniform transfer of reach and reward for a deterministic auxiliary
order. The only extra loss beyond the independent-cell comparison is
the chance of meeting another positive value in one's own slot. -/
open MeasureTheory ProbabilityTheory FreeOrder.Model FreeOrder.Upper.Clock Set
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots
variable {n m : ℕ} (R : Rule m) (P : Instance n) (μ : Fin n → Measure (Fin m))
    [∀ i, IsProbabilityMeasure (μ i)]

def slotMass (s : Fin m) := ∑ i, w μ i s * (P.law i).real (Ioi 0)

def collision (s : Fin m) (i : Fin n) :=
  ∑ j ∈ Finset.univ.erase i, w μ j s * (P.law j).real (Ioi 0)

def expectedReach (s : Fin m) := survive (col (beforeSlot R P μ s))

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma before_nonneg (s : Fin m) (i : Fin n) (t : Fin m) : 0 ≤ beforeSlot R P μ s i t := by
  unfold beforeSlot p
  split
  · exact mul_nonneg (w_nonneg _ _ _) measureReal_nonneg
  exact le_rfl

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma before_le (s : Fin m) (i : Fin n) (t : Fin m) :
    beforeSlot R P μ s i t ≤ w μ i t * (P.law i).real (Ioi 0) := by
  unfold beforeSlot p
  split
  · exact mul_le_mul_of_nonneg_left (measureReal_mono (R.positive _)) (w_nonneg _ _ _)
  exact mul_nonneg (w_nonneg _ _ _) measureReal_nonneg

lemma before_row (s : Fin m) (i : Fin n) :
    row (beforeSlot R P μ s) i ≤ (P.law i).real (Ioi 0) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => before_le R P μ s i t)
  rwa [← Finset.sum_mul,w_sum,one_mul] at h

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma exact_slot_step (s : Fin m) (i : Fin n) :
    row (through R P μ s) i = row (beforeSlot R P μ s) i + w μ i s*p R P i s := by
  have he (j : Fin m) : through R P μ s i j =
      beforeSlot R P μ s i j + if j = s then w μ i j*p R P i j else 0 := by
    unfold through beforeSlot
    by_cases hj : j = s
    · subst j; simp
    rw [if_neg hj,add_zero]
    have hne : R.time j ≠ R.time s := R.inj.ne hj
    simp only [le_iff_lt_or_eq,or_iff_left hne]
  unfold row
  simp_rw [he, Finset.sum_add_distrib]
  simp

lemma omit_bound (s : Fin m) (i : Fin n) :
    survive (row (beforeSlot R P μ s)) - others R P μ s i ≤ collision P μ s i := by
  have h₁ (j : Fin n) : 0 ≤ row (beforeSlot R P μ s) j :=
    Finset.sum_nonneg fun _ _ => before_nonneg _ _ _ _ _ _
  have h₂ (j : Fin n) : 0 ≤ row (through R P μ s) j :=
    Finset.sum_nonneg fun _ _ => through_nonneg _ _ _ _ _ _
  have h₃ (j : Fin n) : 0 ≤ 1-row (beforeSlot R P μ s) j :=
    sub_nonneg.mpr ((before_row _ _ _ _ _).trans measureReal_le_one)
  have h₄ (j : Fin n) : 0 ≤ 1-row (through R P μ s) j :=
    sub_nonneg.mpr ((through_row _ _ _ _ _).trans measureReal_le_one)
  have hprod : survive (row (beforeSlot R P μ s)) ≤
      ∏ j ∈ Finset.univ.erase i, (1-row (beforeSlot R P μ s) j) := by
    unfold survive
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ => h₃ j) (sub_le_self _ (h₁ _))
  refine (sub_le_sub hprod le_rfl).trans (product_error _ _ _ _
    (fun j _ => h₃ j) (fun j _ => sub_le_self _ (h₁ j))
    (fun j _ => h₄ j) (fun j _ => sub_le_self _ (h₂ j))
    (fun j _ => mul_nonneg (w_nonneg _ _ _) measureReal_nonneg) ?_)
  intro j _
  rw [exact_slot_step]
  have hh : p R P j s ≤ (P.law j).real (Ioi 0) := measureReal_mono (R.positive s)
  linarith only [mul_le_mul_of_nonneg_left hh (w_nonneg μ j s)]

variable {D E : ℝ}

theorem reach_cell (hM : ∀ s, slotMass P μ s ≤ 1)
    (hD : ∀ s, rowError (beforeSlot R P μ s) ≤ D)
    (hE : ∀ i s, 0 < w μ i s → collision P μ s i ≤ E)
    (i : Fin n) (s : Fin m) :
    w μ i s * (expectedReach R P μ s - (D+E)) ≤ w μ i s * others R P μ s i := by
  rcases (w_nonneg μ i s).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  have hc (t : Fin m) : col (beforeSlot R P μ s) t ≤ 1 :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => before_le R P μ s j t)).trans (hM t)
  have hs := (survival_transfer (beforeSlot R P μ s) (before_nonneg R P μ s)
    (fun j => (before_row R P μ s j).trans measureReal_le_one) hc).1
  unfold expectedReach
  exact mul_le_mul_of_nonneg_left (by
    linarith only [hs,hD s,hE i s h,omit_bound R P μ s i]) h.le

theorem reach_transfer (hM : ∀ s, slotMass P μ s ≤ 1)
    (hD : ∀ s, rowError (beforeSlot R P μ s) ≤ D)
    (hE : ∀ i s, 0 < w μ i s → collision P μ s i ≤ E) (i : Fin n) :
    (∑ s, w μ i s * expectedReach R P μ s) - (D+E) ≤
      (schedule R).plan.reachProbability P (Measure.pi μ) i := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => reach_cell R P μ hM hD hE i s)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,w_sum,one_mul] at h
  exact h.trans (reach_after R P μ i)

theorem payoff_transfer (hP : Integrable Instance.maximum P.valuesLaw)
    (hM : ∀ s, slotMass P μ s ≤ 1) (hD : ∀ s, rowError (beforeSlot R P μ s) ≤ D)
    (hE : ∀ i s, 0 < w μ i s → collision P μ s i ≤ E) :
    (∑ s, expectedReach R P μ s * slotIncome R P μ s) -
      (D+E)*(∑ s, slotIncome R P μ s) ≤ (schedule R).plan.payoff P (Measure.pi μ) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun s _ => mul_le_mul_of_nonneg_right
      (reach_cell R P μ hM hD hE i s) (income_nonneg R P i s)
  refine le_trans (le_of_eq ?_) (h.trans (payoff_after R P μ hP))
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_comm (f:=fun i s =>
    w μ i s * (expectedReach R P μ s-(D+E)) * income R P i s)]
  apply Finset.sum_congr rfl
  intro s _
  rw [← sub_mul,slotIncome,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end FreeOrder.Upper.Slots
end
