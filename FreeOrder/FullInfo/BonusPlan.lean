import FreeOrder.FullInfo.LargeSum
import FreeOrder.Model.Regret

/-! Realize an inspection-bonus Bellman recursion by an observable plan.
Ties are rejected, so a zero is always rejected. -/
noncomputable section
open Set MeasureTheory Cert.Order FreeOrder.Model
open scoped Classical
namespace FreeOrder.FullInfo
variable {n : ℕ}

def thresholdPlan (o : List (Fin n)) (ho : Full o) (v : ℕ → ℝ) : FreeOrder.Model.Plan n Unit where
  rank _ := listRank o ho
  earlier i j := by by_cases h : listRank o ho i < listRank o ho j <;> simp [h]
  accept _ x i := v (o.idxOf i+1) < x i
  observable _ i _ _ he := by rw [he i le_rfl]
  measurable i := measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)

def bonusPay (P : Instance n) (c : Fin n → ℝ) (π : FreeOrder.Model.Plan n Unit) :=
  π.payoff P (Measure.dirac ()) + ∑ i, π.reachProbability P (Measure.dirac ()) i * c i

def offerStep (P : Instance n) (c : Fin n → ℝ) :=
  bonusStep (option P.valuesLaw (fun i x => x i)) c

lemma step_eq (P : Instance n) (c : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    offerStep P c i t = (∫ y, max y t ∂P.law i) + c i := by
  have he := integral_map (μ := P.valuesLaw) (φ := fun x => x i)
    (measurable_pi_apply i).aemeasurable
    ((measurable_id.max (measurable_const (a:=t))).aestronglyMeasurable)
  rw [show P.valuesLaw.map (fun x => x i) = P.law i from
    (measurePreserving_eval P.law i).map_eq] at he
  unfold offerStep bonusStep option
  simp only [id_eq] at he
  rw [he]
  simp only [max_comm]

lemma drop_at_label (o : List (Fin n)) (i : Fin n) (hi : i ∈ o) :
    o.drop (o.idxOf i) = i :: o.drop (o.idxOf i+1) := by
  induction o with
  | nil => contradiction
  | cons j l ih =>
    by_cases h : j=i
    · subst j; simp
    rw [List.idxOf_cons_ne _ h]
    simpa only [List.drop_succ_cons] using ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h))

theorem realize_bonus (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (c : Fin n → ℝ) (o : List (Fin n)) (ho : Full o) :
    let T := offerStep P c
    let v := fun m => evaluate T (o.drop m)
    bonusPay P c (thresholdPlan o ho v) = evaluate T o := by
  intro T v
  let π := thresholdPlan o ho v
  let ν := Measure.dirac ()
  have hv (i : Fin n) : v (o.idxOf i) = (∫ y, max y (v (o.idxOf i+1)) ∂P.law i) + c i := by
    unfold v
    rw [drop_at_label o i (ho.2 i),evaluate]
    exact step_eq _ _ _ _
  have hz : v n = 0 := by
    unfold v
    rw [List.drop_eq_nil_of_le (Cert.Sharp.fullLength ho).le]
    rfl
  have hzero (z : Values n × Unit) (i : Fin n) : π.actionRegret v z i = 0 := by
    change (if π.reaches z.2 z.1 i then max (z.1 i) (v (o.idxOf i+1)) -
      (if v (o.idxOf i+1) < z.1 i then z.1 i else v (o.idxOf i+1)) else 0) = 0
    split_ifs with _ ht
    · rw [max_eq_left ht.le,sub_self]
    · rw [max_eq_right (not_lt.mp ht),sub_self]
    · rfl
  let F := fun i => fun x : ℝ => max x (v (o.idxOf i+1)) - v (o.idxOf i)
  have hF (i : Fin n) : Measurable (F i) :=
    (measurable_id.max measurable_const).sub measurable_const
  have hfun (i : Fin n) : (fun z => π.surprise v z i) =
      (π.reached i).indicator (fun a => F i (a.1 i)) := by
    funext z
    by_cases hr : π.reaches z.2 z.1 i
    · rw [indicator_of_mem (show z ∈ π.reached i from hr),FreeOrder.Model.Plan.surprise]
      simp only [hr,if_true]
      rfl
    rw [indicator_of_notMem (show z ∉ π.reached i from hr),FreeOrder.Model.Plan.surprise]
    simp only [hr,if_false]
  have hi (i : Fin n) : Integrable (fun z => π.surprise v z i) (P.valuesLaw.prod ν) := by
    rw [hfun]
    have hc := (measurePreserving_fst (μ:=P.valuesLaw) (ν:=ν)).integrable_comp_of_integrable
      (P.integrable_coordinate_of_maximum hP i)
    exact ((hc.sup (integrable_const _)).sub (integrable_const _)).indicator (π.reached_measurable i)
  have hmean (i : Fin n) : (∫ z, π.surprise v z i ∂P.valuesLaw.prod ν) =
      -(π.reachProbability P ν i * c i) := by
    rw [hfun,π.integral_reached P ν i _ (hF i)]
    have hmax : Integrable (fun y => max y (v (o.idxOf i+1))) (P.law i) :=
      (P.integrable_maximum_iff.mp hP i).sup (integrable_const _)
    unfold F
    rw [integral_sub hmax (integrable_const _),integral_const,probReal_univ,one_smul,hv]
    ring
  have hrew : π.reward = fun z => v 0 + ∑ i, π.surprise v z i := by
    funext z
    simpa only [hzero,Finset.sum_const_zero,add_zero] using π.telescoping v hz z
  change (∫ z, π.reward z ∂P.valuesLaw.prod ν) + (∑ i, π.reachProbability P ν i * c i) = _
  rw [hrew,integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hi i)]
  simp only [hmean,Finset.sum_neg_distrib,neg_add_cancel_right]
  simp [v]

theorem bonus_upper (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (o : List (Fin n)) (ho : Full o) :
    evaluate (offerStep P c) o ≤ P.expectedMaximum + ∑ i, c i := by
  let v := fun m => evaluate (offerStep P c) (o.drop m)
  let π := thresholdPlan o ho v
  have he : bonusPay P c π = evaluate (offerStep P c) o := realize_bonus P hP c o ho
  rw [← he]
  exact add_le_add (π.payoff_le P (Measure.dirac ()) hP)
    (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hc i) measureReal_le_one)

theorem bonus_cap_compatible (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (o : List (Fin n)) (ho : Full o)
    (hcap : P.expectedMaximum + ∑ i, c i < 1) :
    ∃ π : FreeOrder.Model.Plan n Unit, π.TakesCap 1 ∧
      (∀ s x i, x i = 0 → ¬π.accept s x i) ∧
      bonusPay P c π = evaluate (offerStep P c) o := by
  let T := offerStep P c
  let v := fun m => evaluate T (o.drop m)
  have hi := P.integrable_coordinate_of_maximum hP
  have hs (i : Fin n) (x : ℝ) : x ≤ T i x :=
    (priceOption hi i x).trans (le_add_of_nonneg_right (hc i))
  have hv (m : ℕ) : v m ≤ evaluate T o := by
    have h := extendOrder hs (o.take m) (o.drop m)
    rw [List.take_append_drop] at h
    exact h
  refine ⟨thresholdPlan o ho v,?_,?_,realize_bonus P hP c o ho⟩
  · intro s x i hx
    exact (hv (o.idxOf i+1)).trans_lt
      ((bonus_upper P hP hc o ho).trans_lt (hcap.trans_le hx))
  intro s x i hx
  change ¬ v (o.idxOf i+1) < x i
  rw [hx]
  exact not_lt_of_ge (Split.eval_nonneg hi hc _)

end FreeOrder.FullInfo
end
