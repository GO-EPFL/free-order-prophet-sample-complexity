import FreeOrder.Statistics.Padding
import Mathlib.Data.Fin.Tuple.Basic

/-! Delete a dummy zero offer from an arbitrary learned order.  The learner
still simulates its original decision at the dummy, even if accepting that
offer would have ended the search. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Model

variable {n k : ℕ} {S : Type} [MeasurableSpace S]

def prepend {A : Type} (x : A) (f : Fin n → A) : Fin (n+1) → A :=
  Fin.cons (α := fun _ => A) x f

@[simp] lemma prepend_zero {A : Type} (x : A) (f : Fin n → A) : prepend x f 0 = x := by
  simp [prepend]

@[simp] lemma prepend_succ {A : Type} (x : A) (f : Fin n → A) (i : Fin n) :
    prepend x f i.succ = f i := by simp [prepend]

theorem measurable_prepend {A : Type} [MeasurableSpace A] (x : A) :
    Measurable (prepend (n := n) x) := by
  apply measurable_pi_lambda
  intro i
  cases i using Fin.cases with
  | zero => simp only [prepend_zero]; exact measurable_const
  | succ j => simp only [prepend_succ]; exact measurable_pi_apply j

theorem prepend_preserves {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
    (x : A) (μ : Fin n → Measure A) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (prepend x) (Measure.pi μ)
      (Measure.pi (prepend (Measure.dirac x) μ)) := by
  haveI : ∀ i, IsProbabilityMeasure (prepend (Measure.dirac x) μ i) := by
    intro i
    cases i using Fin.cases with
    | zero => rw [prepend_zero]; infer_instance
    | succ j => rw [prepend_succ]; infer_instance
  refine ⟨measurable_prepend x, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_prepend x) (MeasurableSet.univ_pi hs), Fin.prod_univ_succ]
  simp only [prepend_zero,prepend_succ,Measure.dirac_apply]
  by_cases hx : x ∈ s 0
  · have he : (prepend x) ⁻¹' (univ.pi s) = univ.pi (fun i : Fin n => s i.succ) := by
      ext y
      simp only [mem_preimage, mem_pi, mem_univ, forall_true_left, Fin.forall_fin_succ,
        prepend_zero,prepend_succ,hx,true_and]
    rw [he, Measure.pi_pi, indicator_of_mem hx, Pi.one_apply, one_mul]
  · have he : (prepend x) ⁻¹' (univ.pi s) = ∅ := by
      ext y
      simp only [mem_preimage, mem_pi, mem_univ, forall_true_left, Fin.forall_fin_succ,
        prepend_zero,prepend_succ,hx,false_and,notMem_empty]
    rw [he,measure_empty,indicator_of_notMem hx,zero_mul]

def Instance.prependZero (P : Instance n) : Instance (n+1) where
  law := prepend (Measure.dirac 0) P.law
  probability := by
    intro i
    cases i using Fin.cases with
    | zero => rw [prepend_zero]; infer_instance
    | succ j => rw [prepend_succ]; infer_instance
  nonnegative := by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ j => rw [prepend_succ]; exact P.nonnegative _

lemma Instance.zero_values (P : Instance n) :
    MeasurePreserving (prepend (0:ℝ)) P.valuesLaw P.prependZero.valuesLaw :=
  prepend_preserves 0 P.law

lemma Instance.zero_training (P : Instance n) (k : ℕ) :
    MeasurePreserving (prepend (0:Fin k → ℝ)) (P.reservoirLaw k)
      (P.prependZero.reservoirLaw k) := by
  have he : Measure.pi (fun _ : Fin k => Measure.dirac (0:ℝ)) = Measure.dirac (0:Fin k → ℝ) := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.dirac_apply]
    by_cases h : (0:Fin k → ℝ) ∈ univ.pi s
    · rw [indicator_of_mem h, Pi.one_apply]
      exact (Finset.prod_eq_one fun j _ => by
        rw [Measure.dirac_apply,indicator_of_mem (show (0:ℝ) ∈ s j from h j (mem_univ _))]
        rfl).symm
    · rw [indicator_of_notMem h]
      simp only [mem_pi,mem_univ,forall_true_left,Pi.zero_apply,not_forall] at h
      obtain ⟨j,hj⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by
        rw [Measure.dirac_apply,indicator_of_notMem hj])).symm
  have hμ : (fun i => Measure.pi (fun _ : Fin k => P.prependZero.law i)) =
      prepend (Measure.dirac (0:Fin k → ℝ)) (fun i => Measure.pi (fun _ : Fin k => P.law i)) := by
    funext i
    cases i using Fin.cases with
    | zero => simpa only [prependZero,prepend_zero] using he
    | succ j => simp only [prependZero,prepend_succ]
  unfold reservoirLaw
  rw [hμ]
  exact prepend_preserves _ _

lemma Instance.zero_max (x : Values n) : maximum (prepend 0 x) = maximum x := by
  apply le_antisymm
  · apply maximum_le _ (maximum_nonnegative _)
    intro i
    cases i using Fin.cases with
    | zero => rw [prepend_zero]; exact maximum_nonnegative _
    | succ j => rw [prepend_succ]; exact le_maximum _ _
  · apply maximum_le _ (maximum_nonnegative _)
    intro i
    simpa using le_maximum (prepend 0 x) i.succ

lemma Instance.zero_benchmark (P : Instance n) :
    P.prependZero.expectedMaximum = P.expectedMaximum := by
  have hm := integral_map (μ := P.valuesLaw) P.zero_values.measurable.aemeasurable
    (measurable_maximum (n := n+1)).aestronglyMeasurable
  rw [P.zero_values.map_eq] at hm
  simpa only [zero_max,expectedMaximum] using hm

lemma Instance.zero_positive (P : Instance n) (hp : P.HasPositiveFiniteMaximum) :
    P.prependZero.HasPositiveFiniteMaximum := by
  refine ⟨(P.zero_values.integrable_comp measurable_maximum.aestronglyMeasurable).mp ?_,
    by rw [zero_benchmark]; exact hp.2⟩
  simpa only [Function.comp_def,zero_max] using hp.1

namespace Plan

def before (π : Plan (n+1) S) (s : S) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => π.rank s j.succ < π.rank s i.succ)

lemma before_lt (π : Plan (n+1) S) (s : S) (i : Fin n) :
    (π.before s i).card < n := by
  refine lt_of_lt_of_eq ?_ (show (Finset.univ : Finset (Fin n)).card = n by simp)
  apply Finset.card_lt_card
  refine ⟨Finset.subset_univ _, fun h => ?_⟩
  exact (lt_irrefl _) (Finset.mem_filter.mp (h (Finset.mem_univ i))).2

lemma before_strict (π : Plan (n+1) S) (s : S) (i j : Fin n)
    (h : π.rank s i.succ < π.rank s j.succ) :
    (π.before s i).card < (π.before s j).card := by
  apply Finset.card_lt_card
  refine ⟨fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans
    (Finset.mem_filter.mp ht).2 h⟩, fun he => ?_⟩
  have hm : i ∈ π.before s j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  exact (lt_irrefl _) (Finset.mem_filter.mp (he hm)).2

def shortRank (π : Plan (n+1) S) (s : S) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i => ⟨_,π.before_lt s i⟩
  have hi : Function.Injective f := by
    intro i j hij
    have e : (π.before s i).card = (π.before s j).card := congrArg Fin.val hij
    rcases lt_trichotomy (π.rank s i.succ) (π.rank s j.succ) with he|he|he
    · exact ((ne_of_lt (π.before_strict s i j he)) e).elim
    · exact Fin.succ_injective _ ((π.rank s).injective he)
    · exact ((ne_of_lt (π.before_strict s j i he)) e.symm).elim
  Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩

lemma shortRank_lt (π : Plan (n+1) S) (s : S) (i j : Fin n) :
    π.shortRank s i < π.shortRank s j ↔ π.rank s i.succ < π.rank s j.succ := by
  refine ⟨fun h => ?_,fun h => π.before_strict s i j h⟩
  rcases lt_trichotomy (π.rank s i.succ) (π.rank s j.succ) with he|he|he
  · exact he
  · have eq := Fin.succ_injective _ ((π.rank s).injective he)
    exact ((ne_of_lt h) (congrArg _ eq)).elim
  · exact (not_lt_of_gt h (show π.shortRank s j < π.shortRank s i from
      π.before_strict s j i he)).elim

lemma wins_observable (π : Plan n S) (s : S) (i : Fin n) (x y : Values n)
    (h : ∀ j, π.rank s j ≤ π.rank s i → x j = y j) :
    π.wins s x i ↔ π.wins s y i := by
  have he (j : Fin n) (hj : π.rank s j < π.rank s i) :
      π.accept s x j ↔ π.accept s y j :=
    π.observable s j x y (fun t ht => h t (ht.trans hj.le))
  exact and_congr ⟨fun hx j hj hy => hx j hj ((he j hj).mpr hy),
    fun hy j hj hx => hy j hj ((he j hj).mp hx)⟩ (π.observable s i x y h)

/-- On each real offer, simulate all the earlier decisions of the original
plan, including a possible decision to spend the stop on the dummy. -/
def short (π : Plan (n+1) S) : Plan n S where
  rank := π.shortRank
  earlier i j := by
    simp only [shortRank_lt]
    exact π.earlier _ _
  accept s x i := π.wins s (prepend 0 x) i.succ
  observable s i x y h := by
    apply π.wins_observable
    intro t ht
    cases t using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [prepend_succ]
      exact h j (le_of_not_gt fun hj => (not_lt_of_ge ht) ((π.shortRank_lt s i j).mp hj))
  measurable i := (π.selected_measurable i.succ).preimage
    (((measurable_prepend 0).comp measurable_fst).prodMk measurable_snd)

lemma short_wins (π : Plan (n+1) S) (s : S) (x : Values n) (i : Fin n) :
    π.short.wins s x i ↔ π.wins s (prepend 0 x) i.succ := by
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  intro j hj ha
  have he : i = j := Fin.succ_injective _ (π.wins_unique h ha)
  exact (ne_of_lt hj) (congrArg _ he.symm)

lemma short_reward (π : Plan (n+1) S) (s : S) (x : Values n) :
    π.short.reward (x,s) = π.reward (prepend 0 x,s) := by
  unfold reward
  rw [Fin.sum_univ_succ]
  have he : (π.selected 0).indicator (fun a => a.1 0) (prepend 0 x,s) = 0 := by
    simp [Set.indicator]
  rw [he,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : π.short.wins s x i
  · rw [indicator_of_mem (show (x,s) ∈ π.short.selected i from h),
      indicator_of_mem (show (prepend 0 x,s) ∈ π.selected i.succ from (π.short_wins s x i).mp h)]
    exact (prepend_succ 0 x i).symm
  · rw [indicator_of_notMem (show (x,s) ∉ π.short.selected i from h),
      indicator_of_notMem (show (prepend 0 x,s) ∉ π.selected i.succ from
        mt (π.short_wins s x i).mpr h)]

end Plan

def Learner.short (L : Learner (n+1) k) : Learner n k where
  Seed := L.Seed
  seedLaw := L.seedLaw
  policy := L.policy.short.changeSeed
    (fun z => (prepend (0:Fin k → ℝ) z.1, z.2))
    (((measurable_prepend _).comp measurable_fst).prodMk measurable_snd)

theorem Learner.short_payoff (L : Learner (n+1) k) (P : Instance n) :
    L.short.expectedReward P = L.expectedReward P.prependZero := by
  let g := fun z : Reservoir n k × L.Seed => (prepend (0:Fin k → ℝ) z.1, z.2)
  have hg : Measurable g := ((measurable_prepend _).comp measurable_fst).prodMk measurable_snd
  have hmp := P.zero_values.prod ((P.zero_training k).prod (MeasurePreserving.id L.seedLaw))
  have he := integral_map (μ := P.valuesLaw.prod ((P.reservoirLaw k).prod L.seedLaw)) hmp.measurable.aemeasurable L.policy.measurable_reward.aestronglyMeasurable
  rw [hmp.map_eq] at he
  change (∫ z, (L.policy.short.changeSeed g hg).reward z
    ∂P.valuesLaw.prod ((P.reservoirLaw k).prod L.seedLaw)) = _
  simp_rw [Plan.changeSeed_reward,Plan.short_reward]
  exact he.symm

theorem feasible_short {ε : ℝ} (h : FeasibleAt ε (n+1) k) : FeasibleAt ε n k := by
  obtain ⟨L,hL⟩ := h
  refine ⟨L.short, fun P hp => ?_⟩
  rw [Learner.short_payoff, ← P.zero_benchmark]
  exact hL P.prependZero (P.zero_positive hp)

theorem feasible_shorter {ε : ℝ} {m : ℕ} (hn : n ≤ m) (h : FeasibleAt ε m k) :
    FeasibleAt ε n k := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih (feasible_short h)

theorem budget_monotone_in_horizon (ε : ℝ) : Monotone (sampleComplexityAt ε) := by
  intro n m hn
  apply le_sInf
  rintro b ⟨k,hk,rfl⟩
  exact sInf_le ⟨k,feasible_shorter hn hk,rfl⟩

end FreeOrder.Model
end
