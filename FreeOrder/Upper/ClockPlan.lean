import FreeOrder.Model.Reach
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex

/-!
# Turning a clock schedule into a free-order plan

All times and threshold levels may depend on training and a private seed.
Sorting by (time, label) makes the permutation total even for tied times.
The construction verifies the Plan observability and measurability fields,
and expresses its reach and payment using the actual online product law.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Clock
open FreeOrder.Model

variable {n : ℕ}

def before (u : Fin n → ℝ) (i j : Fin n) : Prop :=
  u i < u j ∨ u i = u j ∧ i < j

private structure Label (n : ℕ) where
  val : Fin n

private def unwrap : Label n ≃ Fin n :=
  ⟨Label.val,Label.mk,by intro x; cases x; rfl,by intro x; rfl⟩

private instance : Fintype (Label n) := Fintype.ofEquiv (Fin n) unwrap.symm

theorem exists_rank (u : Fin n → ℝ) :
    ∃ r : Equiv.Perm (Fin n), ∀ i j, r i < r j ↔ before u i j := by
  let key : Label n → ℝ ×ₗ Fin n := fun i ↦ toLex (u i.val,i.val)
  have hinj : Function.Injective key := by
    intro i j hij
    apply unwrap.injective
    exact congrArg (fun z : ℝ ×ₗ Fin n ↦ (ofLex z).2) hij
  letI : LinearOrder (Label n) := LinearOrder.lift' key hinj
  let e : Fin n ≃o Label n :=
    monoEquivOfFin (Label n) ((Fintype.card_congr unwrap).trans (Fintype.card_fin n))
  refine ⟨unwrap.symm.trans e.symm.toEquiv,?_⟩
  intro i j
  change e.symm (unwrap.symm i) < e.symm (unwrap.symm j) ↔ _
  rw [e.symm.lt_iff_lt]
  change toLex (u i,i) < toLex (u j,j) ↔ _
  exact Prod.Lex.toLex_lt_toLex

def rank (u : Fin n → ℝ) : Equiv.Perm (Fin n) := (exists_rank u).choose

@[simp] theorem rank_lt_iff (u : Fin n → ℝ) (i j : Fin n) :
    rank u i < rank u j ↔ before u i j :=
  (exists_rank u).choose_spec i j

variable {S : Type} [MeasurableSpace S]

theorem measurable_before (u : S → Fin n → ℝ) (hu : ∀ i, Measurable (fun s ↦ u s i))
    (i j : Fin n) : MeasurableSet {s | before (u s) i j} := by
  have hconst : MeasurableSet { _s : S | i < j } := by
    by_cases h : i < j <;> simp [h]
  exact (measurableSet_lt (hu i) (hu j)).union
    ((measurableSet_eq_fun (hu i) (hu j)).inter hconst)

/-- A measurable acceptance set of (seed, live value) pairs for each
label. It may have jumps, so it covers atoms and tag coins. -/
structure Schedule (n : ℕ) (S : Type) [MeasurableSpace S] where
  time : S → Fin n → ℝ
  measurable_time : ∀ i, Measurable (fun s ↦ time s i)
  take : Fin n → Set (S × ℝ)
  measurable_take : ∀ i, MeasurableSet (take i)

namespace Schedule
variable (D : Schedule n S)

def plan : Plan n S where
  rank s := rank (D.time s)
  earlier i j := by
    simp only [rank_lt_iff]
    exact measurable_before D.time D.measurable_time i j
  accept s x i := (s,x i) ∈ D.take i
  observable := by
    intro s i x y hxy
    rw [hxy i le_rfl]
  measurable i :=
    (D.measurable_take i).preimage (measurable_snd.prodMk
      ((measurable_pi_apply i).comp measurable_fst))

@[simp] theorem earlier_iff (s : S) (i j : Fin n) :
    D.plan.rank s i < D.plan.rank s j ↔ before (D.time s) i j :=
  rank_lt_iff _ _ _

@[simp] theorem reaches_iff (s : S) (x : Values n) (i : Fin n) :
    D.plan.reaches s x i ↔ ∀ j, before (D.time s) j i → (s,x j) ∉ D.take j := by
  unfold Plan.reaches
  simp only [earlier_iff]
  rfl

@[simp] theorem wins_iff (s : S) (x : Values n) (i : Fin n) :
    D.plan.wins s x i ↔ (∀ j, before (D.time s) j i → (s,x j) ∉ D.take j) ∧
      (s,x i) ∈ D.take i := by
  rw [Plan.wins,reaches_iff]
  rfl

theorem reward_eq_of_first (s : S) (x : Values n) (i : Fin n)
    (h : (s,x i) ∈ D.take i)
    (he : ∀ j, before (D.time s) j i → (s,x j) ∉ D.take j) :
    D.plan.reward (x,s) = x i :=
  D.plan.reward_of_wins (x,s) i ((D.wins_iff s x i).mpr ⟨he,h⟩)

def rejectBefore (s : S) (i j : Fin n) : Set ℝ :=
  {y | before (D.time s) j i → (s,y) ∉ D.take j}

theorem measurable_rejectBefore (s : S) (i j : Fin n) :
    MeasurableSet (D.rejectBefore s i j) := by
  by_cases h : before (D.time s) j i
  · have he : D.rejectBefore s i j = (Prod.mk s ⁻¹' D.take j)ᶜ := by
      ext y
      simp [rejectBefore,h]
    rw [he]
    exact ((D.measurable_take j).preimage measurable_prodMk_left).compl
  · simp [rejectBefore,h]

theorem reaches_product (P : Instance n) (s : S) (i : Fin n) :
    P.valuesLaw.real {x | D.plan.reaches s x i} =
      ∏ j, (P.law j).real (D.rejectBefore s i j) := by
  have he : {x | D.plan.reaches s x i} = Set.univ.pi (D.rejectBefore s i) := by
    ext x
    simp only [mem_setOf_eq,reaches_iff,Set.mem_univ_pi,rejectBefore]
  rw [he,Instance.valuesLaw,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

/-- Conditional on all time draws the factors come from the live laws.
Fubini then averages over all schedules, including data-dependent ones. -/
theorem reachProbability_eq (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (i : Fin n) :
    D.plan.reachProbability P ν i =
      ∫ s, ∏ j, (P.law j).real (D.rejectBefore s i j) ∂ν := by
  have hi : Integrable ((D.plan.reached i).indicator (1 : Values n × S → ℝ))
      (P.valuesLaw.prod ν) :=
    (integrable_const (1:ℝ)).indicator (D.plan.reached_measurable i)
  unfold Plan.reachProbability
  rw [← integral_indicator_one (D.plan.reached_measurable i),integral_prod_symm _ hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  have hs : MeasurableSet {x | D.plan.reaches s x i} :=
    (D.plan.reached_measurable i).preimage measurable_prodMk_right
  have hfun : (fun x ↦ (D.plan.reached i).indicator (1 : Values n × S → ℝ) (x,s)) =
      {x | D.plan.reaches s x i}.indicator 1 := by
    funext x
    simp only [Plan.reached,Set.indicator_apply,mem_setOf_eq,Pi.one_apply]
  change (∫ x, (D.plan.reached i).indicator 1 (x,s) ∂P.valuesLaw) = _
  rw [hfun,integral_indicator_one hs,D.reaches_product]

end Schedule

/-- The strict threshold rule below the cap, forced acceptance at or above
the cap, and rejection of zero even if the proposed threshold is negative. -/
def thresholdSchedule (u v : S → Fin n → ℝ) (cap : ℝ)
    (hu : ∀ i, Measurable (fun s ↦ u s i)) (hv : ∀ i, Measurable (fun s ↦ v s i)) :
    Schedule n S where
  time := u
  measurable_time := hu
  take i := {z | cap ≤ z.2 ∨ (0 < z.2 ∧ v z.1 i < z.2)}
  measurable_take i := (measurableSet_le measurable_const measurable_snd).union
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt ((hv i).comp measurable_fst) measurable_snd))

variable (u v : S → Fin n → ℝ) (cap : ℝ)
  (hu : ∀ i, Measurable (fun s ↦ u s i)) (hv : ∀ i, Measurable (fun s ↦ v s i))

theorem threshold_takes_cap : (thresholdSchedule u v cap hu hv).plan.TakesCap cap :=
  fun _ _ _ h ↦ Or.inl h

theorem threshold_rejects_zero (hcap : 0 < cap) (s : S) (x : Values n) (i : Fin n) (hx : x i = 0) :
    ¬ (thresholdSchedule u v cap hu hv).plan.accept s x i := by
  change ¬ (cap ≤ x i ∨ (0 < x i ∧ v s i < x i))
  simp [hx,not_le.mpr hcap]

theorem threshold_reach (s : S) (x : Values n) (i : Fin n) :
    (thresholdSchedule u v cap hu hv).plan.reaches s x i ↔
      ∀ j, before (u s) j i → x j < cap ∧ (0 < x j → x j ≤ v s j) := by
  rw [Schedule.reaches_iff]
  simp [thresholdSchedule,not_or,not_and]

theorem threshold_win (s : S) (x : Values n) (i : Fin n) :
    (thresholdSchedule u v cap hu hv).plan.wins s x i ↔
      (∀ j, before (u s) j i → x j < cap ∧ (0 < x j → x j ≤ v s j)) ∧
        (cap ≤ x i ∨ (0 < x i ∧ v s i < x i)) := by
  rw [Plan.wins,threshold_reach]
  rfl

variable {k : ℕ}

/-- All clock choices use only the training reservoir and private seed. -/
def trained (ν : Measure S) [IsProbabilityMeasure ν]
    (D : Schedule n (Reservoir n k × S)) : Learner n k where
  Seed := S
  seedLaw := ν
  policy := D.plan

theorem trained_reach (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (D : Schedule n (Reservoir n k × S)) (i : Fin n) :
    (trained ν D).policy.reachProbability P ((P.reservoirLaw k).prod ν) i =
      ∫ s, ∏ j, (P.law j).real (D.rejectBefore s i j) ∂((P.reservoirLaw k).prod ν) :=
  D.reachProbability_eq P ((P.reservoirLaw k).prod ν) i

end FreeOrder.Upper.Clock
