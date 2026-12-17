import FreeOrder.Model.Instance
import FreeOrder.Model.Training
import Mathlib.Data.ENat.Lattice

/-!
The free order is a function of the training array and the seed alone.
A decision is indexed by the label, and may use every observation up to
that label. Decisions on histories after stopping are immaterial.
-/

open MeasureTheory Set
open scoped Classical ENNReal

namespace FreeOrder.Model
noncomputable section

abbrev Values (n : ℕ) := Fin n → ℝ

structure Plan (n : ℕ) (S : Type) [MeasurableSpace S] where
  /-- The position of each label. The input contains no live reward. -/
  rank : S → Equiv.Perm (Fin n)
  earlier : ∀ i j, MeasurableSet {s | rank s i < rank s j}
  accept : S → Values n → Fin n → Prop
  observable : ∀ s i x y, (∀ j, rank s j ≤ rank s i → x j = y j) →
    (accept s x i ↔ accept s y i)
  measurable : ∀ i, MeasurableSet {z : Values n × S | accept z.2 z.1 i}

namespace Plan
variable {n : ℕ} {S : Type} [MeasurableSpace S] (π : Plan n S)

def reaches (s : S) (x : Values n) (i : Fin n) : Prop :=
  ∀ j, π.rank s j < π.rank s i → ¬ π.accept s x j

def wins (s : S) (x : Values n) (i : Fin n) : Prop :=
  π.reaches s x i ∧ π.accept s x i

def reached (i : Fin n) : Set (Values n × S) := {z | π.reaches z.2 z.1 i}
def selected (i : Fin n) : Set (Values n × S) := {z | π.wins z.2 z.1 i}

lemma reached_measurable (i : Fin n) : MeasurableSet (π.reached i) := by
  have he : π.reached i =
      ⋂ j, ((Prod.snd ⁻¹' {s | π.rank s j < π.rank s i}) ∩
        {z : Values n × S | π.accept z.2 z.1 j})ᶜ := by
    ext z
    simp [reached, reaches, not_and]
  rw [he]
  exact MeasurableSet.iInter fun j =>
    (((π.earlier j i).preimage measurable_snd).inter (π.measurable j)).compl

lemma selected_measurable (i : Fin n) : MeasurableSet (π.selected i) :=
  (π.reached_measurable i).inter (π.measurable i)

theorem wins_unique {s : S} {x : Values n} {i j : Fin n}
    (hi : π.wins s x i) (hj : π.wins s x j) : i = j := by
  apply (π.rank s).injective
  exact le_antisymm (le_of_not_gt fun h => hi.1 j h hj.2)
    (le_of_not_gt fun h => hj.1 i h hi.2)

/-- Reaching a variable cannot depend on its value, even for a history-dependent rule. -/
theorem reaches_update (s : S) (x : Values n) (i : Fin n) (y : ℝ) :
    π.reaches s (Function.update x i y) i ↔ π.reaches s x i := by
  have H (j : Fin n) (hj : π.rank s j < π.rank s i) :
      π.accept s (Function.update x i y) j ↔ π.accept s x j := by
    apply π.observable
    intro t ht
    exact Function.update_of_ne (show t ≠ i from fun he => by
      subst t
      exact (not_le_of_gt hj) ht) _ _
  exact ⟨fun h j hj a => h j hj ((H j hj).mpr a),
         fun h j hj a => h j hj ((H j hj).mp a)⟩

def reward (z : Values n × S) : ℝ :=
  ∑ i, (π.selected i).indicator (fun a => a.1 i) z

lemma measurable_reward : Measurable π.reward := by
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_pi_apply i).comp measurable_fst).indicator (π.selected_measurable i)

lemma reward_of_wins (z : Values n × S) (i : Fin n) (h : π.wins z.2 z.1 i) :
    π.reward z = z.1 i := by
  unfold reward
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem (show z ∈ π.selected i from h) _
  · intro j _ hji
    exact Set.indicator_of_notMem (show z ∉ π.selected j from fun hj =>
      hji (π.wins_unique hj h)) _
  · simp

lemma reward_le_maximum (z : Values n × S) :
    π.reward z ≤ Instance.maximum z.1 := by
  by_cases hex : ∃ i, π.wins z.2 z.1 i
  · obtain ⟨i,hi⟩ := hex
    rw [π.reward_of_wins z i hi]
    exact Instance.le_maximum _ _
  · have he : π.reward z = 0 := Finset.sum_eq_zero fun i _ =>
      Set.indicator_of_notMem (show z ∉ π.selected i from fun h => hex ⟨i,h⟩) _
    rw [he]
    exact Instance.maximum_nonnegative _

def reachProbability (P : Instance n) (ν : Measure S) (i : Fin n) : ℝ :=
  (P.valuesLaw.prod ν).real (π.reached i)

def payoff (P : Instance n) (ν : Measure S) : ℝ :=
  ∫ z, π.reward z ∂(P.valuesLaw.prod ν)

lemma reward_integrable (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (hP : Integrable Instance.maximum P.valuesLaw) :
    Integrable π.reward (P.valuesLaw.prod ν) := by
  unfold reward
  apply integrable_finsetSum
  intro i _
  have h := (measurePreserving_fst (μ := P.valuesLaw) (ν := ν)).integrable_comp_of_integrable
    (P.integrable_coordinate_of_maximum hP i)
  exact h.indicator (π.selected_measurable i)

theorem payoff_le (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (hP : Integrable Instance.maximum P.valuesLaw) :
    π.payoff P ν ≤ P.expectedMaximum := by
  have h := (measurePreserving_fst (μ := P.valuesLaw) (ν := ν)).integrable_comp_of_integrable hP
  apply le_trans (integral_mono (π.reward_integrable P ν hP) h π.reward_le_maximum)
  apply le_of_eq
  simpa only [probReal_univ, one_smul, Function.comp_def, Instance.expectedMaximum] using
    integral_fun_fst (μ := P.valuesLaw) (ν := ν) Instance.maximum

end Plan

namespace Instance
variable {n : ℕ} (P : Instance n)

def reservoirLaw (k : ℕ) : Measure (Reservoir n k) :=
  Measure.pi fun i => Measure.pi fun _ : Fin k => P.law i

instance reservoirLaw_probability (k : ℕ) : IsProbabilityMeasure (P.reservoirLaw k) := by
  unfold reservoirLaw
  infer_instance

lemma reservoir_coordinate (k : ℕ) (i : Fin n) (j : Fin k) :
    MeasurePreserving (fun y : Reservoir n k => y i j) (P.reservoirLaw k) (P.law i) :=
  (measurePreserving_eval (fun _ : Fin k => P.law i) j).comp
    (measurePreserving_eval (fun i => Measure.pi fun _ : Fin k => P.law i) i)

end Instance

/-- All independent private randomness may be sampled before training. -/
structure Learner (n k : ℕ) where
  Seed : Type
  [space : MeasurableSpace Seed]
  seedLaw : Measure Seed
  [probability : IsProbabilityMeasure seedLaw]
  policy : Plan n (Reservoir n k × Seed)

attribute [instance] Learner.space Learner.probability

def Learner.expectedReward {n k : ℕ} (L : Learner n k) (P : Instance n) : ℝ :=
  L.policy.payoff P ((P.reservoirLaw k).prod L.seedLaw)

def Learner.Guarantees {n k : ℕ} (L : Learner n k) (r : ℝ) : Prop :=
  ∀ P : Instance n, P.HasPositiveFiniteMaximum →
    r * P.expectedMaximum ≤ L.expectedReward P

/-- The distribution is known before choosing the deterministic plan. -/
def KnownGuarantee (r : ℝ) : Prop :=
  ∀ n, ∀ P : Instance n, P.HasPositiveFiniteMaximum →
    ∃ π : Plan n Unit, r * P.expectedMaximum ≤ π.payoff P (Measure.dirac ())

def optimalCompetitiveRatio : ℝ := sSup {r | KnownGuarantee r}

def FeasibleAt (ε : ℝ) (n k : ℕ) : Prop :=
  ∃ L : Learner n k, L.Guarantees (optimalCompetitiveRatio - ε)

def FeasibleBudget (ε : ℝ) (k : ℕ) : Prop := ∀ n, FeasibleAt ε n k

def sampleComplexity (ε : ℝ) : ℕ∞ :=
  sInf {b : ℕ∞ | ∃ k : ℕ, FeasibleBudget ε k ∧ (k : ℕ∞) = b}

def sampleComplexityAt (ε : ℝ) (n : ℕ) : ℕ∞ :=
  sInf {b : ℕ∞ | ∃ k : ℕ, FeasibleAt ε n k ∧ (k : ℕ∞) = b}

end
end FreeOrder.Model
