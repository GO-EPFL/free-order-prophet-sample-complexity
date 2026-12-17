import FreeOrder.Upper.BottomFiniteMix

/-! Measurable choice among countably many plans. A single random
assignment and an independent categorical draw suffice for each
realization of the empirical optimization problem. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Grouping FreeOrder.Upper.Bottom
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots

variable {n m : ℕ} {D S I : Type} [MeasurableSpace D] [MeasurableSpace S] [Countable I]

lemma measurable_chosen (g : D → I) (hg : ∀ i, MeasurableSet {d | g d = i})
    (A : I → Set D) (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet {d | d ∈ A (g d)} := by
  have he : {d | d ∈ A (g d)} = ⋃ i, {d | g d = i} ∩ A i := by ext; simp
  rw [he]
  exact MeasurableSet.iUnion fun i => (hg i).inter (hA i)

def dispatch (g : D → I) (hg : ∀ i, MeasurableSet {d | g d = i})
    (π : I → Plan n S) : Plan n (D × S) where
  rank z := (π (g z.1)).rank z.2
  accept z := (π (g z.1)).accept z.2
  observable z := (π (g z.1)).observable z.2
  earlier i j := measurable_chosen (fun z : D × S => g z.1) (fun t => (hg t).preimage measurable_fst)
    (fun t => {z | (π t).rank z.2 i < (π t).rank z.2 j})
    (fun t => ((π t).earlier i j).preimage measurable_snd)
  measurable i := measurable_chosen (fun z : Values n × (D × S) => g z.2.1)
    (fun t => (hg t).preimage (measurable_fst.comp measurable_snd))
    (fun t => {z | (π t).accept z.2.2 z.1 i})
    (fun t => ((π t).measurable i).preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

def defaultMix (m : ℕ) : Mix m :=
  let R := (cap_upper m).choose
  ⟨1,inferInstance,fun _ => ⟨R,(cap_upper m).choose_spec.1⟩,_,single_mem_stdSimplex ℝ 0⟩

def play (M : Mix m) : Plan n (ℝ × Assignment n m) :=
  dispatch (Ranks.categoricalUniformSample Finset.univ Finset.univ_nonempty M.prob)
    (fun i => (measurableSet_singleton i).preimage (Ranks.measurable_categoricalUniformSample _ _ _))
    (fun t => (schedule (M.rule t).val).plan)

lemma play_cap (M : Mix m) : (play (n:=n) M).TakesCap 1 :=
  fun _ _ _ hi => schedule_cap _ _ _ _ hi

lemma play_eq (M : Mix m) (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (μ : Measure (Assignment n m)) [IsProbabilityMeasure μ] (i : Option (Fin n)) :
    result (play M) P (Ranks.Sample.uniformClock.prod μ) i =
      ∑ t, M.prob t * result (schedule (M.rule t).val).plan P μ i := by
  rw [(result_freeze (play M) P hP Ranks.Sample.uniformClock μ i).2]
  exact Ranks.categorical_expectation M.prob M.law
    (fun t => result (schedule (M.rule t).val).plan P μ i)

def lottery (J : Finset (Fin n)) (N : ℕ) [NeZero N] :=
  place J (common J N) (privateIndex J N)

instance lottery_prob (J : Finset (Fin n)) (N : ℕ) [NeZero N] (i : Fin n) :
    IsProbabilityMeasure (lottery J N i) :=
  place_probability J _ _ (placement_exists J N).2.2 i

abbrev AllSeeds (n N : ℕ) :=
  ∀ J : Finset (Fin n), ℝ × Assignment n (J.card + N)

def seeds (n N : ℕ) [NeZero N] : Measure (AllSeeds n N) :=
  Measure.pi (fun J => Ranks.Sample.uniformClock.prod (Measure.pi (lottery J N)))

instance seeds_prob (n N : ℕ) [NeZero N] : IsProbabilityMeasure (seeds n N) := by
  unfold seeds
  infer_instance

def deploy (J : Finset (Fin n)) (N : ℕ) (M : Mix (J.card+N)) : Plan n (AllSeeds n N) :=
  (play M).changeSeed (fun s => s J) (measurable_pi_apply _)

lemma deploy_cap (J : Finset (Fin n)) (N : ℕ) (M : Mix (J.card+N)) :
    (deploy J N M).TakesCap 1 :=
  fun _ _ _ h => play_cap M _ _ _ h

lemma deploy_eq (J : Finset (Fin n)) (N : ℕ) [NeZero N] (M : Mix (J.card+N))
    (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw) (i : Option (Fin n)) :
    result (deploy J N M) P (seeds n N) i =
      ∑ t, M.prob t * result (schedule (M.rule t).val).plan P (Measure.pi (lottery J N)) i := by
  exact (result_changeSeed (play M) P _ (measurePreserving_eval
    (fun J => Ranks.Sample.uniformClock.prod (Measure.pi (lottery J N))) J) i).trans
      (play_eq M P hP _ i)

end FreeOrder.Upper.Slots
end
