import FreeOrder.Statistics.Horizon
import FreeOrder.Statistics.TrainingCoordinates

open MeasureTheory ProbabilityTheory
open scoped Classical
namespace FreeOrder.Probability

lemma productCoordinateProjection_measurePreserving {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (e : κ ↪ ι) :
    MeasurePreserving (fun x : ι → ℝ => x ∘ e) (Measure.pi μ) (Measure.pi (fun q => μ (e q))) := by
  have hi := iIndepFun.precomp e.injective
    (iIndepFun_pi (μ:=μ) (X:=fun _ => id) (fun _ => aemeasurable_id))
  have hm := iIndepFun.map_fun_eq_pi_map (fun q => (measurable_pi_apply (e q)).aemeasurable) hi
  have he : (fun q => (Measure.pi μ).map (fun x : ι → ℝ => x (e q)))=fun q => μ (e q) := by
    funext q
    exact (measurePreserving_eval μ (e q)).map_eq
  change (Measure.pi μ).map (fun x => x ∘ e)=Measure.pi (fun q => (Measure.pi μ).map (fun x : ι → ℝ => x (e q))) at hm
  rw [he] at hm
  exact ⟨measurable_pi_lambda _ (fun q => measurable_pi_apply (e q)),hm⟩

end FreeOrder.Probability

open MeasureTheory
namespace FreeOrder.Model
variable {n k l : ℕ}

def reservoirPrefix (h : k≤l) (y : Reservoir n l) : Reservoir n k := fun i r => y i (Fin.castLE h r)

lemma measurable_reservoirPrefix (h : k≤l) : Measurable (reservoirPrefix (n:=n) h) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun r =>
    (measurable_pi_apply (Fin.castLE h r)).comp (measurable_pi_apply i)

lemma Instance.reservoirPrefix_measurePreserving (P : Instance n) (h : k≤l) :
    MeasurePreserving (reservoirPrefix (n:=n) h) (P.reservoirLaw l) (P.reservoirLaw k) := by
  let e : (Fin n × Fin k) ↪ (Fin n × Fin l) :=
    ⟨fun q => (q.1,Fin.castLE h q.2),by
      intro a b hab
      refine Prod.ext ?_ ?_
      · exact congrArg (fun q : Fin n × Fin l => q.1) hab
      apply Fin.ext
      exact congrArg (fun q : Fin n × Fin l => q.2.val) hab⟩
  have hFlat := FreeOrder.Probability.productCoordinateProjection_measurePreserving
    (fun q : Fin n × Fin l => P.law q.1) e
  exact (P.reservoirCoordinates_symm_measurePreserving k).comp
    (hFlat.comp (P.reservoirCoordinates_measurePreserving l))


noncomputable def Plan.changeSeed {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (π : Plan n A) (g : B → A) (hg : Measurable g) : Plan n B where
  rank s := π.rank (g s)
  earlier i j := (π.earlier i j).preimage hg
  accept s := π.accept (g s)
  observable s := π.observable (g s)
  measurable i := (π.measurable i).preimage (measurable_fst.prodMk (hg.comp measurable_snd))

theorem Plan.changeSeed_reward {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (π : Plan n A) (g : B → A) (hg : Measurable g) (z : Values n × B) :
    (π.changeSeed g hg).reward z = π.reward (z.1,g z.2) := by
  unfold Plan.reward
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : π.wins (g z.2) z.1 i
  · rw [Set.indicator_of_mem (show z ∈ (π.changeSeed g hg).selected i from h),
      Set.indicator_of_mem (show (z.1,g z.2) ∈ π.selected i from h)]
  · rw [Set.indicator_of_notMem (show z ∉ (π.changeSeed g hg).selected i from h),
      Set.indicator_of_notMem (show (z.1,g z.2) ∉ π.selected i from h)]

noncomputable def Learner.pad (L : Learner n k) (h : k ≤ l) : Learner n l where
  Seed := L.Seed
  seedLaw := L.seedLaw
  policy := L.policy.changeSeed (fun p : Reservoir n l × L.Seed => (reservoirPrefix h p.1,p.2))
    (((measurable_reservoirPrefix h).comp measurable_fst).prodMk measurable_snd)

theorem Learner.pad_payoff (L : Learner n k) (h : k ≤ l) (P : Instance n) :
    (L.pad h).expectedReward P = L.expectedReward P := by
  let f := fun p : Reservoir n l × L.Seed => (reservoirPrefix h p.1,p.2)
  have hf : Measurable f := ((measurable_reservoirPrefix h).comp measurable_fst).prodMk measurable_snd
  have mp : MeasurePreserving f ((P.reservoirLaw l).prod L.seedLaw)
      ((P.reservoirLaw k).prod L.seedLaw) :=
    (P.reservoirPrefix_measurePreserving h).prod (MeasurePreserving.id L.seedLaw)
  have hmp := (MeasurePreserving.id P.valuesLaw).prod mp
  have hh := integral_map (μ := P.valuesLaw.prod ((P.reservoirLaw l).prod L.seedLaw))
    hmp.measurable.aemeasurable L.policy.measurable_reward.aestronglyMeasurable
  rw [hmp.map_eq] at hh
  change (∫ z, (L.policy.changeSeed f hf).reward z
      ∂P.valuesLaw.prod ((P.reservoirLaw l).prod L.seedLaw)) = _
  simp_rw [Plan.changeSeed_reward]
  exact hh.symm

theorem feasible_mono {ε : ℝ} (h : k ≤ l) (hfeas : FeasibleAt ε n k) : FeasibleAt ε n l := by
  obtain ⟨L,hL⟩ := hfeas
  refine ⟨L.pad h,fun P hp => ?_⟩
  rw [Learner.pad_payoff]
  exact hL P hp

theorem uniform_budget_eq_supremum (ε : ℝ) :
    sampleComplexity ε = ⨆ n, sampleComplexityAt ε n :=
  Statistics.uniform_eq_sup ε (fun _ _ _ h hf => feasible_mono h hf)

end FreeOrder.Model
