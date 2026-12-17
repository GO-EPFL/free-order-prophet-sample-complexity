import FreeOrder.Upper.BottomPolicy
import FreeOrder.Statistics.Padding

/-! Combining a pilot and a fresh learner into one hard-budget learner.
The regrouping of four independent factors adapts the product shuffle
used in the Prophet Secretary formalization. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model
open scoped Classical
namespace FreeOrder.Upper.Bottom

lemma productPairShuffle_measurePreserving
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] [IsProbabilityMeasure μC] [IsProbabilityMeasure μD] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  have h0 := measurePreserving_prodAssoc μA μB (μC.prod μD)
  have h1 := (MeasurePreserving.id μA).prod
    ((measurePreserving_prodAssoc μB μC μD).symm (MeasurableEquiv.prodAssoc : ((B × C) × D) ≃ᵐ (B × (C × D))))
  have h2 := (MeasurePreserving.id μA).prod
    ((Measure.measurePreserving_swap (μ:=μB) (ν:=μC)).prod (MeasurePreserving.id μD))
  have h3 := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μC μB μD)
  have h4 := (measurePreserving_prodAssoc μA μC (μB.prod μD)).symm (MeasurableEquiv.prodAssoc : ((A × C) × (B × D)) ≃ᵐ (A × (C × (B × D))))
  exact h4.comp (h3.comp (h2.comp (h1.comp h0)))

variable {n m k : ℕ}

def splitRow (m k : ℕ) : (Fin (m+k) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin k → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+k) => ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => ℝ))

theorem splitRow_preserves (μ : Measure ℝ) [IsProbabilityMeasure μ] (m k : ℕ) :
    MeasurePreserving (splitRow m k) (Measure.pi fun _ => μ)
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
  have h := (measurePreserving_piCongrLeft (α:=fun _ : Fin (m+k) => ℝ)
    (fun _ => μ) finSumFinEquiv).symm (MeasurableEquiv.piCongrLeft _ _)
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => μ)).comp h

def splitArray (m k : ℕ) (y : Reservoir n (m+k)) : Reservoir n m × Reservoir n k :=
  (fun i => (splitRow m k (y i)).1,fun i => (splitRow m k (y i)).2)

theorem splitArray_preserves (P : Instance n) (m k : ℕ) :
    MeasurePreserving (splitArray m k) (P.reservoirLaw (m+k))
      ((P.reservoirLaw m).prod (P.reservoirLaw k)) := by
  have ht := measurePreserving_pi (fun i => Measure.pi fun _ : Fin (m+k) => P.law i)
    (fun i => (Measure.pi fun _ : Fin m => P.law i).prod
      (Measure.pi fun _ : Fin k => P.law i)) (f:=fun _ => splitRow m k)
    (fun i => splitRow_preserves (P.law i) m k)
  exact (measurePreserving_arrowProdEquivProdArrow (Fin m → ℝ) (Fin k → ℝ) (Fin n)
    (fun i => Measure.pi fun _ => P.law i) (fun i => Measure.pi fun _ => P.law i)).comp ht

variable {A S D : Type} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace D]

def splitData (m k : ℕ) (z : Reservoir n (m+k) × (A × S)) :
    (Reservoir n m × A) × (Reservoir n k × S) :=
  (((splitArray m k z.1).1,z.2.1),((splitArray m k z.1).2,z.2.2))

theorem splitData_measurable (m k : ℕ) :
    Measurable (splitData (n:=n) (A:=A) (S:=S) m k) := by
  have h (i : Fin n) : Measurable (fun z : Reservoir n (m+k) × (A × S) => splitRow m k (z.1 i)) :=
    (splitRow m k).measurable.comp ((measurable_pi_apply i).comp measurable_fst)
  exact ((measurable_pi_lambda _ fun i => (h i).fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_pi_lambda _ fun i => (h i).snd).prodMk (measurable_snd.comp measurable_snd))

theorem splitData_preserves (P : Instance n) (m k : ℕ) (μ : Measure A) (ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (splitData m k) ((P.reservoirLaw (m+k)).prod (μ.prod ν))
      (((P.reservoirLaw m).prod μ).prod ((P.reservoirLaw k).prod ν)) :=
  (productPairShuffle_measurePreserving (P.reservoirLaw m) (P.reservoirLaw k) μ ν).comp
    ((splitArray_preserves P m k).prod (MeasurePreserving.id (μ.prod ν)))

def pilotLearner (m k : ℕ) (μ : Measure A) (ν : Measure S) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (π : Plan n ((Reservoir n m × A) × (Reservoir n k × S))) :
    Learner n (m+k) where
  Seed := A × S
  seedLaw := μ.prod ν
  policy := π.changeSeed (splitData m k) (splitData_measurable m k)

def freezePilot (π : Plan n (D × S)) (d : D) :=
  π.changeSeed (fun s => (d,s)) measurable_prodMk_left

theorem freezePilot_payoff (π : Plan n (D × S)) (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (μ : Measure D) (ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (fun d => (freezePilot π d).payoff P ν) μ ∧
    π.payoff P (μ.prod ν) = ∫ d, (freezePilot π d).payoff P ν ∂μ := by
  have hp : MeasurePreserving (fun z : D × (Values n × S) => (z.2.1,z.1,z.2.2))
      (μ.prod (P.valuesLaw.prod ν)) (P.valuesLaw.prod (μ.prod ν)) :=
    (measurePreserving_prodAssoc P.valuesLaw μ ν).comp
      (((Measure.measurePreserving_swap (μ:=μ) (ν:=P.valuesLaw)).prod
        (MeasurePreserving.id ν)).comp ((measurePreserving_prodAssoc μ P.valuesLaw ν).symm
        MeasurableEquiv.prodAssoc))
  have hmap := integral_map (μ:=μ.prod (P.valuesLaw.prod ν)) hp.measurable.aemeasurable
    π.measurable_reward.aestronglyMeasurable
  rw [hp.map_eq] at hmap
  have hi := hp.integrable_comp_of_integrable (π.reward_integrable P (μ.prod ν) hP)
  have he : (fun d => (freezePilot π d).payoff P ν) =
      fun d => ∫ z : Values n × S, π.reward (z.1,d,z.2) ∂P.valuesLaw.prod ν := by
    funext d
    unfold freezePilot Plan.payoff
    simp_rw [Plan.changeSeed_reward]
  rw [he]
  exact ⟨hi.integral_prod_left,hmap.trans (integral_prod _ hi)⟩

theorem pilot_payoff (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (μ : Measure A) (ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : Plan n ((Reservoir n m × A) × (Reservoir n k × S))) :
    Integrable (fun d => (freezePilot π d).payoff P ((P.reservoirLaw k).prod ν))
      ((P.reservoirLaw m).prod μ) ∧
    (pilotLearner m k μ ν π).expectedReward P =
      ∫ d, (freezePilot π d).payoff P ((P.reservoirLaw k).prod ν) ∂(P.reservoirLaw m).prod μ := by
  obtain ⟨hi,he⟩ := freezePilot_payoff π P hP ((P.reservoirLaw m).prod μ) ((P.reservoirLaw k).prod ν)
  have hp := (MeasurePreserving.id P.valuesLaw).prod (splitData_preserves P m k μ ν)
  have hmap := integral_map (μ:=P.valuesLaw.prod ((P.reservoirLaw (m+k)).prod (μ.prod ν)))
    hp.measurable.aemeasurable π.measurable_reward.aestronglyMeasurable
  rw [hp.map_eq] at hmap
  refine ⟨hi,Eq.trans ?_ he⟩
  change (∫ z, (π.changeSeed (splitData m k) (splitData_measurable m k)).reward z
    ∂P.valuesLaw.prod ((P.reservoirLaw (m+k)).prod (μ.prod ν))) = _
  simp_rw [Plan.changeSeed_reward]
  exact hmap.symm

end FreeOrder.Upper.Bottom
end
