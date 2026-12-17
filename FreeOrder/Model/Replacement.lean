import FreeOrder.Model.Instance

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace FreeOrder.Model

lemma measurePreserving_replaceCoordinate_law {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace A] (μ : ι → Measure A) [∀ j, IsProbabilityMeasure (μ j)]
    (ν : Measure A) [IsProbabilityMeasure ν] (i : ι) :
    MeasurePreserving (fun z : (ι → A) × A ↦ Function.update z.1 i z.2)
      ((Measure.pi μ).prod ν) (Measure.pi (Function.update μ i ν)) := by
  haveI : ∀ j, IsProbabilityMeasure ((Function.update μ i ν) j) := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using (inferInstance : IsProbabilityMeasure ν)
    · simpa only [Function.update_of_ne hj] using (inferInstance : IsProbabilityMeasure (μ j))
  have hm : Measurable (fun z : (ι → A) × A ↦ Function.update z.1 i z.2) := by
    apply measurable_pi_lambda
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using (measurable_snd : Measurable (Prod.snd : (ι → A) × A → A))
    · simpa only [Function.update_of_ne hj, Function.comp_def] using ((measurable_pi_apply j).comp measurable_fst)
  refine ⟨hm, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  have he : (fun z : (ι → A) × A ↦ Function.update z.1 i z.2) ⁻¹' (univ.pi s) =
      (univ.pi (Function.update s i univ)) ×ˢ s i := by
    ext z
    simp only [mem_preimage, mem_pi, mem_univ, forall_true_left, mem_prod]
    constructor
    · intro hz
      refine ⟨?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          simp
        · simpa [Function.update_of_ne hj] using hz j
      · simpa using hz i
    · rintro ⟨hz, hi⟩ j
      by_cases hj : j = i
      · subst j
        simpa using hi
      · simpa [Function.update_of_ne hj] using hz j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), he, Measure.prod_prod, Measure.pi_pi]
  have hleft : (∏ j, μ j ((Function.update s i univ) j)) = ∏ j ∈ Finset.univ.erase i, μ j (s j) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, measure_univ, mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hleft, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

end FreeOrder.Model
