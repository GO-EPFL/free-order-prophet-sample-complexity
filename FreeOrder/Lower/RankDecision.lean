import FreeOrder.Lower.CommonDecision
import FreeOrder.Model.IID

/-!
# One test per position, including for a learned inspection order

At each rank the identity of the inspected variable is training-dependent.
We first resample the current value under each label, then reunite the
disjoint rank events. This charges the variation distance only once per
rank, regardless of the number of possible labels at that rank.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section
namespace FreeOrder.Lower
open FreeOrder.Model

variable {n : ℕ} {S : Type} [MeasurableSpace S] (π : Plan n S)

def rankReach (j : Fin n) : Set (Values n × S) := ⋃ i, π.atRank i j

def takeAfterUpdate (i j : Fin n) (x : ℝ) : Set (Values n × S) :=
  π.atRank i j ∩ {z | π.accept z.2 (Function.update z.1 i x) i}

def rankTake (j : Fin n) (x : ℝ) : Set (Values n × S) :=
  ⋃ i, takeAfterUpdate π i j x

theorem measurable_rankReach (j : Fin n) : MeasurableSet (rankReach π j) :=
  MeasurableSet.iUnion fun i => π.measurable_atRank i j

theorem measurable_takeAfterUpdate (i j : Fin n) (x : ℝ) :
    MeasurableSet (takeAfterUpdate π i j x) := by
  have hm : Measurable (fun z : Values n × S => (Function.update z.1 i x, z.2)) :=
    (measurable_update_left.comp measurable_fst).prodMk measurable_snd
  exact (π.measurable_atRank i j).inter ((π.measurable i).preimage hm)

theorem measurable_rankTake (j : Fin n) (x : ℝ) : MeasurableSet (rankTake π j x) :=
  MeasurableSet.iUnion fun i => measurable_takeAfterUpdate π i j x

theorem rankTake_subset (j : Fin n) (x : ℝ) : rankTake π j x ⊆ rankReach π j := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨i,hi.1⟩

def sliceLoss (v : ℕ → ℝ) (j i : Fin n) : Values n × S → ℝ :=
  (π.atRank i j).indicator (fun a => π.actionRegret v a i)

theorem sliceLoss_split (v : ℕ → ℝ) (j i : Fin n) (z : Values n × S) :
    sliceLoss π v j i z =
      (π.atRank i j).indicator (fun a => max (a.1 i) (v (j.val+1))) z -
      (π.atRank i j ∩ π.selected i).indicator (fun a => a.1 i) z -
      (π.atRank i j \ π.selected i).indicator (fun _ => v (j.val+1)) z := by
  by_cases hr : z ∈ π.atRank i j
  · have ha : π.reaches z.2 z.1 i := hr.1
    have hpos : π.rank z.2 i = j := hr.2
    by_cases hh : π.accept z.2 z.1 i <;>
      simp [sliceLoss, Plan.actionRegret, Set.indicator, hr, Plan.selected, Plan.wins, ha, hh, hpos]
  · simp [sliceLoss, Set.indicator, hr]

theorem measurable_sliceLoss (v : ℕ → ℝ) (j i : Fin n) : Measurable (sliceLoss π v j i) := by
  rw [funext (sliceLoss_split π v j i)]
  have h : Measurable (fun a : Values n × S => a.1 i) := (measurable_pi_apply i).comp measurable_fst
  have hm := π.measurable_atRank i j
  have hm' := π.selected_measurable i
  exact (((h.max measurable_const).indicator hm).sub
    (h.indicator (hm.inter hm'))).sub (measurable_const.indicator (hm.diff hm'))

theorem integrable_sliceLoss (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (hP : Integrable Instance.maximum P.valuesLaw) (v : ℕ → ℝ) (j i : Fin n) :
    Integrable (sliceLoss π v j i) (P.valuesLaw.prod ν) := by
  have h : Integrable (fun z : Values n × S => z.1 i) (P.valuesLaw.prod ν) :=
    (measurePreserving_fst (μ := P.valuesLaw) (ν := ν)).integrable_comp_of_integrable
      (P.integrable_coordinate_of_maximum hP i)
  rw [funext (sliceLoss_split π v j i)]
  have hm := π.measurable_atRank i j
  have hm' := π.selected_measurable i
  exact (((h.sup (integrable_const (v (j.val+1)))).indicator hm).sub
    (h.indicator (hm.inter hm'))).sub ((integrable_const _).indicator (hm.diff hm'))

/-- Before resampling x the joint variable z contains all positions, even
those the learner has not seen. The rank event is unchanged by the update. -/
theorem resampled_loss_split (v : ℕ → ℝ) (j i : Fin n) (z : Values n × S) (x : ℝ) :
    sliceLoss π v j i (Plan.resample i (z,x)) =
      (π.atRank i j \ takeAfterUpdate π i j x).indicator
        (fun _ => actionLoss (v (j.val+1)) x false) z +
      (takeAfterUpdate π i j x).indicator (fun _ => actionLoss (v (j.val+1)) x true) z := by
  have hr : Plan.resample i (z,x) ∈ π.atRank i j ↔ z ∈ π.atRank i j := by
    simp [Plan.atRank, Plan.resample, Plan.reached, π.reaches_update]
  have hw : Plan.resample i (z,x) ∈ π.selected i ↔
      π.reaches z.2 z.1 i ∧ π.accept z.2 (Function.update z.1 i x) i := by
    simp [Plan.selected, Plan.wins, Plan.resample, π.reaches_update]
  have hval : (Plan.resample i (z,x)).1 i = x := Function.update_self _ _ _
  rw [sliceLoss_split]
  by_cases hz : z ∈ π.atRank i j
  · have hreach : π.reaches z.2 z.1 i := hz.1
    by_cases ht : π.accept z.2 (Function.update z.1 i x) i <;>
      simp [Set.indicator, hr, hw, hval, hz, takeAfterUpdate, ht, hreach, actionLoss]
  · simp [Set.indicator, hr, hz, takeAfterUpdate]

theorem sum_positionLoss (μ : Measure (Values n × S)) [IsFiniteMeasure μ]
    (j : Fin n) (t x : ℝ) :
    (∑ i, positionLoss μ (π.atRank i j) (takeAfterUpdate π i j) t x) =
      positionLoss μ (rankReach π j) (rankTake π j) t x := by
  have hu {z : Values n × S} {i l : Fin n} (hi : z ∈ π.atRank i j)
      (hl : z ∈ π.atRank l j) : i = l := (π.rank z.2).injective (hi.2.trans hl.2.symm)
  have hunion : (rankReach π j \ rankTake π j x) =
      ⋃ i, (π.atRank i j \ takeAfterUpdate π i j x) := by
    ext z
    constructor
    · rintro ⟨h,h'⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨i,hi,fun hh => h' (mem_iUnion.mpr ⟨i,hh⟩)⟩
    · intro h
      obtain ⟨i, hi, hh⟩ := mem_iUnion.mp h
      refine ⟨mem_iUnion.mpr ⟨i,hi⟩, ?_⟩
      intro hc
      obtain ⟨l, hl⟩ := mem_iUnion.mp hc
      have he := hu hi hl.1
      subst l
      exact hh hl
  unfold positionLoss
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hunion,
      measureReal_iUnion_fintype _ (fun i => (π.measurable_atRank i j).diff
        (measurable_takeAfterUpdate π i j x))]
  · unfold rankTake
    rw [measureReal_iUnion_fintype _ (fun i => measurable_takeAfterUpdate π i j x)]
    exact fun _ _ hne => Set.disjoint_left.mpr fun _ hi hl => hne (hu hi.1 hl.1)
  · exact fun _ _ hne => Set.disjoint_left.mpr fun _ hi hl => hne (hu hi.1 hl.1)

theorem slice_position_integral (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (hP : Integrable Instance.maximum P.valuesLaw) (v : ℕ → ℝ) (j i : Fin n) :
    Integrable (positionLoss (P.valuesLaw.prod ν) (π.atRank i j)
      (takeAfterUpdate π i j) (v (j.val+1))) (P.law i) ∧
    (∫ z, sliceLoss π v j i z ∂P.valuesLaw.prod ν) =
      ∫ x, positionLoss (P.valuesLaw.prod ν) (π.atRank i j)
        (takeAfterUpdate π i j) (v (j.val+1)) x ∂P.law i := by
  let ρ := P.valuesLaw.prod ν
  let L := sliceLoss π v j i
  let f := L ∘ Plan.resample (S := S) i
  have hmp := Plan.resample_preserves P ν i
  have hint : Integrable f (ρ.prod (P.law i)) :=
    hmp.integrable_comp_of_integrable (integrable_sliceLoss π P ν hP v j i)
  have hmeas : Measurable L := measurable_sliceLoss π v j i
  have hcond : (fun x => ∫ z, f (z,x) ∂ρ) =
      positionLoss ρ (π.atRank i j) (takeAfterUpdate π i j) (v (j.val+1)) := by
    funext x
    have h₁ := measurable_takeAfterUpdate π i j x
    have h₀ := (π.measurable_atRank i j).diff h₁
    change (∫ z, sliceLoss π v j i (Plan.resample i (z,x)) ∂ρ) = _
    simp_rw [resampled_loss_split]
    rw [integral_add ((integrable_const _).indicator h₀) ((integrable_const _).indicator h₁),
      integral_indicator_const _ h₀, integral_indicator_const _ h₁, smul_eq_mul, smul_eq_mul]
    rfl
  constructor
  · change Integrable (positionLoss ρ _ _ _) _
    rw [← hcond]
    exact hint.integral_prod_right
  · have hmap := integral_map (μ := ρ.prod (P.law i)) hmp.measurable.aemeasurable
      hmeas.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    change (∫ z, L z ∂ρ) = ∫ x, positionLoss ρ _ _ _ x ∂P.law i
    rw [hmap, ← hcond]
    exact integral_prod_symm f hint

theorem rank_position_integral (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (hP : Integrable Instance.maximum P.valuesLaw)
    {μ : Measure ℝ} (hiid : ∀ i, P.law i = μ) (v : ℕ → ℝ) (j : Fin n) :
    Integrable (positionLoss (P.valuesLaw.prod ν) (rankReach π j)
      (rankTake π j) (v (j.val+1))) μ ∧
    (∫ z, π.lossAtRank v j z ∂P.valuesLaw.prod ν) =
      ∫ x, positionLoss (P.valuesLaw.prod ν) (rankReach π j)
        (rankTake π j) (v (j.val+1)) x ∂μ := by
  let ρ := P.valuesLaw.prod ν
  let f := fun i => positionLoss ρ (π.atRank i j) (takeAfterUpdate π i j) (v (j.val+1))
  have h (i : Fin n) := slice_position_integral π P ν hP v j i
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (f i) μ := by
    rw [← hiid i]
    exact (h i).1
  have hsum : (fun x => ∑ i, f i x) = positionLoss ρ (rankReach π j)
      (rankTake π j) (v (j.val+1)) := funext (sum_positionLoss π ρ j _)
  rw [← hsum]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  change (∫ z, ∑ i, sliceLoss π v j i z ∂ρ) = _
  rw [integral_finsetSum _ (fun i _ => integrable_sliceLoss π P ν hP v j i),
      integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hiid i]
  exact (h i).2

/-- The two-world lower bound for one position of a real precommitted plan. -/
theorem rank_test (P₀ P₁ : Instance n) (ν₀ ν₁ : Measure S)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hP₀ : Integrable Instance.maximum P₀.valuesLaw)
    (hP₁ : Integrable Instance.maximum P₁.valuesLaw)
    {μ₀ μ₁ : Measure ℝ} (hi₀ : ∀ i, P₀.law i = μ₀) (hi₁ : ∀ i, P₁.law i = μ₁)
    (v₀ v₁ : ℕ → ℝ) (j : Fin n)
    {η d : ℝ} (hd : 0 < d) (horder : v₀ (j.val+1) ≤ v₁ (j.val+1))
    (h₀ : ENNReal.ofReal d • volume.restrict (Ioc (v₀ (j.val+1)) (v₁ (j.val+1))) ≤ μ₀)
    (h₁ : ENNReal.ofReal d • volume.restrict (Ioc (v₀ (j.val+1)) (v₁ (j.val+1))) ≤ μ₁)
    (htv : ∀ s : Set (Values n × S), MeasurableSet s →
      (P₀.valuesLaw.prod ν₀).real s ≤ (P₁.valuesLaw.prod ν₁).real s + η) :
    d * (((P₀.valuesLaw.prod ν₀).real (rankReach π j) - η) *
      ((v₁ (j.val+1)-v₀ (j.val+1))^2/4)) ≤
      (∫ z, π.lossAtRank v₀ j z ∂P₀.valuesLaw.prod ν₀) +
      (∫ z, π.lossAtRank v₁ j z ∂P₁.valuesLaw.prod ν₁) := by
  obtain ⟨hf, h₀'⟩ := rank_position_integral π P₀ ν₀ hP₀ hi₀ v₀ j
  obtain ⟨hg, h₁'⟩ := rank_position_integral π P₁ ν₁ hP₁ hi₁ v₁ j
  rw [h₀', h₁']
  exact common_history_regret (rankTake_subset π j) (measurable_rankTake π j)
    horder hd htv h₀ h₁ hf hg

end FreeOrder.Lower
