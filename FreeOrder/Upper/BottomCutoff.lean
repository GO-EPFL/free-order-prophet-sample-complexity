import FreeOrder.Upper.BottomProduct
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Minimum of independent tagged maxima. This is the cutoff used in
Section 8. Every tag is sampled independently of the reservoir, and a
fresh draw below the cutoff is replaced by zero. The finite-sample
analysis adapts the independent cutoff argument for Prophet Secretary. -/
open FreeOrder.Upper.Ranks FreeOrder.Upper.Ranks.Sample
open FreeOrder.Statistics

open MeasureTheory Set Filter
open scoped Topology NNReal
namespace FreeOrder.Upper.Ranks

lemma probReal_gt_eq_one_sub_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    μ.real {x | t < X x} = 1-μ.real {x | X x ≤ t} := by
  have he : {x | t < X x} = ({x | X x ≤ t} : Set Ω)ᶜ := by ext x; simp
  rw [he,probReal_compl_eq_one_sub (measurableSet_le hX measurable_const)]

lemma integral_eq_bounded_strict_layercake {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (H : ℝ≥0)
    (hRange : ∀ᵐ x ∂μ, X x ∈ Icc (0 : ℝ) H) :
    (∫ x, X x ∂μ) = ∫ t in Ioc (0 : ℝ) H, μ.real {x | t < X x} := by
  have hI : Integrable X μ := by
    apply Integrable.of_bound hX.aestronglyMeasurable H
    exact hRange.mono fun x hx => by simpa only [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  rw [hI.integral_eq_integral_meas_lt (hRange.mono fun _ h => h.1)]
  have hzero (t : ℝ) (ht : (H : ℝ) < t) : μ.real {x | t < X x} = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact hRange.mono fun _ hx => not_lt_of_ge (hx.2.trans ht.le)
  have heq : (fun t : ℝ => μ.real {x | t < X x}) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (Ioc (0 : ℝ) H).indicator (fun t => μ.real {x | t < X x}) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
    by_cases htH : t ≤ (H : ℝ)
    · rw [Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) H from ⟨ht0,htH⟩)]
    · rw [Set.indicator_of_notMem (show t ∉ Ioc (0 : ℝ) H from fun h => htH h.2),hzero t (not_le.mp htH)]
  calc
    _ = ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) H).indicator (fun t => μ.real {x | t < X x}) t := integral_congr_ae heq
    _ = ∫ t in Ioc (0 : ℝ) H, μ.real {x | t < X x} := by
      rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Ioi_self]

end FreeOrder.Upper.Ranks

open MeasureTheory Set Filter
open scoped Classical NNReal
namespace FreeOrder.Upper.Ranks

lemma uniformMinimum_indices_nonempty {m : ℕ} (hm : 1≤m) : (Finset.univ : Finset (Fin m)).Nonempty :=
  ⟨⟨0,by omega⟩,Finset.mem_univ _⟩

noncomputable def uniformMinimum (m : ℕ) (hm : 1≤m) (a : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' (uniformMinimum_indices_nonempty hm) a

lemma measurable_uniformMinimum (m : ℕ) (hm : 1≤m) : Measurable (uniformMinimum m hm) := by
  have h : Measurable (Finset.univ.inf' (uniformMinimum_indices_nonempty hm) (fun i (a : Fin m → ℝ) => a i)) :=
    Finset.inf'_induction (uniformMinimum_indices_nonempty hm) _ (fun _f hf _g hg => hf.inf hg)
      (fun i _ => measurable_pi_apply i)
  convert h using 1
  funext a
  simp only [uniformMinimum,Finset.inf'_apply]

lemma uniformMinimum_mem_unit (m : ℕ) (hm : 1≤m) :
    ∀ᵐ a ∂Sample.clocksLaw m, uniformMinimum m hm a∈Icc (0:ℝ) 1 := by
  filter_upwards [Sample.clocks_mem_unitInterval (n:=m)] with a ha
  refine ⟨?_,?_⟩
  · exact Finset.le_inf' (uniformMinimum_indices_nonempty hm) a (fun i _ => (ha i).1)
  · exact (Finset.inf'_le a (Finset.mem_univ (⟨0,by omega⟩ : Fin m))).trans (ha ⟨0,by omega⟩).2

lemma integrable_uniformMinimum (m : ℕ) (hm : 1≤m) :
    Integrable (uniformMinimum m hm) (Sample.clocksLaw m) := by
  apply Integrable.of_bound (measurable_uniformMinimum m hm).aestronglyMeasurable 1
  filter_upwards [uniformMinimum_mem_unit m hm] with a ha
  rw [Real.norm_eq_abs,abs_of_nonneg ha.1]
  exact ha.2

lemma uniformClock_open_lower {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Sample.uniformClock.real (Iio t)=t := by
  have hEq : Iio t =ᵐ[Sample.uniformClock] Iic t := by
    filter_upwards [Sample.uniformClock.ae_ne t] with u hu
    apply propext
    change u<t ↔ u≤t
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h hu⟩
  rw [measureReal_congr hEq,uniformClock_lowerCDF,min_eq_left ht.2,max_eq_left ht.1]

lemma uniformClock_closed_tail {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Sample.uniformClock.real (Ici t)=1-t := by
  have h := probReal_compl_eq_one_sub (μ:=Sample.uniformClock) (measurableSet_Iio (a:=t))
  simpa only [Set.compl_Iio,uniformClock_open_lower ht] using h

lemma uniformMinimum_strict_tail (m : ℕ) (hm : 1≤m) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    (Sample.clocksLaw m).real {a | t<uniformMinimum m hm a}=(1-t)^m := by
  have hSet : {a : Fin m → ℝ | t<uniformMinimum m hm a}=Set.univ.pi (fun _ : Fin m => Ioi t) := by
    ext a
    simp only [Set.mem_setOf_eq,uniformMinimum,Finset.lt_inf'_iff,Finset.mem_univ,forall_true_left,Set.mem_pi,Set.mem_univ,Set.mem_Ioi]
  change ((Sample.clocksLaw m) {a | t<uniformMinimum m hm a}).toReal=_
  rw [hSet,Sample.clocksLaw,Measure.pi_pi,ENNReal.toReal_prod]
  change (∏ _i : Fin m, Sample.uniformClock.real (Ioi t))=_
  have he : Sample.uniformClock.real (Ioi t)=1-t := by
    rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,uniformClock_lowerCDF,
      min_eq_left ht.2,max_eq_left ht.1]
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma uniformMinimum_closed_tail (m : ℕ) (hm : 1≤m) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    (Sample.clocksLaw m).real {a | t≤uniformMinimum m hm a}=(1-t)^m := by
  have hSet : {a : Fin m → ℝ | t≤uniformMinimum m hm a}=Set.univ.pi (fun _ : Fin m => Ici t) := by
    ext a
    simp only [Set.mem_setOf_eq,uniformMinimum,Finset.le_inf'_iff,Finset.mem_univ,forall_true_left,Set.mem_pi,Set.mem_univ,Set.mem_Ici]
  change ((Sample.clocksLaw m) {a | t≤uniformMinimum m hm a}).toReal=_
  rw [hSet,Sample.clocksLaw,Measure.pi_pi,ENNReal.toReal_prod]
  change (∏ _i : Fin m, Sample.uniformClock.real (Ici t))=_
  simp only [uniformClock_closed_tail ht,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- The Beta(1,m) CDF, with strict comparison also valid at atoms of the offers. -/
lemma uniformMinimum_cdf (m : ℕ) (hm : 1≤m) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    (Sample.clocksLaw m).real {a | uniformMinimum m hm a<t}=1-(1-t)^m := by
  have hSet : {a : Fin m → ℝ | uniformMinimum m hm a<t}={a | t≤uniformMinimum m hm a}ᶜ := by
    ext a
    simp only [Set.mem_setOf_eq,Set.mem_compl_iff,not_le]
  rw [hSet,probReal_compl_eq_one_sub (measurableSet_le measurable_const (measurable_uniformMinimum m hm)),uniformMinimum_closed_tail m hm ht]

lemma integral_uniformMinimum (m : ℕ) (hm : 1≤m) :
    (∫ a, uniformMinimum m hm a ∂Sample.clocksLaw m)=1/((m:ℝ)+1) := by
  rw [integral_eq_bounded_strict_layercake (Sample.clocksLaw m) (measurable_uniformMinimum m hm) (1:ℝ≥0) (uniformMinimum_mem_unit m hm)]
  change (∫ t in Ioc (0:ℝ) 1, (Sample.clocksLaw m).real {a | t<uniformMinimum m hm a})=1/((m:ℝ)+1)
  have hEq : (fun t : ℝ => (Sample.clocksLaw m).real {a | t<uniformMinimum m hm a}) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
      (fun t => (1-t)^m) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact uniformMinimum_strict_tail m hm ⟨ht.1.le,ht.2⟩
  rw [integral_congr_ae hEq,←intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num)]
  rw [intervalIntegral.integral_comp_sub_left (f:=fun t : ℝ => t^m) 1,integral_pow]
  norm_num

lemma uniformMinimum_small_probability (m : ℕ) (hm : 1≤m) :
    (Sample.clocksLaw m).real {a | uniformMinimum m hm a<1/(m:ℝ)^2}≤1/(m:ℝ) := by
  have hmR : (1:ℝ)≤m := by exact_mod_cast hm
  have hm0 : (m:ℝ)≠0 := by positivity
  have hLevel : 1/(m:ℝ)^2∈Icc (0:ℝ) 1 := by
    constructor
    · positivity
    · exact (div_le_one (by positivity : (0:ℝ)<(m:ℝ)^2)).mpr (by nlinarith only [hmR])
  rw [uniformMinimum_cdf m hm hLevel]
  have hProd := (FreeOrder.Upper.Pooling.product_deficit
    (Finset.univ : Finset (Fin m)) (fun _ => 1/(m:ℝ)^2)
    (fun _ _ => hLevel.1) (fun _ _ => hLevel.2)).2.2.1
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.sum_const,nsmul_eq_mul] at hProd
  have hScale : (m:ℝ)*(1/(m:ℝ)^2)=1/(m:ℝ) := by
    rw [mul_one_div,pow_two,←div_div,div_self hm0]
  rwa [hScale] at hProd

end FreeOrder.Upper.Ranks

open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace FreeOrder.Upper.Bottom
open FreeOrder.Model
variable {n q : ℕ}

def outerTrainingRows (y : Reservoir n q) : Fin q → Fin n → ℝ := fun r i => y i r

lemma outerTrainingRows_measurePreserving (P : Instance n) (q : ℕ) :
    MeasurePreserving (outerTrainingRows (n:=n) (q:=q)) (P.reservoirLaw q) (Measure.pi (fun _ : Fin q => P.valuesLaw)) :=
  (trainingColumns_measurePreserving P).comp (P.reservoirCoordinates_measurePreserving q)

noncomputable def outerTagRowsLaw (n q : ℕ) : Measure (Fin q → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin q => Sample.clocksLaw n)

instance outerTagRowsLaw_probability (n q : ℕ) : IsProbabilityMeasure (outerTagRowsLaw n q) := by unfold outerTagRowsLaw;infer_instance

noncomputable def taggedTrainingRows (y : Reservoir n q) (tags : Fin q → Fin n → ℝ) : Fin q → Fin n → ℝ × ℝ :=
  fun r i => (y i r,tags r i)

lemma measurable_taggedTrainingRows : Measurable (fun p : Reservoir n q × (Fin q → Fin n → ℝ) => taggedTrainingRows p.1 p.2) := by
  apply measurable_pi_lambda
  intro r
  apply measurable_pi_lambda
  intro i
  have hValue : Measurable (fun p : Reservoir n q × (Fin q → Fin n → ℝ) => p.1 i r) :=
    (measurable_pi_apply r).comp ((measurable_pi_apply i).comp measurable_fst)
  have hTag : Measurable (fun p : Reservoir n q × (Fin q → Fin n → ℝ) => p.2 r i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply r).comp measurable_snd)
  exact hValue.prodMk hTag

lemma taggedTrainingRows_measurePreserving (P : Instance n) (q : ℕ) :
    MeasurePreserving (fun p : Reservoir n q × (Fin q → Fin n → ℝ) => taggedTrainingRows p.1 p.2)
      ((P.reservoirLaw q).prod (outerTagRowsLaw n q)) (Measure.pi (fun _ : Fin q => P.taggedValuesLaw)) := by
  have hOffer : MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun i => (p.1 i,p.2 i))
      (P.valuesLaw.prod (Sample.clocksLaw n)) P.taggedValuesLaw :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) P.law (fun _ => Sample.uniformClock)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
  have hRowPair := (measurePreserving_arrowProdEquivProdArrow (Fin n → ℝ) (Fin n → ℝ) (Fin q)
    (fun _ => P.valuesLaw) (fun _ => Sample.clocksLaw n)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow (Fin n → ℝ) (Fin n → ℝ) (Fin q))
  have hAll : MeasurePreserving (fun a : Fin q → ((Fin n → ℝ) × (Fin n → ℝ)) => fun r i => ((a r).1 i,(a r).2 i))
      (Measure.pi (fun _ : Fin q => P.valuesLaw.prod (Sample.clocksLaw n))) (Measure.pi (fun _ : Fin q => P.taggedValuesLaw)) := by
    refine ⟨measurable_pi_lambda _ (fun r => hOffer.measurable.comp (measurable_pi_apply r)),?_⟩
    rw [Measure.pi_map_pi (fun _ => hOffer.measurable.aemeasurable)]
    simp only [hOffer.map_eq]
  exact hAll.comp (hRowPair.comp ((outerTrainingRows_measurePreserving P q).prod (MeasurePreserving.id (outerTagRowsLaw n q))))

end FreeOrder.Upper.Bottom

open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Bottom
open FreeOrder.Model FreeOrder.Upper.Ranks
variable {n : ℕ}

noncomputable def outerCutoffTaggedRows (m : ℕ) (hm : 1≤m) (a : Fin m → Fin n → ℝ × ℝ) : TaggedValue :=
  if hn : 0<n then Finset.univ.inf' (outerOfferIndices_nonempty (show 0<m by omega))
    (fun r => outerTaggedMaximum hn (a r)) else toLex (0,0)

lemma measurable_outerCutoffTaggedRows (m : ℕ) (hm : 1≤m) :
    Measurable (outerCutoffTaggedRows (n:=n) m hm) := by
  by_cases hn : 0<n
  · have hEach (r : Fin m) : Measurable (fun a : Fin m → Fin n → ℝ × ℝ => outerTaggedMaximum hn (a r)) :=
      (measurable_outerTaggedMaximum hn).comp (measurable_pi_apply r)
    have hInf : Measurable (Finset.univ.inf' (outerOfferIndices_nonempty (show 0<m by omega))
        (fun r (a : Fin m → Fin n → ℝ × ℝ) => outerTaggedMaximum hn (a r))) :=
      Finset.inf'_induction (outerOfferIndices_nonempty (show 0<m by omega)) _
        (fun _f hf _g hg => hf.inf hg) (fun r _ => hEach r)
    convert hInf using 1
    funext a
    simp only [outerCutoffTaggedRows,dif_pos hn,Finset.inf'_apply]
  · unfold outerCutoffTaggedRows
    simp only [dif_neg hn]
    exact measurable_const

noncomputable def outerCutoff (m : ℕ) (hm : 1≤m)
    (p : Reservoir n m × (Fin m → Fin n → ℝ)) : ℝ × ℝ :=
  ofLex (outerCutoffTaggedRows m hm (taggedTrainingRows p.1 p.2))

lemma measurable_outerCutoff (m : ℕ) (hm : 1≤m) : Measurable (outerCutoff (n:=n) m hm) := by
  have hTagged := (measurable_outerCutoffTaggedRows (n:=n) m hm).comp (measurable_taggedTrainingRows (n:=n) (q:=m))
  convert measurable_ofTaggedValue.comp hTagged using 1
  funext p
  rfl

/-- Monotonicity of the true tagged CDF commutes with the finite cutoff minimum. -/
lemma outerCutoff_score_eq_inf (P : Instance n) (hn : 0<n) (m : ℕ) (hm : 1≤m)
    (a : Fin m → Fin n → ℝ × ℝ) :
    P.taggedVoidProbability (ofLex (outerCutoffTaggedRows m hm a))=
      Finset.univ.inf' (outerOfferIndices_nonempty (show 0<m by omega))
        (fun r => P.taggedVoidProbability (ofLex (outerTaggedMaximum hn (a r)))) := by
  simp_rw [←P.outerTaggedMaximum_cdf_eq_void hn]
  rw [outerCutoffTaggedRows,dif_pos hn]
  exact Finset.apply_inf'_eq_inf'_comp (outerOfferIndices_nonempty (show 0<m by omega))
    (orderCDF (P.outerTaggedMaximumLaw hn)) (fun x y => (orderCDF_monotone (P.outerTaggedMaximumLaw hn)).map_inf x y)

end FreeOrder.Upper.Bottom

open MeasureTheory Set Filter
open scoped Classical
namespace FreeOrder.Upper.Bottom
open FreeOrder.Model FreeOrder.Upper.Ranks
variable {n : ℕ}

noncomputable def outerCutoffDataLaw (P : Instance n) (m : ℕ) :
    Measure (Reservoir n m × (Fin m → Fin n → ℝ)) :=
  (P.reservoirLaw m).prod (outerTagRowsLaw n m)

instance outerCutoffDataLaw_probability (P : Instance n) (m : ℕ) :
    IsProbabilityMeasure (outerCutoffDataLaw P m) := by
  unfold outerCutoffDataLaw
  infer_instance

noncomputable def outerCutoffRoundScores (P : Instance n) (hn : 0<n) (m : ℕ)
    (p : Reservoir n m × (Fin m → Fin n → ℝ)) : Fin m → ℝ :=
  fun r => P.taggedVoidProbability (ofLex (outerTaggedMaximum hn (taggedTrainingRows p.1 p.2 r)))

lemma outerCutoffRoundScores_measurePreserving (P : Instance n) (hn : 0<n) (m : ℕ) :
    MeasurePreserving (outerCutoffRoundScores P hn m) (outerCutoffDataLaw P m) (Sample.clocksLaw m) := by
  have hOne := P.outerTaggedMaximum_score_measurePreserving hn
  have hAll : MeasurePreserving
      (fun a : Fin m → Fin n → ℝ × ℝ => fun r => P.taggedVoidProbability (ofLex (outerTaggedMaximum hn (a r))))
      (Measure.pi (fun _ : Fin m => P.taggedValuesLaw)) (Sample.clocksLaw m) := by
    refine ⟨measurable_pi_lambda _ (fun r => hOne.measurable.comp (measurable_pi_apply r)),?_⟩
    rw [Measure.pi_map_pi (fun _ => hOne.measurable.aemeasurable)]
    simp only [hOne.map_eq,Sample.clocksLaw]
  exact hAll.comp (taggedTrainingRows_measurePreserving P m)

lemma outerCutoff_score_eq_minimum (P : Instance n) (hn : 0<n) (m : ℕ) (hm : 1≤m)
    (p : Reservoir n m × (Fin m → Fin n → ℝ)) :
    P.taggedVoidProbability (outerCutoff m hm p)=uniformMinimum m hm (outerCutoffRoundScores P hn m p) := by
  exact outerCutoff_score_eq_inf P hn m hm _

lemma measurable_outerCutoff_score (P : Instance n) (hn : 0<n) (m : ℕ) (hm : 1≤m) :
    Measurable (fun p : Reservoir n m × (Fin m → Fin n → ℝ) => P.taggedVoidProbability (outerCutoff m hm p)) := by
  have hEq : (fun p => P.taggedVoidProbability (outerCutoff m hm p))=
      (fun p => uniformMinimum m hm (outerCutoffRoundScores P hn m p)) :=
    funext (outerCutoff_score_eq_minimum P hn m hm)
  rw [hEq]
  exact (measurable_uniformMinimum m hm).comp (outerCutoffRoundScores_measurePreserving P hn m).measurable

/-- The strict Beta(1,m) CDF of the true score at the observable cutoff. -/
theorem outerCutoff_score_cdf (P : Instance n) (hn : 0<n) (m : ℕ) (hm : 1≤m)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    (outerCutoffDataLaw P m).real {p | P.taggedVoidProbability (outerCutoff m hm p)<t}=1-(1-t)^m := by
  have hMP := outerCutoffRoundScores_measurePreserving P hn m
  have hMeas : MeasurableSet {a : Fin m → ℝ | uniformMinimum m hm a<t} :=
    measurableSet_lt (measurable_uniformMinimum m hm) measurable_const
  have h := map_measureReal_apply (μ:=outerCutoffDataLaw P m) hMP.measurable hMeas
  rw [hMP.map_eq] at h
  have hEq : {p | P.taggedVoidProbability (outerCutoff m hm p)<t}=
      outerCutoffRoundScores P hn m ⁻¹' {a | uniformMinimum m hm a<t} := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_preimage,outerCutoff_score_eq_minimum P hn m hm]
  rw [hEq,←h,uniformMinimum_cdf m hm ht]

lemma integral_outerCutoff_score (P : Instance n) (hn : 0<n) (m : ℕ) (hm : 1≤m) :
    (∫ p, P.taggedVoidProbability (outerCutoff m hm p) ∂outerCutoffDataLaw P m)=1/((m:ℝ)+1) := by
  have hMP := outerCutoffRoundScores_measurePreserving P hn m
  have h := integral_map (μ:=outerCutoffDataLaw P m) hMP.measurable.aemeasurable
    (measurable_uniformMinimum m hm).aestronglyMeasurable
  rw [hMP.map_eq] at h
  simp_rw [outerCutoff_score_eq_minimum P hn m hm]
  rw [←h,integral_uniformMinimum]

lemma outerCutoff_small_score_probability (P : Instance n) (hn : 0<n) (m : ℕ) (hm : 1≤m) :
    (outerCutoffDataLaw P m).real {p | P.taggedVoidProbability (outerCutoff m hm p)<1/(m:ℝ)^2}≤1/(m:ℝ) := by
  have hMP := outerCutoffRoundScores_measurePreserving P hn m
  have hMeas : MeasurableSet {a : Fin m → ℝ | uniformMinimum m hm a<1/(m:ℝ)^2} :=
    measurableSet_lt (measurable_uniformMinimum m hm) measurable_const
  have h := map_measureReal_apply (μ:=outerCutoffDataLaw P m) hMP.measurable hMeas
  rw [hMP.map_eq] at h
  have hEq : {p | P.taggedVoidProbability (outerCutoff m hm p)<1/(m:ℝ)^2}=
      outerCutoffRoundScores P hn m ⁻¹' {a | uniformMinimum m hm a<1/(m:ℝ)^2} := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_preimage,outerCutoff_score_eq_minimum P hn m hm]
  rw [hEq,←h]
  exact uniformMinimum_small_probability m hm

end FreeOrder.Upper.Bottom

open MeasureTheory Set Filter
open scoped Classical
namespace FreeOrder.Upper.Bottom
open FreeOrder.Model FreeOrder.Upper.Ranks
variable {n : ℕ}

lemma outerCutoff_retainedMaximum_integrable (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (m : ℕ) (hm : 1≤m) :
    Integrable (fun p => (P.retainedAtTag (outerCutoff m hm p)).expectedMaximum) (outerCutoffDataLaw P m) :=
  P.integrable_retainedAtTag_expectedMaximum hP _ (measurable_outerCutoff m hm)

/-- Expected retained prophet value, including the empty instance. -/
theorem outerCutoff_retainedMaximum_mean (P : Instance n)
    (hP : Integrable Instance.maximum P.valuesLaw) (m : ℕ) (hm : 1≤m) :
    ((m:ℝ)/((m:ℝ)+1))*P.expectedMaximum≤
      ∫ p, (P.retainedAtTag (outerCutoff m hm p)).expectedMaximum ∂outerCutoffDataLaw P m := by
  by_cases hn : 0<n
  · have hQm := measurable_outerCutoff_score P hn m hm
    have hQI : Integrable (fun p => P.taggedVoidProbability (outerCutoff m hm p)) (outerCutoffDataLaw P m) := by
      apply Integrable.of_bound hQm.aestronglyMeasurable 1
      exact Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs,abs_of_nonneg (P.taggedVoidProbability_mem_unit _).1]
        exact (P.taggedVoidProbability_mem_unit _).2
    have hLI : Integrable (fun p => (1-P.taggedVoidProbability (outerCutoff m hm p))*P.expectedMaximum) (outerCutoffDataLaw P m) :=
      ((integrable_const 1).sub hQI).mul_const _
    have hLE := integral_mono hLI (outerCutoff_retainedMaximum_integrable P hP m hm)
      (fun p => P.retainedAtTag_expectedMaximum_lower hP (outerCutoff m hm p))
    rw [integral_mul_const,integral_sub (integrable_const 1) hQI,
      integral_outerCutoff_score P hn m hm] at hLE
    simp only [integral_const,probReal_univ,one_smul] at hLE
    have hCoeff : (m:ℝ)/((m:ℝ)+1)=1-1/((m:ℝ)+1) := by
      field_simp
      ring
    rwa [hCoeff]
  · have hn0 : n=0 := by omega
    subst n
    have hMaximum : (Instance.maximum : (Fin 0 → ℝ) → ℝ)=fun _ => 0 := by
      funext x
      exact le_antisymm (Instance.maximum_le x le_rfl (fun i => Fin.elim0 i)) (Instance.maximum_nonnegative x)
    have hM : P.expectedMaximum=0 := by simp only [Instance.expectedMaximum,hMaximum,integral_zero]
    rw [hM,mul_zero]
    exact integral_nonneg (fun p => (P.retainedAtTag _).expectedMaximum_nonnegative)

/-- The high-probability positive-count comparison holds even for n=0 and m=1. -/
theorem outerCutoff_positiveCount_probability (P : Instance n) (m : ℕ) (hm : 1≤m) :
    (outerCutoffDataLaw P m).real {p | 2*Real.log (m:ℝ)<(P.retainedAtTag (outerCutoff m hm p)).positiveCount}≤1/(m:ℝ) := by
  by_cases hn : 0<n
  · refine (measureReal_mono (μ:=outerCutoffDataLaw P m) ?_ (measure_ne_top _ _)).trans
      (outerCutoff_small_score_probability P hn m hm)
    intro p hp
    change 2*Real.log (m:ℝ)<(P.retainedAtTag (outerCutoff m hm p)).positiveCount at hp
    change P.taggedVoidProbability (outerCutoff m hm p)<1/(m:ℝ)^2
    by_contra h
    exact (not_lt_of_ge (P.retainedAtTag_positiveCount_le_two_log _ hm (le_of_not_gt h))) hp
  · have hn0 : n=0 := by omega
    subst n
    have hmR : (1:ℝ)≤m := by exact_mod_cast hm
    have hLog : 0≤Real.log (m:ℝ) := Real.log_nonneg hmR
    have hSet : {p : Reservoir 0 m × (Fin m → Fin 0 → ℝ) |
        2*Real.log (m:ℝ)<(P.retainedAtTag (outerCutoff m hm p)).positiveCount}=∅ := by
      ext p
      simp only [Set.mem_setOf_eq,Instance.positiveCount,Instance.tailCount,Finset.univ_eq_empty,Finset.sum_empty,Set.mem_empty_iff_false,iff_false]
      linarith
    rw [hSet,measureReal_empty]
    positivity

lemma measurableSet_outerCutoff_positiveCount_failure (P : Instance n) (m : ℕ) (hm : 1≤m) :
    MeasurableSet {p : Reservoir n m × (Fin m → Fin n → ℝ) |
      2*Real.log (m:ℝ)<(P.retainedAtTag (outerCutoff m hm p)).positiveCount} :=
  measurableSet_lt measurable_const (P.measurable_retainedAtTag_positiveCount.comp (measurable_outerCutoff m hm))

end FreeOrder.Upper.Bottom

namespace FreeOrder.Upper.Bottom
open FreeOrder.Model MeasureTheory Set

/-- The discarded expected maximum is at most M/(m+1), and the retained
positive tail count exceeds 2 log m on at most 1/m of the sample outcomes. -/
theorem bottom_cutoff {n : ℕ} (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (m : ℕ) (hm : 1 ≤ m) :
    let t := outerCutoff (n:=n) m hm
    let ν := outerCutoffDataLaw P m
    (∀ z, (P.retainedAtTag (t z)).expectedMaximum ≤ P.expectedMaximum) ∧
    Integrable (fun z => P.expectedMaximum - (P.retainedAtTag (t z)).expectedMaximum) ν ∧
    (∫ z, P.expectedMaximum - (P.retainedAtTag (t z)).expectedMaximum ∂ν) ≤
      P.expectedMaximum / (m+1) ∧
    MeasurableSet {z | 2*Real.log (m:ℝ) < (P.retainedAtTag (t z)).positiveCount} ∧
    ν.real {z | 2*Real.log (m:ℝ) < (P.retainedAtTag (t z)).positiveCount} ≤ 1/m := by
  intro t ν
  have hi := outerCutoff_retainedMaximum_integrable P hP m hm
  refine ⟨fun _ => P.retainedAtTag_expectedMaximum_le hP _, (integrable_const _).sub hi,
    ?_, measurableSet_outerCutoff_positiveCount_failure P m hm, outerCutoff_positiveCount_probability P m hm⟩
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  apply sub_le_iff_le_add.mpr
  have hh := outerCutoff_retainedMaximum_mean P hP m hm
  exact le_trans (le_of_eq (show P.expectedMaximum = P.expectedMaximum / (m+1) +
    ((m:ℝ)/(m+1))*P.expectedMaximum by field_simp; ring)) (add_le_add le_rfl hh)

end FreeOrder.Upper.Bottom
