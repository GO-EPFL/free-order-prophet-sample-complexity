import FreeOrder.Upper.UniformRanks
import FreeOrder.Statistics.TrainingCoordinates
import FreeOrder.Upper.PoissonProduct
import Mathlib.Probability.ConditionalProbability

/-! A fixed tagged cutoff and the law of its retained offers. The split-mean
argument and tagged CDF calculation adapt the corresponding outer-cutoff
lemmas from the Prophet Secretary formalization. -/

open FreeOrder.Upper.Ranks FreeOrder.Upper.Ranks.Sample

open MeasureTheory Set Filter
namespace FreeOrder.Upper.Ranks
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem lower_split_integral_le_probability_mul {X : Ω → ℝ} (hX : Integrable X μ)
    {A : Set Ω} (hA : MeasurableSet A) {c : ℝ}
    (hLow : ∀ᵐ ω ∂μ, ω∈A → X ω≤c) (hHigh : ∀ᵐ ω ∂μ, ω∉A → c≤X ω) :
    (∫ ω in A, X ω ∂μ)≤μ.real A*(∫ ω, X ω ∂μ) := by
  let q := μ.real A
  let a := ∫ ω in A, X ω ∂μ
  let b := ∫ ω in Aᶜ, X ω ∂μ
  have hq0 : 0≤q := measureReal_nonneg
  have hq1 : q≤1 := measureReal_le_one
  have hAInt := hX.indicator hA
  have hBInt := hX.indicator hA.compl
  have hLoInt := integral_mono_ae hAInt ((integrable_const c).indicator hA) (by
    filter_upwards [hLow] with ω hω
    by_cases h : ω∈A
    · simpa only [Set.indicator_of_mem h] using hω h
    · simp only [Set.indicator_of_notMem h,le_refl])
  have hHiInt := integral_mono_ae ((integrable_const c).indicator hA.compl) hBInt (by
    filter_upwards [hHigh] with ω hω
    by_cases h : ω∈A
    · simp only [Set.indicator_of_notMem (show ω∉Aᶜ from fun hc => hc h),le_refl]
    · simpa only [Set.indicator_of_mem (show ω∈Aᶜ from h)] using hω h)
  have ha : a≤q*c := by simpa only [a,q,integral_indicator hA,integral_indicator_const _ hA,setIntegral_const,smul_eq_mul] using hLoInt
  have hb : (1-q)*c≤b := by
    simpa only [b,q,integral_indicator hA.compl,integral_indicator_const _ hA.compl,setIntegral_const,probReal_compl_eq_one_sub hA,smul_eq_mul] using hHiInt
  have hMean : a+b=∫ ω, X ω ∂μ := by
    exact integral_add_compl hA hX
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hq1)
  have h2 := mul_le_mul_of_nonneg_left hb hq0
  change a≤q*(∫ ω, X ω ∂μ)
  rw [←hMean]
  nlinarith only [h1,h2]

/-- The complementary upper fraction carries at least its probability share. -/
theorem upper_split_integral_ge_probability_mul {X : Ω → ℝ} (hX : Integrable X μ)
    {A : Set Ω} (hA : MeasurableSet A) {c : ℝ}
    (hLow : ∀ᵐ ω ∂μ, ω∈A → X ω≤c) (hHigh : ∀ᵐ ω ∂μ, ω∉A → c≤X ω) :
    (1-μ.real A)*(∫ ω, X ω ∂μ)≤∫ ω in Aᶜ, X ω ∂μ := by
  have h := lower_split_integral_le_probability_mul μ hX hA hLow hHigh
  have hMean := integral_add_compl hA hX
  linarith only [h,hMean]

end FreeOrder.Upper.Ranks

open MeasureTheory Set Filter
open scoped Classical
namespace FreeOrder.Model

/-- Strict lexicographic comparison of value/tag pairs. -/
def taggedAbove (t z : ℝ × ℝ) : Prop := t.1<z.1 ∨ (t.1=z.1 ∧ t.2<z.2)

noncomputable def retainAboveTag (t z : ℝ × ℝ) : ℝ := if taggedAbove t z then z.1 else 0

lemma measurableSet_taggedAbove : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | taggedAbove p.1 p.2} :=
  (measurableSet_lt (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)).union
    ((measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)))

lemma measurable_retainAboveTag : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => retainAboveTag p.1 p.2) :=
  (measurable_fst.comp measurable_snd).ite measurableSet_taggedAbove measurable_const

lemma measurable_retainAboveTag_fixed (t : ℝ × ℝ) : Measurable (retainAboveTag t) :=
  measurable_retainAboveTag.comp (measurable_const.prodMk measurable_id)

lemma retainAboveTag_nonneg (t z : ℝ × ℝ) (hz : 0≤z.1) : 0≤retainAboveTag t z := by
  unfold retainAboveTag
  split_ifs <;> linarith only [hz]

lemma retainAboveTag_le_value (t z : ℝ × ℝ) (hz : 0≤z.1) : retainAboveTag t z≤z.1 := by
  unfold retainAboveTag
  split_ifs <;> linarith only [hz]

lemma retainAboveTag_zero (t : ℝ × ℝ) (a : ℝ) : retainAboveTag t (0,a)=0 := by
  unfold retainAboveTag
  split_ifs <;> rfl

namespace Instance
variable {n : ℕ}

noncomputable def taggedValuesLaw (P : Instance n) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun i => (P.law i).prod uniformClock)

instance taggedValuesLaw_probability (P : Instance n) : IsProbabilityMeasure P.taggedValuesLaw := by
  unfold taggedValuesLaw
  infer_instance

noncomputable def retainedAtTag (P : Instance n) (t : ℝ × ℝ) : Instance n where
  law i := ((P.law i).prod uniformClock).map (retainAboveTag t)
  probability i := Measure.isProbabilityMeasure_map (measurable_retainAboveTag_fixed t).aemeasurable
  nonnegative i := by
    apply (ae_map_iff (measurable_retainAboveTag_fixed t).aemeasurable measurableSet_Ici).mpr
    exact ((measurePreserving_fst (μ:=P.law i) (ν:=uniformClock)).quasiMeasurePreserving.ae (P.nonnegative i)).mono
      (fun z hz => retainAboveTag_nonneg t z hz)

lemma taggedValues_projection_measurePreserving (P : Instance n) :
    MeasurePreserving (fun z : Fin n → ℝ × ℝ => fun i => (z i).1) P.taggedValuesLaw P.valuesLaw := by
  have h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) P.law (fun _ => uniformClock)
  exact measurePreserving_fst.comp h

lemma taggedRetainedValues_measurePreserving (P : Instance n) (t : ℝ × ℝ) :
    MeasurePreserving (fun z : Fin n → ℝ × ℝ => fun i => retainAboveTag t (z i))
      P.taggedValuesLaw (P.retainedAtTag t).valuesLaw := by
  refine ⟨measurable_pi_lambda _ (fun i => (measurable_retainAboveTag_fixed t).comp (measurable_pi_apply i)),?_⟩
  exact Measure.pi_map_pi (fun _ => (measurable_retainAboveTag_fixed t).aemeasurable)

lemma maximum_retainedAtTag_le (t : ℝ × ℝ) (z : Fin n → ℝ × ℝ) :
    maximum (fun i => retainAboveTag t (z i))≤maximum (fun i => (z i).1) := by
  apply maximum_le _ (maximum_nonnegative _)
  intro i
  unfold retainAboveTag
  split_ifs
  · exact le_maximum (fun j : Fin n => (z j).1) i
  · exact maximum_nonnegative _

lemma retainedAtTag_integrable_maximum (P : Instance n)
    (hP : Integrable maximum P.valuesLaw) (t : ℝ × ℝ) :
    Integrable maximum (P.retainedAtTag t).valuesLaw := by
  apply ((P.taggedRetainedValues_measurePreserving t).integrable_comp measurable_maximum.aestronglyMeasurable).mp
  have hOriginal := P.taggedValues_projection_measurePreserving.integrable_comp_of_integrable hP
  apply hOriginal.mono' (measurable_maximum.comp (P.taggedRetainedValues_measurePreserving t).measurable).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    change ‖maximum (fun i => retainAboveTag t (z i))‖≤maximum (fun i => (z i).1)
    rw [Real.norm_eq_abs,abs_of_nonneg (maximum_nonnegative _)]
    exact maximum_retainedAtTag_le t z

lemma retainedAtTag_expectedMaximum_le (P : Instance n)
    (hP : Integrable maximum P.valuesLaw) (t : ℝ × ℝ) : (P.retainedAtTag t).expectedMaximum≤P.expectedMaximum := by
  have hRet := P.taggedRetainedValues_measurePreserving t
  have hOrig := P.taggedValues_projection_measurePreserving
  have hRetMap := integral_map (μ:=P.taggedValuesLaw) hRet.measurable.aemeasurable measurable_maximum.aestronglyMeasurable
  have hOrigMap := integral_map (μ:=P.taggedValuesLaw) hOrig.measurable.aemeasurable measurable_maximum.aestronglyMeasurable
  rw [hRet.map_eq] at hRetMap
  rw [hOrig.map_eq] at hOrigMap
  change (∫ x, maximum x ∂(P.retainedAtTag t).valuesLaw)≤∫ x, maximum x ∂P.valuesLaw
  rw [hRetMap,hOrigMap]
  exact integral_mono (hRet.integrable_comp_of_integrable (P.retainedAtTag_integrable_maximum hP t))
    (hOrig.integrable_comp_of_integrable hP) (maximum_retainedAtTag_le t)

end Instance
end FreeOrder.Model

open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace FreeOrder.Model.Instance
variable {n : ℕ}

noncomputable def taggedExceedanceProbability (P : Instance n) (t : ℝ × ℝ) (i : Fin n) : ℝ :=
  ((P.law i).prod uniformClock).real {z | taggedAbove t z}

noncomputable def taggedVoidProbability (P : Instance n) (t : ℝ × ℝ) : ℝ :=
  ∏ i : Fin n, (1-P.taggedExceedanceProbability t i)

lemma taggedExceedanceProbability_mem_unit (P : Instance n) (t : ℝ × ℝ) (i : Fin n) :
    P.taggedExceedanceProbability t i∈Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩

lemma taggedVoidProbability_mem_unit (P : Instance n) (t : ℝ × ℝ) :
    P.taggedVoidProbability t∈Icc (0:ℝ) 1 := by
  refine ⟨Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (P.taggedExceedanceProbability_mem_unit t i).2),?_⟩
  exact Finset.prod_le_one (fun i _ => sub_nonneg.mpr (P.taggedExceedanceProbability_mem_unit t i).2)
    (fun i _ => sub_le_self 1 (P.taggedExceedanceProbability_mem_unit t i).1)

lemma retainedAtTag_positiveCount_le_exceedances (P : Instance n) (t : ℝ × ℝ) :
    (P.retainedAtTag t).positiveCount≤∑ i, P.taggedExceedanceProbability t i := by
  unfold positiveCount tailCount
  apply Finset.sum_le_sum
  intro i _
  change (((P.law i).prod uniformClock).map (retainAboveTag t)).real (Ioi 0)≤_
  rw [map_measureReal_apply (measurable_retainAboveTag_fixed t) measurableSet_Ioi]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  by_contra hNot
  change ¬taggedAbove t z at hNot
  simp only [Set.mem_preimage,Set.mem_Ioi,retainAboveTag,if_neg hNot] at hz
  exact (lt_irrefl (0:ℝ)) hz

/-- Fixed-cutoff logarithmic comparison for positive retained values. -/
theorem retainedAtTag_positiveCount_le_neg_log (P : Instance n) (t : ℝ × ℝ)
    (hQ : 0<P.taggedVoidProbability t) :
    (P.retainedAtTag t).positiveCount≤-Real.log (P.taggedVoidProbability t) := by
  have hExp : P.taggedVoidProbability t≤Real.exp (-(∑ i, P.taggedExceedanceProbability t i)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod
      (fun i _ => sub_nonneg.mpr (P.taggedExceedanceProbability_mem_unit t i).2)
      (fun i _ => by linarith only [Real.add_one_le_exp (-P.taggedExceedanceProbability t i)])
  have hLog := (Real.log_le_iff_le_exp hQ).mpr hExp
  have hRet := P.retainedAtTag_positiveCount_le_exceedances t
  linarith only [hLog,hRet]

lemma retainedAtTag_positiveCount_le_two_log (P : Instance n) (t : ℝ × ℝ) {m : ℕ} (hm : 1≤m)
    (hQ : 1/(m:ℝ)^2≤P.taggedVoidProbability t) :
    (P.retainedAtTag t).positiveCount≤2*Real.log (m:ℝ) := by
  have hmR : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hSmall : (0:ℝ)<1/(m:ℝ)^2 := by positivity
  have hLog := Real.log_le_log hSmall hQ
  rw [one_div,Real.log_inv,Real.log_pow] at hLog
  norm_num only [Nat.cast_ofNat] at hLog
  exact (P.retainedAtTag_positiveCount_le_neg_log t (hSmall.trans_le hQ)).trans (by linarith only [hLog])

end FreeOrder.Model.Instance

open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace FreeOrder.Model.Instance
variable {n : ℕ}

def taggedVoidEvent (t : ℝ × ℝ) : Set (Fin n → ℝ × ℝ) := {z | ∀ i, ¬taggedAbove t (z i)}

lemma measurableSet_taggedAbove_fixed (t : ℝ × ℝ) : MeasurableSet {z : ℝ × ℝ | taggedAbove t z} :=
  measurableSet_taggedAbove.preimage (measurable_const.prodMk measurable_id)

lemma measurableSet_taggedVoidEvent (t : ℝ × ℝ) : MeasurableSet (taggedVoidEvent (n:=n) t) := by
  convert MeasurableSet.iInter (fun i : Fin n => (measurableSet_taggedAbove_fixed t).compl.preimage (measurable_pi_apply i)) using 1
  ext z
  simp only [taggedVoidEvent,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_preimage,Set.mem_compl_iff]

lemma taggedVoidEvent_probability (P : Instance n) (t : ℝ × ℝ) :
    P.taggedValuesLaw.real (taggedVoidEvent t)=P.taggedVoidProbability t := by
  have hSet : taggedVoidEvent (n:=n) t=Set.univ.pi (fun _ : Fin n => {z : ℝ × ℝ | ¬taggedAbove t z}) := by
    ext z
    simp only [taggedVoidEvent,Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,forall_true_left]
  change (P.taggedValuesLaw (taggedVoidEvent t)).toReal=_
  rw [hSet,taggedValuesLaw,Measure.pi_pi,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact probReal_compl_eq_one_sub (μ:=(P.law i).prod uniformClock) (measurableSet_taggedAbove_fixed t)

lemma maximum_retainedAtTag_eq (t : ℝ × ℝ) (z : Fin n → ℝ × ℝ) :
    maximum (fun i => retainAboveTag t (z i))=if z∈taggedVoidEvent t then 0 else maximum (fun i => (z i).1) := by
  by_cases hVoid : z∈taggedVoidEvent t
  · rw [if_pos hVoid]
    apply le_antisymm _ (maximum_nonnegative _)
    apply maximum_le _ le_rfl
    intro i
    exact (if_neg (hVoid i)).le
  · rw [if_neg hVoid]
    obtain ⟨j,hj⟩ : ∃ j, taggedAbove t (z j) := by
      simpa only [taggedVoidEvent,Set.mem_setOf_eq,not_forall,not_not] using hVoid
    apply le_antisymm (maximum_retainedAtTag_le t z)
    apply maximum_le _ (maximum_nonnegative _)
    intro i
    by_cases hi : taggedAbove t (z i)
    · have h := le_maximum (fun k => retainAboveTag t (z k)) i
      rwa [retainAboveTag,if_pos hi] at h
    · have hiLe : (z i).1≤t.1 := le_of_not_gt (fun h => hi (Or.inl h))
      have hjLe : t.1≤(z j).1 := hj.elim le_of_lt (fun h => h.1.le)
      calc
        (z i).1≤t.1 := hiLe
        _≤(z j).1 := hjLe
        _=retainAboveTag t (z j) := (if_pos hj).symm
        _≤maximum (fun k => retainAboveTag t (z k)) := le_maximum (fun k : Fin n => retainAboveTag t (z k)) j

/-- The numerical lower-fraction mean estimate, valid for every fixed cutoff
and the empty family as well as arbitrary numerical atoms. -/
theorem retainedAtTag_expectedMaximum_lower (P : Instance n)
    (hP : Integrable maximum P.valuesLaw) (t : ℝ × ℝ) :
    (1-P.taggedVoidProbability t)*P.expectedMaximum≤(P.retainedAtTag t).expectedMaximum := by
  let Z : (Fin n → ℝ × ℝ) → ℝ := fun z => maximum (fun i => (z i).1)
  let μ := P.taggedValuesLaw
  have hOrig := P.taggedValues_projection_measurePreserving
  have hZI : Integrable Z μ := hOrig.integrable_comp_of_integrable hP
  have hD := measurableSet_taggedVoidEvent (n:=n) t
  have hLow : ∀ z∈taggedVoidEvent (n:=n) t, Z z≤max 0 t.1 := by
    intro z hz
    apply maximum_le _ (le_max_left _ _)
    intro i
    exact (le_of_not_gt (fun h => hz i (Or.inl h))).trans (le_max_right _ _)
  have hHigh : ∀ z∉taggedVoidEvent (n:=n) t, max 0 t.1≤Z z := by
    intro z hz
    obtain ⟨j,hj⟩ : ∃ j, taggedAbove t (z j) := by
      simpa only [taggedVoidEvent,Set.mem_setOf_eq,not_forall,not_not] using hz
    apply max_le (maximum_nonnegative _)
    exact (hj.elim le_of_lt (fun h => h.1.le)).trans (le_maximum (fun i => (z i).1) j)
  have hSplit := FreeOrder.Upper.Ranks.upper_split_integral_ge_probability_mul μ hZI hD
    (Eventually.of_forall hLow) (Eventually.of_forall hHigh)
  have hOriginalMean : (∫ z, Z z ∂μ)=P.expectedMaximum := by
    have h := integral_map (μ:=μ) hOrig.measurable.aemeasurable measurable_maximum.aestronglyMeasurable
    rw [hOrig.map_eq] at h
    exact h.symm
  have hRet := P.taggedRetainedValues_measurePreserving t
  have hRetainedMean : (P.retainedAtTag t).expectedMaximum=∫ z in (taggedVoidEvent t)ᶜ, Z z ∂μ := by
    have h := integral_map (μ:=μ) hRet.measurable.aemeasurable measurable_maximum.aestronglyMeasurable
    rw [hRet.map_eq] at h
    change (∫ x, maximum x ∂(P.retainedAtTag t).valuesLaw)=_
    rw [h]
    have hEq : (fun z => maximum (fun i => retainAboveTag t (z i)))=(taggedVoidEvent t)ᶜ.indicator Z := by
      funext z
      rw [maximum_retainedAtTag_eq]
      by_cases hz : z∈taggedVoidEvent t <;> simp only [hz,if_true,if_false,Set.indicator_apply,Set.mem_compl_iff,not_true_eq_false,not_false_eq_true,Z]
    rw [hEq,integral_indicator hD.compl]
  rw [P.taggedVoidEvent_probability t,hOriginalMean] at hSplit
  rwa [hRetainedMean]

end FreeOrder.Model.Instance

open MeasureTheory Set Filter
open scoped Classical
namespace FreeOrder.Model
open FreeOrder.Upper.Ranks
variable {n : ℕ}

lemma taggedAbove_iff_lex_lt (t z : ℝ × ℝ) :
    taggedAbove t z ↔ (toLex t : TaggedValue)<toLex z := by
  rw [Prod.Lex.lt_iff]
  rfl

lemma outerOfferIndices_nonempty (hn : 0<n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0,hn⟩,Finset.mem_univ _⟩

noncomputable def outerTaggedMaximum (hn : 0<n) (z : Fin n → ℝ × ℝ) : TaggedValue :=
  Finset.univ.sup' (outerOfferIndices_nonempty hn) (fun i => toLex (z i))

lemma measurable_outerTaggedMaximum (hn : 0<n) : Measurable (outerTaggedMaximum hn) := by
  have h := Finset.measurable_sup' (outerOfferIndices_nonempty hn)
    (fun i _ => measurable_toTaggedValue.comp (measurable_pi_apply i))
  convert h using 1
  funext z
  simp only [outerTaggedMaximum,Finset.sup'_apply,Function.comp_def]

namespace Instance

noncomputable def outerTaggedMaximumLaw (P : Instance n) (hn : 0<n) : Measure TaggedValue :=
  P.taggedValuesLaw.map (outerTaggedMaximum hn)

instance outerTaggedMaximumLaw_probability (P : Instance n) (hn : 0<n) : IsProbabilityMeasure (P.outerTaggedMaximumLaw hn) :=
  Measure.isProbabilityMeasure_map (measurable_outerTaggedMaximum hn).aemeasurable

lemma outerTaggedMaximum_tag_mem_open_unit (P : Instance n) (hn : 0<n) :
    ∀ᵐ z ∂P.outerTaggedMaximumLaw hn, (ofLex z).2∈Ioo (0:ℝ) 1 := by
  have hTagMeas : Measurable (fun z : TaggedValue => (ofLex z).2) := measurable_snd.comp measurable_ofTaggedValue
  apply (ae_map_iff (measurable_outerTaggedMaximum hn).aemeasurable (measurableSet_Ioo.preimage hTagMeas)).mpr
  have hAll : ∀ᵐ z ∂P.taggedValuesLaw, ∀ i : Fin n, (z i).2∈Ioo (0:ℝ) 1 :=
    ae_all_iff.mpr fun i => ((measurePreserving_snd (μ:=P.law i) (ν:=uniformClock)).comp
      (measurePreserving_eval (fun j : Fin n => (P.law j).prod uniformClock) i)).quasiMeasurePreserving.ae
        FreeOrder.Upper.Ranks.uniformClock_mem_open_unit
  filter_upwards [hAll] with z hz
  obtain ⟨i,_,hEq⟩ := Finset.exists_mem_eq_sup' (outerOfferIndices_nonempty hn) (fun j => (toLex (z j) : TaggedValue))
  change (ofLex (Finset.univ.sup' (outerOfferIndices_nonempty hn) (fun j => (toLex (z j) : TaggedValue)))).2∈Ioo (0:ℝ) 1
  rw [hEq]
  exact hz i

/-- The product CDF G in the cutoff proof is the actual tagged-maximum CDF. -/
lemma outerTaggedMaximum_cdf_eq_void (P : Instance n) (hn : 0<n) (t : TaggedValue) :
    orderCDF (P.outerTaggedMaximumLaw hn) t=P.taggedVoidProbability (ofLex t) := by
  have hIic : MeasurableSet (Iic t) := measurableSet_taggedValue_le.preimage (measurable_id.prodMk measurable_const)
  have hMap := map_measureReal_apply (μ:=P.taggedValuesLaw) (measurable_outerTaggedMaximum hn) hIic
  change (P.taggedValuesLaw.map (outerTaggedMaximum hn)).real (Iic t)=_
  rw [hMap]
  have hSet : outerTaggedMaximum hn ⁻¹' Iic t=taggedVoidEvent (ofLex t) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_Iic,outerTaggedMaximum,Finset.sup'_le_iff,Finset.mem_univ,forall_true_left,
      taggedVoidEvent,Set.mem_setOf_eq]
    apply forall_congr'
    intro i
    rw [taggedAbove_iff_lex_lt]
    change (toLex (z i) : TaggedValue)≤t ↔ ¬t<toLex (z i)
    exact not_lt.symm
  rw [hSet,P.taggedVoidEvent_probability]

end Instance
end FreeOrder.Model

open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace FreeOrder.Model.Instance
open FreeOrder.Upper.Ranks
variable {n : ℕ}

lemma taggedFailureProbability_affine (P : Instance n) (i : Fin n) (x u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    1-P.taggedExceedanceProbability (x,u) i=(P.law i).real (Iio x)+u*(P.law i).real {x} := by
  let μ := (P.law i).prod uniformClock
  have hCompl : 1-P.taggedExceedanceProbability (x,u) i=μ.real {z | ¬taggedAbove (x,u) z} := by
    simpa only [μ,taggedExceedanceProbability,Set.compl_setOf] using
      (probReal_compl_eq_one_sub (μ:=μ) (measurableSet_taggedAbove_fixed (x,u))).symm
  have hSet : {z : ℝ × ℝ | ¬taggedAbove (x,u) z}=(Iio x×ˢSet.univ)∪({x}×ˢIic u) := by
    ext z
    change ¬taggedAbove (x,u) z ↔ _
    rw [taggedAbove_iff_lex_lt,not_lt,Prod.Lex.le_iff]
    simp only [Set.mem_union,Set.mem_prod,Set.mem_Iio,Set.mem_univ,and_true,Set.mem_singleton_iff,Set.mem_Iic]
    rfl
  have hDisj : Disjoint (Iio x×ˢ(Set.univ : Set ℝ)) ({x}×ˢIic u) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨hz,_⟩ ⟨he,_⟩
    exact (ne_of_lt hz) (Set.mem_singleton_iff.mp he)
  have hU : uniformClock.real (Iic u)=u := by
    rw [uniformClock_lowerCDF,min_eq_left hu.2,max_eq_left hu.1]
  rw [hCompl,hSet,measureReal_union hDisj ((measurableSet_singleton x).prod measurableSet_Iic)]
  have hRect : μ.real (Iio x×ˢ(Set.univ : Set ℝ))+μ.real ({x}×ˢIic u)=
      (P.law i).real (Iio x)+(P.law i).real {x}*uniformClock.real (Iic u) := by
    simp only [μ,Measure.real,Measure.prod_prod,ENNReal.toReal_mul,measure_univ,mul_one]
  rw [hRect,hU]
  ring

lemma outerTaggedMaximum_cdf_affine (P : Instance n) (hn : 0<n) (x u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    orderCDF (P.outerTaggedMaximumLaw hn) (toLex (x,u))=
      ∏ i : Fin n, ((P.law i).real (Iio x)+u*(P.law i).real {x}) := by
  rw [P.outerTaggedMaximum_cdf_eq_void hn]
  unfold taggedVoidProbability
  exact Finset.prod_congr rfl fun i _ => P.taggedFailureProbability_affine i x u hu

lemma outerTaggedMaximum_cdf_vertical_continuous (P : Instance n) (hn : 0<n) (x : ℝ) :
    ContinuousOn (fun u : ℝ => orderCDF (P.outerTaggedMaximumLaw hn) (toLex (x,u))) (Icc (0:ℝ) 1) := by
  have hPoly : Continuous (fun u : ℝ => ∏ i : Fin n, ((P.law i).real (Iio x)+u*(P.law i).real {x})) :=
    continuous_finsetProd Finset.univ (fun i _ => continuous_const.add (continuous_id.mul_const _))
  exact hPoly.continuousOn.congr (fun u hu => P.outerTaggedMaximum_cdf_affine hn x u hu)

/-- The actual complete offer/tag vector has a uniform tagged-maximum CDF score.
The score is analytical; the cutoff algorithm itself uses only observed tags/values. -/
theorem outerTaggedMaximum_score_measurePreserving (P : Instance n) (hn : 0<n) :
    MeasurePreserving (fun z : Fin n → ℝ × ℝ => P.taggedVoidProbability (ofLex (outerTaggedMaximum hn z)))
      P.taggedValuesLaw uniformClock := by
  have hUniform := tagged_orderCDF_uniform (P.outerTaggedMaximumLaw hn)
    (P.outerTaggedMaximum_tag_mem_open_unit hn) (P.outerTaggedMaximum_cdf_vertical_continuous hn)
  have hMax : MeasurePreserving (outerTaggedMaximum hn) P.taggedValuesLaw (P.outerTaggedMaximumLaw hn) :=
    ⟨measurable_outerTaggedMaximum hn,rfl⟩
  have hEq : (fun z : Fin n → ℝ × ℝ => orderCDF (P.outerTaggedMaximumLaw hn) (outerTaggedMaximum hn z))=
      (fun z => P.taggedVoidProbability (ofLex (outerTaggedMaximum hn z))) :=
    funext (fun z => P.outerTaggedMaximum_cdf_eq_void hn (outerTaggedMaximum hn z))
  rw [←hEq]
  simpa only [Function.comp_def] using hUniform.comp hMax

end FreeOrder.Model.Instance

open MeasureTheory Set Filter
open scoped Classical
namespace FreeOrder.Model
variable {n : ℕ}

noncomputable def retainedTaggedVector (t : ℝ × ℝ) (z : Fin n → ℝ × ℝ) : Fin n → ℝ :=
  fun i => retainAboveTag t (z i)

lemma measurable_retainedTaggedVector : Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) => retainedTaggedVector p.1 p.2) :=
  measurable_pi_lambda _ (fun i => measurable_retainAboveTag.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

noncomputable def retainedMaximumAtTag (t : ℝ × ℝ) (z : Fin n → ℝ × ℝ) : ℝ :=
  Instance.maximum (retainedTaggedVector t z)

lemma measurable_retainedMaximumAtTag : Measurable (fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) => retainedMaximumAtTag p.1 p.2) :=
  Instance.measurable_maximum.comp measurable_retainedTaggedVector

end FreeOrder.Model

open MeasureTheory Set Filter
open scoped Classical
namespace FreeOrder.Model.Instance
variable {n : ℕ}

lemma retainedAtTag_expectedMaximum_eq_integral (P : Instance n) (t : ℝ × ℝ) :
    (P.retainedAtTag t).expectedMaximum=∫ z, retainedMaximumAtTag t z ∂P.taggedValuesLaw := by
  have hRet := P.taggedRetainedValues_measurePreserving t
  have hMap := integral_map (μ:=P.taggedValuesLaw) hRet.measurable.aemeasurable measurable_maximum.aestronglyMeasurable
  rw [hRet.map_eq] at hMap
  exact hMap

lemma measurable_retainedAtTag_expectedMaximum (P : Instance n) :
    Measurable (fun t : ℝ × ℝ => (P.retainedAtTag t).expectedMaximum) := by
  have hEq : (fun t : ℝ × ℝ => (P.retainedAtTag t).expectedMaximum)=
      (fun t => ∫ z, retainedMaximumAtTag t z ∂P.taggedValuesLaw) :=
    funext (fun t => P.retainedAtTag_expectedMaximum_eq_integral t)
  rw [hEq]
  exact ((measurable_retainedMaximumAtTag (n:=n)).stronglyMeasurable.integral_prod_right' (ν:=P.taggedValuesLaw)).measurable

lemma integrable_retainedAtTag_expectedMaximum (P : Instance n)
    (hP : Integrable maximum P.valuesLaw)
    {D : Type*} [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
    {T : D → ℝ × ℝ} (hT : Measurable T) :
    Integrable (fun d => (P.retainedAtTag (T d)).expectedMaximum) μ := by
  apply Integrable.of_bound ((P.measurable_retainedAtTag_expectedMaximum.comp hT).aestronglyMeasurable) P.expectedMaximum
  exact Eventually.of_forall fun d => by
    change ‖(P.retainedAtTag (T d)).expectedMaximum‖≤P.expectedMaximum
    rw [Real.norm_eq_abs,abs_of_nonneg (P.retainedAtTag _).expectedMaximum_nonnegative]
    exact P.retainedAtTag_expectedMaximum_le hP _

end FreeOrder.Model.Instance

open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Model.Instance
variable {n : ℕ}

lemma measurable_retainedAtTag_positiveCount (P : Instance n) :
    Measurable (fun t : ℝ × ℝ => (P.retainedAtTag t).positiveCount) := by
  have hEach (i : Fin n) : Measurable (fun t : ℝ × ℝ => ((P.retainedAtTag t).law i).real (Ioi 0)) := by
    let μ := (P.law i).prod uniformClock
    have hF : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => if 0<retainAboveTag p.1 p.2 then (1:ℝ) else 0) :=
      measurable_const.ite (measurableSet_lt measurable_const measurable_retainAboveTag) measurable_const
    have hEq : (fun t : ℝ × ℝ => ((P.retainedAtTag t).law i).real (Ioi 0))=
        (fun t => ∫ z, (if 0<retainAboveTag t z then (1:ℝ) else 0) ∂μ) := by
      funext t
      change (μ.map (retainAboveTag t)).real (Ioi 0)=_
      rw [map_measureReal_apply (measurable_retainAboveTag_fixed t) measurableSet_Ioi]
      change μ.real {z : ℝ × ℝ | 0<retainAboveTag t z}=_
      have hA : MeasurableSet {z : ℝ × ℝ | 0<retainAboveTag t z} :=
        measurableSet_lt measurable_const (measurable_retainAboveTag_fixed t)
      have hI := integral_indicator_const (μ:=μ) (1:ℝ) hA
      simpa only [Set.indicator_apply,Set.mem_setOf_eq,smul_eq_mul,mul_one] using hI.symm
    rw [hEq]
    exact (hF.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  exact Finset.measurable_sum Finset.univ fun i _ => hEach i

end FreeOrder.Model.Instance
