import FreeOrder.Upper.BottomCutoff
import FreeOrder.Upper.CalibrationGuarantee
import Mathlib.Algebra.Order.Floor.Semiring

/-! Scale selection from one independent block. A uniform tag on each
round maximum breaks numerical ties. A second-moment bound suffices for
the required failure probability when the block contains k full rounds. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Ranks
open scoped Classical
namespace FreeOrder.Upper.Bottom

variable {n k : ℕ}
abbrev ScaleData (n k : ℕ) := Reservoir n k × (Fin k → ℝ)

def scaleLaw (P : Instance n) (k : ℕ) := (P.reservoirLaw k).prod (Sample.clocksLaw k)

instance scaleLaw_probability (P : Instance n) (k : ℕ) : IsProbabilityMeasure (scaleLaw P k) := by
  unfold scaleLaw
  infer_instance

def maximumLaw (P : Instance n) := P.valuesLaw.map Instance.maximum

instance maximumLaw_probability (P : Instance n) : IsProbabilityMeasure (maximumLaw P) :=
  Measure.isProbabilityMeasure_map Instance.measurable_maximum.aemeasurable

def scaleSample (z : ScaleData n k) (j : Fin k) : TaggedValue :=
  toLex (Instance.maximum (fun i => z.1 i j), z.2 j)

lemma scaleSample_preserves (P : Instance n) (k : ℕ) :
    MeasurePreserving scaleSample (scaleLaw P k) (validationLaw (maximumLaw P) k) := by
  let F := fun z : Values n × ℝ => toLex (Instance.maximum z.1,z.2)
  have hm : MeasurePreserving Instance.maximum P.valuesLaw (maximumLaw P) :=
    ⟨Instance.measurable_maximum,rfl⟩
  have ht : MeasurePreserving toLex ((maximumLaw P).prod Sample.uniformClock)
      (independentTaggedLaw (maximumLaw P)) := ⟨measurable_toTaggedValue,rfl⟩
  have hF : MeasurePreserving F (P.valuesLaw.prod Sample.uniformClock)
      (independentTaggedLaw (maximumLaw P)) :=
    ht.comp (hm.prod (MeasurePreserving.id Sample.uniformClock))
  have hp := (measurePreserving_arrowProdEquivProdArrow (Values n) ℝ (Fin k)
    (fun _ => P.valuesLaw) (fun _ => Sample.uniformClock)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow (Values n) ℝ (Fin k))
  have hrows := (outerTrainingRows_measurePreserving P k).prod
    (MeasurePreserving.id (Sample.clocksLaw k))
  have hπ := measurePreserving_pi (fun _ : Fin k => P.valuesLaw.prod Sample.uniformClock)
    (fun _ => independentTaggedLaw (maximumLaw P)) (f:=fun _ => F) (fun _ => hF)
  exact hπ.comp (hp.comp hrows)

def scaleIndex (k : ℕ) := ⌈(k:ℝ)*(998/1000)⌉₊

lemma scaleIndex_range (hk : 1 ≤ k) : 0 < scaleIndex k ∧ scaleIndex k ≤ k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold scaleIndex
  exact ⟨Nat.ceil_pos.mpr (by positivity), Nat.ceil_le.mpr (by linarith)⟩

def scalePair (hk : 1 ≤ k) (z : ScaleData n k) :=
  selectedPair k (scaleIndex k) (scaleIndex_range hk).1 (scaleIndex_range hk).2 (scaleSample z)

def scale (hk : 1 ≤ k) (z : ScaleData n k) := (ofLex (scalePair hk z)).1

lemma scale_nonneg (hk : 1 ≤ k) (z : ScaleData n k) : 0 ≤ scale hk z := by
  have hi := scaleIndex_range hk
  obtain ⟨j,hj⟩ := sampleOrderStatistic_attained (k+1-scaleIndex k) (by omega)
    (by simpa using (show k+1-scaleIndex k ≤ k by omega)) (scaleSample z)
  unfold scale scalePair selectedPair
  rw [hj]
  exact Instance.maximum_nonnegative _

lemma measurable_scale (hk : 1 ≤ k) : Measurable (scale (n:=n) hk) := by
  have hi := scaleIndex_range hk
  have hs : Measurable (scaleSample (n:=n) (k:=k)) := by
    apply measurable_pi_lambda
    intro j
    exact measurable_toTaggedValue.comp ((Instance.measurable_maximum.comp
      (measurable_pi_lambda _ fun i => (measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp measurable_fst))).prodMk ((measurable_pi_apply j).comp measurable_snd))
  exact measurable_taggedNumeric.comp ((measurable_sampleOrderStatistic (ι:=Fin k)
    (k+1-scaleIndex k) (by omega) (by simpa using (show k+1-scaleIndex k ≤ k by omega))).comp hs)

def scaleRank (P : Instance n) (hk : 1 ≤ k) (z : ScaleData n k) :=
  orderCDF (independentTaggedLaw (maximumLaw P)) (scalePair hk z)

lemma scaleRank_measurable (P : Instance n) (hk : 1 ≤ k) : Measurable (scaleRank P hk) :=
  (measurable_rank (maximumLaw P) k (scaleIndex k) (scaleIndex_range hk).1
    (scaleIndex_range hk).2).comp (scaleSample_preserves P k).measurable

lemma scaleRank_mse (P : Instance n) (hk : 1 ≤ k) :
    (∫ z, (scaleRank P hk z - 998/1000)^2 ∂scaleLaw P k) ≤ 2/(k:ℝ) := by
  let j := scaleIndex k
  obtain ⟨hj,hjk⟩ := scaleIndex_range hk
  let g := fun t : ℝ => (t-998/1000)^2
  have hg : Measurable g := by unfold g; fun_prop
  have hmp := scaleSample_preserves P k
  have hmap := integral_map (μ:=scaleLaw P k) hmp.measurable.aemeasurable
    (hg.comp (measurable_rank (maximumLaw P) k j hj hjk)).aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  have hu := uniformQuantile_calibration_moments k j hj hjk
    (show (998/1000:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) (Nat.le_ceil _)
    (Nat.ceil_lt_add_one (by positivity)).le
  exact (hmap.symm.trans (rank_integral_transport (maximumLaw P) k j hj hjk g hg)).trans_le hu.2

def reliableScale (P : Instance n) (t : ℝ) : Prop :=
  (maximumLaw P).real (Ioi t) ≤ 3/1000 ∧ 1/1000 ≤ (maximumLaw P).real (Ici t)

theorem scale_failure (P : Instance n) (hk : 1 ≤ k) :
    (scaleLaw P k).real {z | ¬ reliableScale P (scale hk z)} ≤ 2000000/k := by
  let S := {z | |scaleRank P hk z - 998/1000| ≤ 1/1000}
  have hm : MeasurableSet S := measurableSet_le
    (continuous_abs.measurable.comp ((scaleRank_measurable P hk).sub (measurable_const (a:=(998/1000:ℝ))))) measurable_const
  have hi : Integrable (fun z => (scaleRank P hk z - 998/1000)^2) (scaleLaw P k) := by
    apply Integrable.of_bound (((scaleRank_measurable P hk).sub measurable_const).pow_const
      (2:ℕ)).aestronglyMeasurable 1
    filter_upwards with z
    have hh : scaleRank P hk z ∈ Icc (0:ℝ) 1 := orderCDF_mem_unit _ _
    change ‖(scaleRank P hk z - 998/1000)^2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [mul_nonneg hh.1 (sub_nonneg.mpr hh.2),hh.1,hh.2]
  have hx := bad_rank_mass hm hi (by norm_num : (0:ℝ) ≤ 1/1000)
    (fun _ h => (not_le.mp h).le)
  have hsub : {z | ¬ reliableScale P (scale hk z)} ⊆ Sᶜ := by
    intro z hbad hz
    obtain ⟨hlo,hhi⟩ := abs_le.mp (show |scaleRank P hk z - 998/1000| ≤ 1/1000 from hz)
    have hs := tagged_sandwich (maximumLaw P) (scalePair hk z)
    change (maximumLaw P).real (Iio (scale hk z)) ≤ scaleRank P hk z ∧
      scaleRank P hk z ≤ (maximumLaw P).real (Iic (scale hk z)) at hs
    apply hbad
    unfold reliableScale
    rw [← compl_Iic,← compl_Iio,probReal_compl_eq_one_sub measurableSet_Iic,
      probReal_compl_eq_one_sub measurableSet_Iio]
    constructor <;> linarith only [hs.1,hs.2,hlo,hhi]
  refine (measureReal_mono hsub).trans ?_
  have h := hx.trans (scaleRank_mse P hk)
  rw [show (2000000:ℝ)/k = (2/k)/((1/1000:ℝ)^2) by ring]
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < (1/1000:ℝ)^2)).mpr h

end FreeOrder.Upper.Bottom
end
