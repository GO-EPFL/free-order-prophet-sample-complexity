import FreeOrder.Upper.BottomLift

/-! The bounded instance obtained at a reliable scale. All laws are
pushforwards of the actual marginals and the comparison is uniform in n. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model
open scoped Classical
namespace FreeOrder.Upper.Bottom

variable {n : ℕ} (P : Instance n) {B H : ℝ}

def normalize (H y : ℝ) := min y H / H

lemma measurable_normalize (H : ℝ) : Measurable (normalize H) :=
  (measurable_id.min measurable_const).div_const H

def normalized (hH : 0 < H) : Instance n where
  law i := (P.law i).map (normalize H)
  probability i := Measure.isProbabilityMeasure_map (measurable_normalize H).aemeasurable
  nonnegative i := by
    apply (ae_map_iff (measurable_normalize H).aemeasurable measurableSet_Ici).mpr
    filter_upwards [P.nonnegative i] with y hy
    exact div_nonneg (le_min hy hH.le) hH.le

lemma normalized_bounded (hH : 0 < H) (i : Fin n) :
    ∀ᵐ x ∂(normalized P hH).law i, x ≤ 1 := by
  apply (ae_map_iff (measurable_normalize H).aemeasurable measurableSet_Iic).mpr
  exact Filter.Eventually.of_forall fun x => (div_le_one hH).mpr (min_le_right _ _)

lemma normalized_preserves (hH : 0 < H) :
    MeasurePreserving (fun x : Values n => fun i => normalize H (x i)) P.valuesLaw
      (normalized P hH).valuesLaw :=
  measurePreserving_pi P.law (normalized P hH).law
    (f:=fun _ => normalize H) (fun _ => ⟨measurable_normalize _,rfl⟩)

lemma normalized_maximum (hH : 0 < H) (x : Values n) :
    Instance.maximum (fun i => normalize H (x i)) = normalize H (Instance.maximum x) := by
  apply le_antisymm
  · refine Instance.maximum_le _ (div_nonneg (le_min (Instance.maximum_nonnegative _) hH.le) hH.le) ?_
    exact fun i => div_le_div_of_nonneg_right (min_le_min (Instance.le_maximum x i) le_rfl) hH.le
  · obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup'
      (show (Finset.univ : Finset (Option (Fin n))).Nonempty from ⟨none,Finset.mem_univ _⟩)
      (fun j : Option (Fin n) => j.elim 0 x)
    change Instance.maximum x = _ at hj
    rw [hj]
    cases j with
    | none =>
      simpa [normalize,min_eq_left hH.le] using
        Instance.maximum_nonnegative (fun i => normalize H (x i))
    | some i => exact Instance.le_maximum (fun j => normalize H (x j)) i

theorem normalized_mean (hH : 0 < H) :
    (normalized P hH).expectedMaximum = capMean P H / H := by
  have hmp := normalized_preserves P hH
  have h := integral_map (μ:=P.valuesLaw) hmp.measurable.aemeasurable
    Instance.measurable_maximum.aestronglyMeasurable
  rw [hmp.map_eq] at h
  rw [Instance.expectedMaximum,h]
  simp_rw [normalized_maximum hH]
  exact integral_div _ _

theorem normalized_count (hH : 0 < H) :
    (normalized P hH).positiveCount = P.positiveCount := by
  unfold Instance.positiveCount Instance.tailCount
  apply Finset.sum_congr rfl
  intro i _
  change ((P.law i).map (normalize H) (Ioi 0)).toReal = _
  have h : normalize H ⁻¹' Ioi 0 = Ioi 0 := by
    ext y
    change 0 < min y H / H ↔ 0 < y
    rw [lt_div_iff₀ hH,zero_mul,lt_min_iff,and_iff_left hH]
  rw [Measure.map_apply (measurable_normalize _) measurableSet_Ioi,h]

theorem normalized_cap (h : reliableScale P B) (hH : 0 < H) (hBH : B < H) :
    (normalized P hH).valuesLaw.real {x | Instance.maximum x = 1} ≤ 3/1000 := by
  have hmp := normalized_preserves P hH
  rw [← hmp.map_eq, map_measureReal_apply hmp.measurable
    (measurableSet_eq_fun Instance.measurable_maximum measurable_const)]
  refine le_trans (measureReal_mono ?_) (reliable_strict P h)
  intro x hx
  change Instance.maximum (fun i => normalize H (x i)) = 1 at hx
  rw [normalized_maximum hH,normalize,div_eq_iff hH.ne',one_mul] at hx
  exact hBH.trans_le (hx.symm.trans_le (min_le_left _ _))

theorem capMean_bounds (hP : Integrable Instance.maximum P.valuesLaw)
    (h : reliableScale P B) (hb : 0 < B) (hH : H = 1000*B) :
    B/1000 ≤ capMean P H ∧ capMean P H ≤ B + H*(3/1000) := by
  have h0 : 0 < H := by rw [hH]; positivity
  have hBH : B ≤ H := by linarith
  have hcap : Integrable (fun x : Values n => min (Instance.maximum x) H) P.valuesLaw :=
    hP.inf (integrable_const _)
  have hlow := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => le_min (Instance.maximum_nonnegative x) h0.le)) hcap B
  simp only [le_min_iff,hBH,and_true] at hlow
  have hhi := reliable_strict P h
  let A := {x : Values n | B < Instance.maximum x}
  have hm : MeasurableSet A := measurableSet_lt measurable_const Instance.measurable_maximum
  have hupper := integral_mono hcap
    ((integrable_const B).add ((integrable_const H).indicator hm)) (fun x => by
      change min (Instance.maximum x) H ≤ B + A.indicator (fun _ => H) x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        exact (min_le_right _ _).trans (le_add_of_nonneg_left hb.le)
      rw [indicator_of_notMem hx,add_zero]
      exact (min_le_left _ _).trans (not_lt.mp hx))
  simp only [Pi.add_apply] at hupper
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hm),
      integral_const,probReal_univ,one_smul,integral_indicator_const _ hm,smul_eq_mul] at hupper
  have hule : P.valuesLaw.real A * H ≤ (3/1000)*H := mul_le_mul_of_nonneg_right hhi h0.le
  unfold capMean
  exact ⟨by linarith only [hlow,mul_le_mul_of_nonneg_left (reliable_weak P h) hb.le],
    by linarith only [hupper,hule]⟩

theorem normalize_at_reliable_scale (hP : Integrable Instance.maximum P.valuesLaw)
    (h : reliableScale P B) (hb : 0 < B) :
    let H := 1000*B
    let hH : 0 < H := by unfold H; positivity
    let Z := normalized P hH
    (∀ i, ∀ᵐ t ∂Z.law i, t ≤ 1) ∧
    Z.positiveCount = P.positiveCount ∧
    1/1000000 ≤ Z.expectedMaximum ∧ Z.expectedMaximum ≤ 4/1000 ∧
    Z.valuesLaw.real {x | Instance.maximum x = 1} ≤ 3/1000 ∧
    H ≤ 1000000*P.expectedMaximum ∧
    997/1000 * (∑ i, excess P i H) ≤ P.expectedMaximum ∧
    P.expectedMaximum ≤ H * Z.expectedMaximum + ∑ i, excess P i H := by
  intro H hH Z
  obtain ⟨hl,hu⟩ := capMean_bounds P hP h hb (show H = 1000*B from rfl)
  have hBH : B < H := by unfold H; linarith
  have hmean : Z.expectedMaximum = capMean P H / H := normalized_mean P hH
  have hcap : capMean P H ≤ P.expectedMaximum :=
    integral_mono (hP.inf (integrable_const H)) hP (fun x => min_le_left _ _)
  refine ⟨normalized_bounded P hH,normalized_count P hH,?_,?_,
    normalized_cap P h hH hBH,?_,excess_upper P hP h hBH.le,?_⟩
  · rw [hmean,le_div_iff₀ hH]
    linarith only [hl,show H = 1000*B from rfl]
  · rw [hmean,div_le_iff₀ hH]
    linarith only [hu,show H = 1000*B from rfl]
  · linarith only [hl,hcap,show H = 1000*B from rfl]
  rw [hmean,mul_div_cancel₀ _ hH.ne']
  exact prophet_cap_bound P hP hH.le

end FreeOrder.Upper.Bottom
end
