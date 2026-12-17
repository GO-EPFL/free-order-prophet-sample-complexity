import FreeOrder.Upper.BottomNormalize

/-! Apply a learner to the normalized training array and live history.
The actual payoff uses the original offer. A cap-compatible learner therefore
collects the excess at each reached cap. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model
open scoped Classical
namespace FreeOrder.Upper.Bottom

variable {n k : ℕ} {H B : ℝ}

def normalizeArray (H : ℝ) (y : Reservoir n k) : Reservoir n k :=
  fun i j => normalize H (y i j)

def normalizeVector (H : ℝ) (x : Values n) : Values n :=
  fun i => normalize H (x i)

theorem normalizeArray_preserves (P : Instance n) (hH : 0 < H) :
    MeasurePreserving (normalizeArray H) (P.reservoirLaw k) ((normalized P hH).reservoirLaw k) := by
  exact measurePreserving_pi (fun i => Measure.pi fun _ : Fin k => P.law i)
    (fun i => Measure.pi fun _ : Fin k => (normalized P hH).law i)
    (f := fun _ y j => normalize H (y j)) (fun i =>
      measurePreserving_pi (fun _ : Fin k => P.law i) (fun _ => (normalized P hH).law i)
        (f:=fun _ => normalize H) (fun _ => ⟨measurable_normalize _,rfl⟩))

variable (L : Learner n k)

def normalizeSeed (H : ℝ) (s : Reservoir n k × L.Seed) := (normalizeArray H s.1,s.2)

theorem normalizeSeed_measurable (H : ℝ) : Measurable (normalizeSeed L H) :=
  (measurable_pi_lambda _ (fun i => measurable_pi_lambda _ fun j =>
    (measurable_normalize H).comp ((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp measurable_fst)))).prodMk measurable_snd

def normalizeInput (H : ℝ) (z : Values n × (Reservoir n k × L.Seed)) :=
  (normalizeVector H z.1,normalizeSeed L H z.2)

theorem normalizeInput_measurable (H : ℝ) : Measurable (normalizeInput L H) :=
  (measurable_pi_lambda _ fun i =>
    (measurable_normalize H).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
    ((normalizeSeed_measurable L H).comp measurable_snd)

def liftPlan (H : ℝ) : Plan n (Reservoir n k × L.Seed) where
  rank s := L.policy.rank (normalizeSeed L H s)
  earlier i j := (L.policy.earlier i j).preimage (normalizeSeed_measurable L H)
  accept s x i := L.policy.accept (normalizeSeed L H s) (normalizeVector H x) i
  observable _ i _ _ h := L.policy.observable _ i _ _ fun j hj => congrArg (normalize H) (h j hj)
  measurable i := (L.policy.measurable i).preimage (normalizeInput_measurable L H)

def liftLearner (H : ℝ) : Learner n k where
  Seed := L.Seed
  seedLaw := L.seedLaw
  policy := liftPlan L H

def dataLaw (P : Instance n) := (P.reservoirLaw k).prod L.seedLaw

instance dataLaw_probability (P : Instance n) : IsProbabilityMeasure (dataLaw L P) := by
  unfold dataLaw
  infer_instance

theorem normalizeInput_preserves (P : Instance n) (hH : 0 < H) :
    MeasurePreserving (normalizeInput L H) (P.valuesLaw.prod (dataLaw L P))
      ((normalized P hH).valuesLaw.prod (dataLaw L (normalized P hH))) :=
  (normalized_preserves P hH).prod ((normalizeArray_preserves P hH).prod
    (MeasurePreserving.id L.seedLaw))

theorem lift_takes_cap (hH : 0 < H) (ht : L.policy.TakesCap 1) :
    (liftPlan L H).TakesCap H := by
  intro s x i hi
  apply ht _ (normalizeVector H x) i
  change 1 ≤ min (x i) H / H
  rw [min_eq_right hi,div_self hH.ne']

theorem reach_transport (P : Instance n) (hH : 0 < H) (i : Fin n) :
    (liftPlan L H).reachProbability P (dataLaw L P) i =
      L.policy.reachProbability (normalized P hH) (dataLaw L (normalized P hH)) i := by
  have hp := normalizeInput_preserves L P hH
  have hh := map_measureReal_apply (μ:=P.valuesLaw.prod (dataLaw L P)) hp.measurable
    (L.policy.reached_measurable i)
  rw [hp.map_eq] at hh
  exact hh.symm

lemma capped_reward_identity (hH : 0 < H) (z : Values n × (Reservoir n k × L.Seed)) :
    (liftPlan L H).cappedReward H z = H * L.policy.reward (normalizeInput L H z) := by
  rw [Plan.cappedReward,Plan.reward,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : z ∈ (liftPlan L H).selected i
  · rw [indicator_of_mem h,indicator_of_mem
      (show normalizeInput L H z ∈ L.policy.selected i from h)]
    exact (mul_div_cancel₀ _ hH.ne').symm
  rw [indicator_of_notMem h,indicator_of_notMem
    (show normalizeInput L H z ∉ L.policy.selected i from h),mul_zero]

theorem lift_payoff_identity (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (hH : 0 < H) (ht : L.policy.TakesCap 1) :
    (liftLearner L H).expectedReward P =
      H * L.expectedReward (normalized P hH) +
      ∑ i, L.policy.reachProbability (normalized P hH) (dataLaw L (normalized P hH)) i *
        excess P i H := by
  have hp := normalizeInput_preserves L P hH
  have hh := integral_map (μ:=P.valuesLaw.prod (dataLaw L P)) hp.measurable.aemeasurable
    L.policy.measurable_reward.aestronglyMeasurable
  rw [hp.map_eq] at hh
  change (liftPlan L H).payoff P (dataLaw L P) = _
  rw [(liftPlan L H).expected_cap_identity P (dataLaw L P) hP H (lift_takes_cap L hH ht)]
  simp_rw [capped_reward_identity L hH,reach_transport L P hH]
  rw [integral_const_mul,← hh]
  rfl

theorem lift_guarantee (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (h : reliableScale P B) (hb : 0 < B) (hH : 0 < H) (he : H = 1000*B)
    (ht : L.policy.TakesCap 1) {C ρ e : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ ρ) (he' : 0 ≤ e)
    (hcap : C*(normalized P hH).expectedMaximum + ρ - e ≤ L.expectedReward (normalized P hH))
    (hreach : ∀ i, C+ρ-e ≤
      L.policy.reachProbability (normalized P hH) (dataLaw L (normalized P hH)) i) :
    (C+ρ-1000002*e)*P.expectedMaximum ≤ (liftLearner L H).expectedReward P := by
  subst H
  let H := 1000*B
  let Z := normalized P hH
  let E := ∑ i, excess P i H
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => excess_nonneg P i _
  obtain ⟨_,_,_,hz,_,hHM,hEM,hM⟩ := normalize_at_reliable_scale P hP h hb
  have hlow : P.expectedMaximum ≤ H+E := hM.trans
    (add_le_add (mul_le_of_le_one_right hH.le (hz.trans (by norm_num))) le_rfl)
  have hhigh : H+E ≤ 1000002*P.expectedMaximum := by
    change 997/1000*E ≤ _ at hEM
    change H ≤ _ at hHM
    linarith only [hHM,hEM,hE]
  rw [lift_payoff_identity L P hP hH ht]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (hreach i) (excess_nonneg P i H))
  rw [← Finset.mul_sum] at hsum
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hcap hH.le) hsum)
  change P.expectedMaximum ≤ H * Z.expectedMaximum + E at hM
  change _ ≤ H*(C*Z.expectedMaximum+ρ-e)+(C+ρ-e)*E
  linarith only [mul_le_mul_of_nonneg_left hM hC,mul_le_mul_of_nonneg_left hlow hr,
    mul_le_mul_of_nonneg_left hhigh he']

end FreeOrder.Upper.Bottom
end
