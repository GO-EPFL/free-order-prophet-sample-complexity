import FreeOrder.Upper.BottomNearLaw

/-! For positive multipliers in the working range, the event that a
simulated score is small is exactly survival to the checkpoint. The
cap override makes this true even for atypical censoring marks. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Near.Sampler

variable {n m q : ℕ} {A S : Type} [MeasurableSpace A] [MeasurableSpace S]
  (D : Sampler n m q A S) (y : Reservoir n m) (P : Instance n)
  (ν : Fin n → Measure S) [∀ i, IsProbabilityMeasure (ν i)]
  {w θ t : ℝ}

lemma v_pos (ht : t < 1) : 0 < D.v y t := by
  obtain ⟨_,hs,hz,_⟩ := threshold_flow (empirical_integrable y (D.cut y))
    (empirical_nonneg y (D.cut y)) (D.positive y)
  exact hz.symm.trans_lt (hs (sub_pos.mpr ht))

lemma tally_iff (ht : t < w) (hw : w ≤ 1) (hθ : θ ∈ Ico (0:ℝ) 3) (u x : ℝ) :
    θ < tally t w x (retain (D.cut y) (u,x)) (D.v y t) ↔
    live (D.cut y) (inspectionPath y (D.cut y) (D.bonus y) θ) t u x := by
  have ht' := ht.trans_le hw
  have hv := D.v_pos y ht'
  change _ ↔ 1 ≤ x ∨ (0 < x ∧ (1 < t ∨ (0 ≤ t ∧
    θ * D.v y t < retain (D.cut y) (u,x))))
  rw [tally,if_pos ht]
  by_cases h : 1 ≤ x
  · simp [h,hθ.2]
  rw [if_neg h,or_iff_right h,or_iff_right (not_lt.mpr ht'.le)]
  by_cases hs : 0 ≤ t
  · rw [if_pos hs,lt_div_iff₀ hv,and_iff_right hs]
    refine ⟨fun hx => ⟨?_,hx⟩,And.right⟩
    have hh := (mul_nonneg hθ.1 hv.le).trans_lt hx
    unfold retain at hh
    split at hh
    · exact hh
    exact (lt_irrefl _ hh).elim
  simp [hs,not_lt.mpr hθ.1]

lemma score_gt_iff (hw : w ≤ 1) (hθ : θ ∈ Ico (0:ℝ) 3) (i : Fin n) (z : Sim S) :
    θ < D.eventScore y i (w,z) ↔
      (D.pure y θ).time i z.1 ∈ Local.earlier i i w ∧ (z.1,z.2) ∈ (D.pure y θ).take i := by
  let t := D.time y i z.1.1
  have he : (D.pure y θ).time i z.1 ∈ Local.earlier i i w ↔ t < w := by simp [Local.earlier]; rfl
  rw [he]
  by_cases h : t < w
  · rw [and_iff_right h]; exact D.tally_iff y h hw hθ _ _
  rw [iff_false_intro (show ¬(t < w ∧ (z.1,z.2) ∈ (D.pure y θ).take i) from fun hg => h hg.1)]
  rw [iff_false]
  change ¬ θ < tally t w _ _ _
  rw [tally,if_neg h]
  exact not_lt.mpr hθ.1

lemma factor_stop (hw : w ≤ 1) (hθ : θ ∈ Ico (0:ℝ) 3) (i : Fin n) :
    Checkpoint.factor (simLaw P ν) (D.eventScore y) θ i w =
      1 - (D.pure y θ).stop P (TimeLaw.draw ν) i i w := by
  let R := D.pure y θ
  let G := {z : Sim S | θ < D.eventScore y i (w,z)}
  have hm : MeasurableSet G :=
    measurableSet_lt measurable_const ((D.score_meas y i).comp measurable_prodMk_left)
  have he : {z | D.eventScore y i (w,z) ≤ θ} = Gᶜ := by ext; simp [G]
  rw [Checkpoint.factor,he,probReal_compl_eq_one_sub hm,← integral_indicator_one hm]
  have hi : Integrable (G.indicator (1 : Sim S → ℝ)) (simLaw P ν i) := (integrable_const _).indicator hm
  rw [simLaw,integral_prod _ hi]
  apply congrArg (1-·)
  apply integral_congr_ae
  filter_upwards with s
  have hG (x : ℝ) : (s,x) ∈ G ↔ R.time i s ∈ Local.earlier i i w ∧ (s,x) ∈ R.take i :=
    D.score_gt_iff y hw hθ i (s,x)
  change (∫ x, G.indicator 1 (s,x) ∂P.law i) =
    (Local.earlier i i w).indicator 1 (R.time i s)*R.mass P i s
  by_cases ht : R.time i s ∈ Local.earlier i i w
  · rw [indicator_of_mem ht,Pi.one_apply,one_mul,Local.mass,
      ← integral_indicator_one ((R.mtake i).preimage measurable_prodMk_left)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by simp [Set.indicator_apply,hG,ht]
  simp [hG,ht]

variable (B : TimeLaw (D.time y) ν) (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)

def run (θ : ℝ) := B.run P hP (D.meas y) (D.cut y)
  (inspection_measurable y (D.cut y) θ (D.positive y))

def survival (θ t : ℝ) :=
  alive (D.run y P ν B hP θ).c (D.run y P ν B hP θ).d t

def duration (θ : ℝ) := ∫ t in (0:ℝ)..1, D.survival y P ν B hP θ t

lemma factor_eq (hw : w ∈ Icc (0:ℝ) 1) (hθ : θ ∈ Ico (0:ℝ) 3) (i : Fin n) :
    Checkpoint.factor (simLaw P ν) (D.eventScore y) θ i w =
      1-(D.run y P ν B hP θ).c i - cumulative (D.run y P ν B hP θ).d i w := by
  rw [D.factor_stop y P ν hw.2 hθ]
  have he := (D.run y P ν B hP θ).main_stop i i hw
  exact (congrArg (1-·) he).trans (sub_add_eq_sub_sub _ _ _)

lemma product_eq (hw : w ∈ Icc (0:ℝ) 1) (hθ : θ ∈ Ico (0:ℝ) 3) :
    (∏ i, Checkpoint.factor (simLaw P ν) (D.eventScore y) θ i w) =
      D.survival y P ν B hP θ w :=
  Finset.prod_congr rfl fun i _ => D.factor_eq y P ν B hP hw hθ i

theorem cdf_eq (σ : Measure A) [IsProbabilityMeasure σ] (h : D.Access P σ ν)
    (hθ : θ ∈ Ico (0:ℝ) 3) :
    orderCDF (D.experiment.scoreLaw σ P y) θ = D.duration y P ν B hP θ := by
  rw [orderCDF,D.score_eq y P σ ν h,Checkpoint.cdf_eq_integrated_survival _ _ _
    (D.score_meas y) hθ.1,Far.uniform_integral]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact D.product_eq y P ν B hP ht hθ

end FreeOrder.Upper.Small.Near.Sampler
end
