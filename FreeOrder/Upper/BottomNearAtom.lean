import FreeOrder.Upper.BottomNearPair

/-! Only reserve atoms can occur in an inspection time. Each score
strictly between the two sentinels uses a main-block time, where the
strictly decreasing pilot threshold rules out a positive atom. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Near.Sampler

variable {n m q : ℕ} {A S : Type} [MeasurableSpace A] [MeasurableSpace S]
  (D : Sampler n m q A S) (y : Reservoir n m) (P : Instance n)
  (ν : Fin n → Measure S) [∀ i, IsProbabilityMeasure (ν i)]
  (B : TimeLaw (D.time y) ν) {w θ : ℝ}

lemma anti_v : StrictAntiOn (D.v y) (Icc (0:ℝ) 1) := by
  have h := (threshold_flow (empirical_integrable y (D.cut y))
    (empirical_nonneg y (D.cut y)) (D.positive y)).2.1
  exact fun _ _ _ _ hlt => h (sub_lt_sub_left hlt _)

include B in
lemma ratio_ae (i : Fin n) (hθ : 0 < θ) :
    ∀ᵐ z ∂simLaw P ν i, D.instant y i z ∈ Icc 0 1 →
      D.mark y i z / D.v y (D.instant y i z) ≠ θ := by
  let G : Set (ℝ × ℝ) := {z | z.2 ∈ Icc 0 1 ∧ z.1 / D.v y z.2 = θ}
  have hm : MeasurableSet G := (measurableSet_Icc.preimage measurable_snd).inter
    (measurableSet_eq_fun (measurable_fst.div ((D.meas_v y).comp measurable_snd)) measurable_const)
  have he : ∀ᵐ z ∂((censored P (D.cut y)).law i).prod (D.timeLaw y ν i), z ∉ G := by
    apply (Measure.ae_prod_iff_ae_ae hm.compl).2
    apply Filter.Eventually.of_forall
    intro x
    let F := {t | t ∈ Icc 0 1 ∧ x / D.v y t = θ}
    have hs : F.Subsingleton := by
      intro t ht s hs
      have ht₀ : D.v y t ≠ 0 := by
        intro h
        have hh : x / D.v y t = θ := ht.2
        rw [h,div_zero] at hh
        exact hθ.ne hh
      have hs₀ : D.v y s ≠ 0 := by
        intro h
        have hh : x / D.v y s = θ := hs.2
        rw [h,div_zero] at hh
        exact hθ.ne hh
      have h₁ := (div_eq_iff ht₀).mp ht.2
      have h₂ := (div_eq_iff hs₀).mp hs.2
      exact (D.anti_v y).injOn ht.1 hs.1 (mul_left_cancel₀ hθ.ne' (h₁.symm.trans h₂))
    have hz : D.timeLaw y ν i F = 0 := by
      rcases F.eq_empty_or_nonempty with h|⟨x,hx⟩
      · rw [h,measure_empty]
      rw [hs.eq_singleton_of_mem hx]
      exact D.time_atom y ν B i hx.1
    exact measure_eq_zero_iff_ae_notMem.mp hz
  exact ((D.pair y P ν i).quasiMeasurePreserving.ae he).mono
    (fun _ h ht heq => h ⟨ht,heq⟩)

lemma score_atom_event (hw : w ≤ 1) (hθ : θ ∈ Ioo (0:ℝ) 3) (i : Fin n) (z : Sim S)
    (he : D.eventScore y i (w,z) = θ) :
    D.instant y i z ∈ Icc 0 1 ∧ D.mark y i z / D.v y (D.instant y i z) = θ := by
  change tally (D.instant y i z) w z.2 (D.mark y i z) (D.v y (D.instant y i z)) = θ at he
  unfold tally at he
  split at he
  · rename_i ht
    split at he
    · exact (hθ.2.ne' he).elim
    split at he
    · exact ⟨⟨by assumption,(ht.trans_le hw).le⟩,he⟩
    exact (hθ.1.ne he).elim
  exact (hθ.1.ne he).elim

include B in
theorem score_atom (σ : Measure A) [IsProbabilityMeasure σ] (h : D.Access P σ ν)
    (hθ : θ ∈ Ioo (0:ℝ) 3) : (D.experiment.scoreLaw σ P y).real {θ} = 0 := by
  let μ := Checkpoint.law Sample.uniformClock (simLaw P ν)
  have ht : ∀ᵐ z ∂μ, z.1 ∈ Ioo (0:ℝ) 1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae uniformClock_mem_open_unit
  have hh : ∀ᵐ z ∂μ, ∀ i, D.instant y i (z.2 i) ∈ Icc 0 1 →
      D.mark y i (z.2 i) / D.v y (D.instant y i (z.2 i)) ≠ θ := ae_all_iff.mpr fun i =>
    ((measurePreserving_eval (simLaw P ν) i).comp measurePreserving_snd).quasiMeasurePreserving.ae
      (D.ratio_ae y P ν B i hθ.1)
  rw [D.score_eq y P σ ν h,map_measureReal_apply
    (Checkpoint.measurable_maximum _ (D.score_meas y)) (measurableSet_singleton θ)]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ht,hh] with z hz hh
  intro he
  obtain ⟨i,hi⟩ := Checkpoint.maximum_attained _ z hθ.1 he
  obtain ⟨hs,heq⟩ := D.score_atom_event y hz.2.le hθ i (z.2 i) hi
  exact hh i hs heq

end FreeOrder.Upper.Small.Near.Sampler
end
