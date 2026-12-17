import FreeOrder.Upper.CensorGap

/-! The cutoff, the optimal rate and the deployed threshold are measurable
functions of the same pilot. All choices are defined on the full product
space, including observations outside the support. -/
noncomputable section
open MeasureTheory Set Filter FreeOrder.Statistics FreeOrder.Model
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.Selector
variable {Ω : Type*} [MeasurableSpace Ω] {P : Ω → ℝ → ℝ} {a : Ω → ℝ} {l r A : ℝ}

theorem censor_joint (hP : Measurable (fun z : Ω × ℝ => P z.1 z.2))
    (ha : Measurable a) :
    Measurable (fun z : Ω × ℝ => censor (P z.1) (a z.1) z.2) := by
  let H := fun z : (Ω × ℝ) × ℝ => (z.1.1,max z.1.2 (z.2 * a z.1.1))
  have hH : Measurable H :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).max
      (measurable_snd.mul (ha.comp (measurable_fst.comp measurable_fst))))
  exact ((hP.comp hH).stronglyMeasurable.integral_prod_right' (ν:=cutoffLaw)).measurable

theorem post_censor_measurable (hP : Measurable (fun z : Ω × ℝ => P z.1 z.2))
    (hi : ∀ ω, IntegrableOn (P ω) (Ioi 0)) (hn : ∀ ω u, 0 ≤ P ω u)
    (hm : ∀ ω, Antitone (P ω)) (hl : 0 < l) (hlr : l ≤ r) (ha : Measurable a) :
    Measurable (fun ω => optimalRate (censor (P ω) (a ω)) l r) ∧
    Measurable (fun ω => minimized (censor (P ω) (a ω)) l r) :=
  optimal_rate_measurable (P:=fun ω => censor (P ω) (a ω)) (censor_joint hP ha)
    (fun ω => censor_integrable (hi ω) (hn ω) (hm ω) _) (fun ω => censor_nonneg (hn ω) _)
    hl hlr

theorem choose_cutoff (hP : Measurable (fun z : Ω × ℝ => P z.1 z.2))
    (hi : ∀ ω, IntegrableOn (P ω) (Ioi 0)) (hn : ∀ ω u, 0 ≤ P ω u)
    (hm : ∀ ω, Antitone (P ω)) (hl : 0 < l) (hlr : l ≤ r) (hA : 0 < A) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ a : Ω → ℝ, Measurable a ∧
      (∀ ω, a ω ∈ Icc (0:ℝ) 1) ∧
      ∀ ω, minimized (P ω) l r ≤ t₀ →
      a ω ∈ Ioc 0 (2*A*minimized (P ω) l r) ∧
      a ω = A*minimized (censor (P ω) (a ω)) l r ∧
      minimized (censor (P ω) (a ω)) l r ≤ 2*minimized (P ω) l r ∧
      ∀ y ∈ Icc (0:ℝ) 1, y = A*minimized (censor (P ω) y) l r → a ω ≤ y := by
  let F := fun ω y => minimized (censor (P ω) y) l r
  have hc (ω : Ω) : ContinuousOn (F ω) (Icc 0 1) :=
    (minimized_continuous (hi ω) (hn ω) (hm ω) hl hlr).continuousOn
  have hf (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) : Measurable (fun ω => F ω x) :=
    (post_censor_measurable hP hi hn hm hl hlr (a:=fun _ => x) measurable_const).2
  obtain ⟨t₀,ht,a,ha,hmem,hprop⟩ := cutoff_selector hA
    (show 0 < cutoffCost l by unfold cutoffCost; positivity) hc hf
  refine ⟨t₀,ht,a,ha,hmem,?_⟩
  intro ω h
  have hz : F ω 0 = minimized (P ω) l r :=
    censor_zero_minimum (hi ω) (hn ω) (hm ω) hl hlr
  have hs := hprop ω
  rw [hz] at hs
  exact hs ⟨minimized_positive (hi ω) (hn ω) (hm ω) hl hlr,h⟩
    (fun _ hx => minimized_censor_price (hi ω) (hn ω) (hm ω) hl hlr hx.1)

theorem chosen_threshold (hP : Measurable (fun z : Ω × ℝ => P z.1 z.2))
    (hi : ∀ ω, IntegrableOn (P ω) (Ioi 0)) (hn : ∀ ω u, 0 ≤ P ω u)
    (hm : ∀ ω, Antitone (P ω)) (hl : 0 < l) (hlr : l ≤ r) (ha : Measurable a) :
    let Q := fun ω => censor (P ω) (a ω)
    let B := fun ω => optimalRate (Q ω) l r
    Measurable (fun z : Ω × ℝ => threshold (Q z.1) (B z.1) z.2) := by
  intro Q B
  have hQ := censor_joint hP ha
  have hB : Measurable B := (post_censor_measurable hP hi hn hm hl hlr ha).1
  have hI (ω : Ω) : IntegrableOn (Q ω) (Ioi 0) :=
    censor_integrable (hi ω) (hn ω) (hm ω) _
  have hpos (ω : Ω) : ∀ t, 0 ≤ Q ω t := censor_nonneg (hn ω) _
  have hbp (ω : Ω) : 0 < B ω := hl.trans_le
    (minimizing_rate (hI ω) (hpos ω) hl hlr).1.1
  have hpi : Measurable (fun z : (Ω × ℝ) × ℝ => Q z.1.1 z.2) :=
    hQ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact threshold_measurable (P := fun z : Ω × ℝ => Q z.1) hpi
    (fun _ => hI _) (fun _ => hpos _) (hB.comp measurable_fst)
    (fun _ => hbp _) measurable_snd

variable {n k : ℕ}

def pilotTail (y : Reservoir n k) (x : ℝ) := estimatedTail x y

theorem pilot_joint : Measurable (fun z : Reservoir n k × ℝ => pilotTail z.1 z.2) := by
  unfold pilotTail estimatedTail empiricalBlockAverage countAbove
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro j _
  apply Finset.measurable_fun_sum
  intro i _
  have hm : Measurable (fun z : Reservoir n k × ℝ => z.1 i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
  change Measurable (fun z : Reservoir n k × ℝ => (Ioi z.2).indicator (1 : ℝ → ℝ) (z.1 i j))
  simp only [Set.indicator, mem_Ioi, Pi.one_apply]
  exact Measurable.ite (measurableSet_lt measurable_snd hm) measurable_const measurable_const

theorem pilot_nonneg (y : Reservoir n k) (x : ℝ) : 0 ≤ pilotTail y x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
    (Finset.sum_nonneg (fun _ _ => (countAbove_range _ _).1))

theorem pilot_antitone (y : Reservoir n k) : Antitone (pilotTail y) := by
  intro x t h
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg k))
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  exact indicator_le_indicator_of_subset (Ioi_subset_Ioi h) (fun _ => zero_le_one) _

theorem pilot_integrable (y : Reservoir n k) : IntegrableOn (pilotTail y) (Ioi 0) := by
  unfold pilotTail estimatedTail empiricalBlockAverage countAbove
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro j _
  apply integrable_finsetSum
  intro i _
  let x := y i j
  have he : (fun t => (Ioi t).indicator (1 : ℝ → ℝ) x) = (Iio x).indicator 1 := by
    ext t
    simp [Set.indicator]
  change Integrable (fun t => (Ioi t).indicator (1 : ℝ → ℝ) x) (volume.restrict (Ioi 0))
  rw [he,integrable_indicator_iff measurableSet_Iio]
  refine integrableOn_const ?_
  rw [Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

/-- Starting from the actual array, select the cutoff and rate and build a
jointly measurable continuation curve. All constants are uniform in n and k. -/
theorem empirical_choice (hA : 0 < A) (hl : 0 < l) (hlr : l ≤ r) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ n k : ℕ, ∃ a b : Reservoir n k → ℝ,
      Measurable a ∧ Measurable b ∧
      Measurable (fun z : Reservoir n k × ℝ =>
        threshold (censor (pilotTail z.1) (a z.1)) (b z.1) z.2) ∧
      ∀ y, a y ∈ Icc (0:ℝ) 1 ∧ b y ∈ Icc l r ∧
        objective (censor (pilotTail y) (a y)) (b y) = minimized (censor (pilotTail y) (a y)) l r ∧
        (minimized (pilotTail y) l r ≤ t₀ →
          a y ∈ Ioc 0 (2*A*minimized (pilotTail y) l r) ∧
          a y = A*objective (censor (pilotTail y) (a y)) (b y) ∧
          ∀ x ∈ Icc (0:ℝ) 1, x = A * minimized (censor (pilotTail y) x) l r → a y ≤ x) := by
  obtain ⟨t₀,ht,hcross⟩ := crossing_scale hA (show 0 < cutoffCost l by unfold cutoffCost; positivity)
  refine ⟨t₀,ht,?_⟩
  intro n k
  let F := fun y : Reservoir n k => fun x => minimized (censor (pilotTail y) x) l r
  let G := fun y x => x - A * F y x
  have hc (y : Reservoir n k) : ContinuousOn (F y) (Icc 0 1) :=
    (minimized_continuous (pilot_integrable y) (pilot_nonneg y) (pilot_antitone y) hl hlr).continuousOn
  have hm (x : ℝ) : Measurable (fun y : Reservoir n k => F y x) :=
    (post_censor_measurable pilot_joint pilot_integrable pilot_nonneg pilot_antitone hl hlr
      (a:=fun _ => x) measurable_const).2
  have hg (y : Reservoir n k) : ContinuousOn (G y) (Icc 0 1) :=
    continuousOn_id.sub (continuousOn_const.mul (hc y))
  obtain ⟨a,ha,hs⟩ := first_zero isCompact_Icc (nonempty_Icc.mpr zero_le_one)
    hg (fun x _ => measurable_const.sub (measurable_const.mul (hm x)))
  let b := fun y => optimalRate (censor (pilotTail y) (a y)) l r
  have hb : Measurable b := (post_censor_measurable pilot_joint pilot_integrable
    pilot_nonneg pilot_antitone hl hlr ha).1
  refine ⟨a,b,ha,hb,chosen_threshold pilot_joint pilot_integrable pilot_nonneg
    pilot_antitone hl hlr ha,?_⟩
  intro y
  obtain ⟨hmem,heq,_,_⟩ := minimizing_rate
    (censor_integrable (pilot_integrable y) (pilot_nonneg y) (pilot_antitone y) (a y))
    (censor_nonneg (pilot_nonneg y) _) hl hlr
  refine ⟨(hs y).1,hmem,heq,?_⟩
  intro hsmall
  have hz : F y 0 = minimized (pilotTail y) l r :=
    censor_zero_minimum (pilot_integrable y) (pilot_nonneg y) (pilot_antitone y) hl hlr
  have hpos : 0 < F y 0 := hz.symm ▸
    minimized_positive (pilot_integrable y) (pilot_nonneg y) (pilot_antitone y) hl hlr
  obtain ⟨hs₁,hs₂⟩ := hcross _ ⟨hpos,hz.trans_le hsmall⟩
  have hbound : F y (2*A*F y 0) ≤ 2*F y 0 := by
    have h := minimized_censor_price (pilot_integrable y) (pilot_nonneg y)
      (pilot_antitone y) hl hlr (show 0 ≤ 2*A*F y 0 by positivity)
    rw [← hz] at h
    exact h.trans hs₂
  obtain ⟨u,hu,hu'⟩ := crossing_exists hA (hc y) hpos hs₁ hbound
  have hu₁ : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans hs₁⟩
  have hr := (hs y).2 ⟨u,hu₁,hu'⟩
  have he : a y = A*F y (a y) := sub_eq_zero.mp hr.1.2
  have hne : a y ≠ 0 := by
    intro he'
    rw [he'] at he
    exact (mul_pos hA hpos).ne he
  have hle : a y ≤ 2*A*F y 0 := (hr.2 ⟨hu₁,hu'⟩).trans hu.2
  rw [hz] at hle
  exact ⟨⟨lt_of_le_of_ne (hs y).1.1 hne.symm,hle⟩, he.trans
    (congrArg (A*·) heq.symm),fun _ hx he' => hr.2 ⟨hx,sub_eq_zero.mpr he'⟩⟩

end FreeOrder.Upper.Pooling
end
