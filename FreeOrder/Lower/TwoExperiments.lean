import FreeOrder.Lower.RankDecision
import Mathlib.Data.Finset.Max

/-! The regret of a precommitted plan on two i.i.d. experiments. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model
open scoped Classical
namespace FreeOrder.Lower

variable {n : ℕ} {S : Type} [MeasurableSpace S] (π : Plan n S)

theorem early_acceptance_loss (v : ℕ → ℝ) (j : Fin n) {u : ℝ}
    (hv : ∀ l : Fin n, l < j → 2*u ≤ v (l.val+1))
    (z : Values n × S) (hlow : ∀ i, z.1 i ≤ u)
    (hmiss : z ∉ rankReach π j) :
    u ≤ ∑ i, π.actionRegret v z i := by
  let A := Finset.univ.filter (fun i => π.rank z.2 i < j ∧ π.accept z.2 z.1 i)
  have hne : A.Nonempty := by
    by_contra ha
    apply hmiss
    let i := (π.rank z.2).symm j
    have hi : π.rank z.2 i = j := (π.rank z.2).apply_symm_apply j
    refine mem_iUnion.mpr ⟨i, ?_, hi⟩
    intro l hl hac
    rw [hi] at hl
    exact ha ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hac⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image A (π.rank z.2) hne
  obtain ⟨hlt,ha⟩ := (Finset.mem_filter.mp hi).2
  have hr : π.reaches z.2 z.1 i := by
    intro k hk hacc
    exact (not_le_of_gt hk) (hmin k (Finset.mem_filter.mpr
       ⟨Finset.mem_univ _, hk.trans hlt, hacc⟩))
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => π.actionRegret v z k)
    (fun k _ => π.actionRegret_nonneg v z k) (Finset.mem_univ i))
  simp only [Plan.actionRegret, hr, ha, if_true]
  linarith only [hlow i, hv _ hlt, le_max_right (z.1 i) (v ((π.rank z.2 i).val+1))]

/-- On the event that all offers are below u, missing a tested position
requires a wrong acceptance of cost at least u. -/
theorem reach_from_regret (P : Instance n) (ν : Measure S) [IsProbabilityMeasure ν]
    (hP : Integrable Instance.maximum P.valuesLaw)
    {μ : Measure ℝ} (hiid : ∀ i, P.law i = μ) (j : Fin n) {u ρ : ℝ}
    (hu : 0 < u)
    (hv : ∀ l : Fin n, l < j → 2*u ≤ Plan.iidSchedule μ n (l.val+1))
    (hlow : ρ ≤ P.valuesLaw.real {x | ∀ i, x i ≤ u})
    (hb : (bellman μ)^[n] 0 - π.payoff P ν < u*(ρ/2)) :
    ρ/2 ≤ (P.valuesLaw.prod ν).real (rankReach π j) := by
  let Λ := P.valuesLaw.prod ν
  let E : Set (Values n × S) := {z | ∀ i, z.1 i ≤ u}
  have he : MeasurableSet E := by
    have h : E = ⋂ i, {z : Values n × S | z.1 i ≤ u} := by ext z; simp [E]
    rw [h]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_const
  have heprob : ρ ≤ Λ.real E := by
    have hprod : E = ({x : Values n | ∀ i, x i ≤ u} ×ˢ (univ : Set S)) := by
      ext z
      simp [E]
    simpa only [Λ, hprod, measureReal_def, Measure.prod_prod, measure_univ, mul_one]
      using hlow
  let v := Plan.iidSchedule μ n
  let L := fun z => ∑ i, π.actionRegret v z i
  have hi : Integrable L Λ := by
    have h : L = fun z => ∑ j, π.lossAtRank v j z := by
      funext z
      exact (π.sum_lossAtRank v z).symm
    rw [h]
    exact integrable_finsetSum _ fun t _ => π.lossAtRank_integrable P ν hP _ t
  have hreg : (bellman μ)^[n] 0 - π.payoff P ν = ∫ z, L z ∂Λ := by
    rw [π.iid_expected_regret P ν hP μ hiid]
    have h : L = fun z => ∑ j, π.lossAtRank v j z := by
      funext z
      exact (π.sum_lossAtRank v z).symm
    rw [h]
    exact (integral_finsetSum _ (fun t _ => π.lossAtRank_integrable P ν hP v t)).symm
  let A := E \ rankReach π j
  have hA : MeasurableSet A := he.diff (measurable_rankReach π j)
  have hle : u * Λ.real A ≤ ∫ z, L z ∂Λ := by
    have hpoint : ∀ z ∈ A, u ≤ L z :=
      fun z hz => early_acceptance_loss π v j hv z hz.1 hz.2
    exact (setIntegral_ge_of_const_le_real hA (measure_ne_top Λ A) hpoint hi.integrableOn).trans
      (setIntegral_le_integral hi (Filter.Eventually.of_forall fun z =>
        Finset.sum_nonneg fun i _ => π.actionRegret_nonneg v z i))
  rw [hreg] at hb
  have hmass := lt_of_mul_lt_mul_left (hle.trans_lt hb) hu.le
  have hsum : Λ.real E ≤ Λ.real A + Λ.real (rankReach π j) := by
    have hsub : E ⊆ A ∪ rankReach π j := fun z hz => by
      by_cases h : z ∈ rankReach π j
      · exact Or.inr h
      · exact Or.inl ⟨hz,h⟩
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  change ρ/2 ≤ Λ.real (rankReach π j)
  linarith only [hmass, hsum, heprob]

/-- The Bellman schedule can only decrease with the position. -/
theorem iidSchedule_antitone {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (n : ℕ) : Antitone (Plan.iidSchedule μ n) := by
  have hincr (x : ℝ) : x ≤ bellman μ x := by
    have hm : Integrable (fun y => max y x) μ := hint.sup (integrable_const x)
    have h := integral_mono (integrable_const (μ := μ) x) hm (fun y => le_max_right y _)
    simpa [bellman] using h
  have hmono : Monotone (fun k : ℕ => (bellman μ)^[k] 0) := by
    apply monotone_nat_of_le_succ
    intro k
    change (bellman μ)^[k] 0 ≤ (bellman μ)^[k+1] 0
    rw [Function.iterate_succ_apply']
    exact hincr _
  intro i j hij
  exact hmono (Nat.sub_le_sub_left hij _)

/-- A finite test directly on actual product instances. The gap between
thresholds can vary with the tested position. The hypotheses are conditions
on offers, their Bellman schedules and the joint statistical distance only. -/
theorem iid_two_experiment_regret (P₀ P₁ : Instance n) (ν₀ ν₁ : Measure S)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hP₀ : Integrable Instance.maximum P₀.valuesLaw)
    (hP₁ : Integrable Instance.maximum P₁.valuesLaw)
    {μ₀ μ₁ : Measure ℝ} (hi₀ : ∀ i, P₀.law i = μ₀) (hi₁ : ∀ i, P₁.law i = μ₁)
    (J : Finset (Fin n)) {u ρ ε d : ℝ}
    (hu : 0 < u) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hd : 0 < d)
    (hlow : ρ ≤ P₀.valuesLaw.real {x | ∀ i, x i ≤ u})
    (hinterior : ∀ j ∈ J, 2*u ≤ Plan.iidSchedule μ₀ n (j.val+1))
    (hsep : ∀ j ∈ J,
      ε ≤ Plan.iidSchedule μ₁ n (j.val+1) - Plan.iidSchedule μ₀ n (j.val+1))
    (hdens : ∀ j ∈ J, ∀ μ ∈ ({μ₀,μ₁} : Set (Measure ℝ)),
      ENNReal.ofReal d • volume.restrict (Ioc (Plan.iidSchedule μ₀ n (j.val+1))
        (Plan.iidSchedule μ₁ n (j.val+1))) ≤ μ)
    (htv : ∀ s : Set (Values n × S), MeasurableSet s →
      (P₀.valuesLaw.prod ν₀).real s ≤ (P₁.valuesLaw.prod ν₁).real s + ρ/4) :
    min (u*(ρ/2)) (J.card * (d * (ρ/4 * (ε^2/4)))) ≤
      ((bellman μ₀)^[n] 0 - π.payoff P₀ ν₀) +
      ((bellman μ₁)^[n] 0 - π.payoff P₁ ν₁) := by
  by_cases hbig : u*(ρ/2) ≤ (bellman μ₀)^[n] 0 - π.payoff P₀ ν₀
  · exact (min_le_left _ _).trans (hbig.trans
      (le_add_of_nonneg_right (sub_nonneg.mpr (π.iid_payoff_le P₁ ν₁ hP₁ μ₁ hi₁))))
  apply le_trans (min_le_right _ _)
  rw [π.iid_expected_regret P₀ ν₀ hP₀ μ₀ hi₀, π.iid_expected_regret P₁ ν₁ hP₁ μ₁ hi₁,
    ← Finset.sum_add_distrib]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    (fun j _ _ => add_nonneg
      (integral_nonneg (π.lossAtRank_nonneg _ j)) (integral_nonneg (π.lossAtRank_nonneg _ j))))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j hj
  haveI : IsProbabilityMeasure μ₀ := hi₀ j ▸ P₀.probability j
  have hμ : Integrable id μ₀ := hi₀ j ▸ P₀.integrable_maximum_iff.mp hP₀ j
  have hreach := reach_from_regret π P₀ ν₀ hP₀ hi₀ j hu
    (fun l hlt => (hinterior j hj).trans (iidSchedule_antitone hμ n
      (Nat.succ_le_succ (Fin.le_def.mp hlt.le)))) hlow (lt_of_not_ge hbig)
  have horder := sub_nonneg.mp (hε.trans (hsep j hj))
  have hA := hdens j hj μ₀ (by simp)
  have hB := hdens j hj μ₁ (by simp)
  refine le_trans ?_ (rank_test π P₀ P₁ ν₀ ν₁ hP₀ hP₁ hi₀ hi₁
    (Plan.iidSchedule μ₀ n) (Plan.iidSchedule μ₁ n) j hd horder hA hB htv)
  apply mul_le_mul_of_nonneg_left _ hd.le
  have hre : ρ/4 ≤ (P₀.valuesLaw.prod ν₀).real (rankReach π j) - ρ/4 := by
    linarith only [hreach]
  exact mul_le_mul hre (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hε (hsep j hj) 2) (by norm_num))
    (by positivity) ((by positivity : 0 ≤ ρ/4).trans hre)

end FreeOrder.Lower
