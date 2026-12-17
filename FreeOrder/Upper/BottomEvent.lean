import FreeOrder.Upper.BottomFourth

/-! Fourth-moment bounds for empirical masses of one event. The observed
coordinates have their genuine heterogeneous training law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set FreeOrder.Model
open scoped Classical
namespace FreeOrder.Upper.Grouping

variable {n k : ℕ}

def groupMass (P : Instance n) (s : Finset (Fin n)) (A : Set ℝ) :=
  ∑ i ∈ s, (P.law i).real A

def estimate (s : Finset (Fin n)) (y : Reservoir n k) (A : Set ℝ) : ℝ :=
  (∑ i ∈ s, ∑ j, if y i j ∈ A then (1:ℝ) else 0) / k

lemma estimate_mono (s : Finset (Fin n)) (y : Reservoir n k) {A B : Set ℝ} (h : A ⊆ B) :
    estimate s y A ≤ estimate s y B := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    (Nat.cast_nonneg _)
  by_cases ha : y i j ∈ A
  · simp [ha,h ha]
  simp only [if_neg ha]
  split <;> norm_num

lemma estimate_measurable (s : Finset (Fin n)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun y : Reservoir n k => estimate s y A) := by
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  exact Measurable.ite (hA.preimage ((measurable_pi_apply j).comp (measurable_pi_apply i)))
    measurable_const measurable_const

lemma groupMass_mono (P : Instance n) (s : Finset (Fin n)) {A B : Set ℝ} (h : A ⊆ B) :
    groupMass P s A ≤ groupMass P s B :=
  Finset.sum_le_sum fun _ _ => measureReal_mono h

lemma groupMass_nonneg (P : Instance n) (s : Finset (Fin n)) (A : Set ℝ) :
    0 ≤ groupMass P s A := Finset.sum_nonneg fun _ _ => measureReal_nonneg

lemma centered_product_bound {ι : Type} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) {A : Set ℝ} (hA : MeasurableSet A) :
    let X := fun i (u : ι → ℝ) => centeredIndicator A ((μ i).real A) (u i)
    let p := ∑ i ∈ s, (μ i).real A
    Integrable (fun u => (∑ i ∈ s, X i u)^4) (Measure.pi μ) ∧
    (∫ u, (∑ i ∈ s, X i u)^4 ∂Measure.pi μ) ≤ p + 3*p^2 := by
  intro X p
  have hm (i : ι) := centeredIndicator_measurable hA ((μ i).real A)
  have hm' (i : ι) : Measurable (X i) := (hm i).comp (measurable_pi_apply i)
  have hb (i : ι) : ∀ᵐ u ∂Measure.pi μ, |X i u| ≤ 1 :=
    Filter.Eventually.of_forall fun u =>
      centeredIndicator_abs_le_one A measureReal_nonneg measureReal_le_one (u i)
  have hInt (i : ι) (j : ℕ) :
      (∫ u, X i u ^ j ∂Measure.pi μ) = ∫ x, centeredIndicator A ((μ i).real A) x ^ j ∂μ i := by
    have he := integral_map (μ:=Measure.pi μ) (measurable_pi_apply i).aemeasurable
      ((hm i).pow_const j).aestronglyMeasurable
    rw [(measurePreserving_eval μ i).map_eq] at he
    exact he.symm
  refine ⟨integrable_finsetSum_pow_of_bound s X hm' hb 4,?_⟩
  refine centered_sum_fourthMoment s X (fun i => (μ i).real A) hm'
    (iIndepFun_pi (fun i => (hm i).aemeasurable)) hb ?_ (fun _ => measureReal_nonneg) ?_ ?_
  · intro i
    simpa only [pow_one,centeredIndicator_mean hA] using hInt i 1
  · intro i
    rw [hInt i 2,centeredIndicator_secondMoment hA]
    exact sub_le_self _ (sq_nonneg _)
  intro i
  rw [hInt i 4]
  exact centeredIndicator_fourthMoment_le hA

lemma group_event_fourth (P : Instance n) (s : Finset (Fin n)) {A : Set ℝ}
    (hA : MeasurableSet A) (hk : 1 ≤ k) :
    let p := groupMass P s A
    Integrable (fun y => (estimate s y A - p)^4) (P.reservoirLaw k) ∧
    (∫ y, (estimate s y A - p)^4 ∂P.reservoirLaw k) ≤ (p + 3*p^2) / k^2 := by
  intro p
  let μ := fun i : Fin n × Fin k => P.law i.1
  let u := s ×ˢ (Finset.univ : Finset (Fin k))
  let Z := fun w : (Fin n × Fin k) → ℝ =>
    ∑ i ∈ u, centeredIndicator A ((μ i).real A) (w i)
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk'
  have hp : 0 ≤ p := groupMass_nonneg _ _ _
  have hZ : Measurable Z := Finset.measurable_fun_sum _ fun i _ =>
    (centeredIndicator_measurable hA _).comp (measurable_pi_apply i)
  have he (y : Reservoir n k) :
      estimate s y A - p = Z (reservoirCoordinates y) / k := by
    unfold Z u
    rw [Finset.sum_product]
    simp only [centeredIndicator,μ,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    change estimate s y A - p =
      ((∑ i ∈ s, ∑ j, if y i j ∈ A then (1:ℝ) else 0) - k*p) / k
    rw [sub_div,mul_div_cancel_left₀ _ hk0.ne']
    rfl
  have hh : (∑ i ∈ u, (μ i).real A) = (k:ℝ)*p := by
    unfold u
    rw [Finset.sum_product]
    simp only [μ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    rfl
  obtain ⟨hi,hb⟩ := centered_product_bound μ u hA
  rw [hh] at hb
  have hmp := P.reservoirCoordinates_measurePreserving k
  have hmap := integral_map (μ:=P.reservoirLaw k) hmp.measurable.aemeasurable
    (hZ.pow_const 4).aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  simp_rw [he, div_pow]
  refine ⟨(hmp.integrable_comp_of_integrable hi).div_const _,?_⟩
  rw [integral_div,← hmap]
  refine (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (k:ℝ)^4)).trans ?_
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hk' hp]

theorem group_event_bad (P : Instance n) (s : Finset (Fin n)) {A : Set ℝ}
    (hA : MeasurableSet A) (hk : 1 ≤ k) {d : ℝ} (hd : 0 < d) :
    let p := groupMass P s A
    (P.reservoirLaw k).real {y | d < |estimate s y A - p|} ≤
      (p + 3*p^2)/(k^2*d^4) := by
  intro p
  obtain ⟨hi,hb⟩ := group_event_fourth P s hA hk
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => pow_nonneg (sq_nonneg _) 2)
    (show Integrable (fun y => ((estimate s y A-p)^2)^2) (P.reservoirLaw k) from by
      simpa only [← pow_mul] using hi) (d^4)
  have hu : {y : Reservoir n k | d < |estimate s y A-p|} ⊆
      {y | d^4 ≤ ((estimate s y A-p)^2)^2} := by
    intro y hy
    change d^4 ≤ ((estimate s y A-p)^2)^2
    have h2 := pow_le_pow_left₀ hd.le (le_of_lt hy) 2
    rw [sq_abs] at h2
    exact pow_le_pow_left₀ (sq_nonneg _) h2 2 |>.trans' (by ring_nf; exact le_rfl)
  rw [show (p+3*p^2)/((k:ℝ)^2*d^4) = (p+3*p^2)/(k:ℝ)^2/d^4 by ring]
  apply (measureReal_mono hu).trans
  rw [le_div_iff₀ (by positivity : 0 < d^4),mul_comm]
  exact h.trans (by simpa only [← pow_mul] using hb)

end FreeOrder.Upper.Grouping
end
