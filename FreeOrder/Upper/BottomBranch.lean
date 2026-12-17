import FreeOrder.Upper.BottomFourth

/-! The initial empirical choice between the small-mean and grouped
learners has error probability O(1/k), uniformly over all horizons. -/
open MeasureTheory ProbabilityTheory Set FreeOrder.Model
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Grouping
variable {n k : ℕ} (P : Instance n)

def avg (y : Reservoir n k) (i : Fin n) := (∑ j, y i j)/k

def smallMeans (a : ℝ) (y : Reservoir n k) : Prop :=
  (∑ i, avg y i) ≤ 5 ∧ ∀ i, avg y i ≤ a/2

lemma avg_meas (i : Fin n) : Measurable (fun y : Reservoir n k => avg y i) :=
  (Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).comp (measurable_pi_apply i)).div_const _

lemma smallMeans_meas (a : ℝ) : MeasurableSet {y : Reservoir n k | smallMeans a y} := by
  have he : {y : Reservoir n k | smallMeans a y} =
    {y | (∑ i, avg y i) ≤ 5} ∩ ⋂ i, {y | avg y i ≤ a/2} := by ext; simp [smallMeans]
  rw [he]
  exact (measurableSet_le (Finset.measurable_fun_sum _ (fun i _ => avg_meas i)) measurable_const).inter
    (MeasurableSet.iInter fun i => measurableSet_le (avg_meas i) measurable_const)

def means (i : Fin n) := ∫ x, x ∂P.law i

lemma means_nonneg (i : Fin n) : 0 ≤ means P i := integral_nonneg_of_ae (P.nonnegative i)

variable (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
include hb

lemma mean_unit (i : Fin n) : means P i ≤ 1 := by
  have hi : Integrable id (P.law i) :=
    (P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hb)) i
  have h := integral_mono_ae hi (integrable_const (μ:=P.law i) (1:ℝ)) (hb i)
  simpa [means] using h

lemma centered_mean (i : Fin n) :
    (∫ x, x-means P i ∂P.law i) = 0 ∧
    (∫ x, (x-means P i)^2 ∂P.law i) ≤ means P i := by
  have hi : Integrable (fun x => x) (P.law i) :=
    (P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hb)) i
  have hhi := hi.const_mul (1 - 2*means P i)
  constructor
  · rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  have hdom (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
      (x-means P i)^2 ≤ (1-2*means P i)*x + (means P i)^2 := by nlinarith
  have hh := integral_mono_of_nonneg (μ:=P.law i) (f:=fun x => (x-means P i)^2)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hhi.add (integrable_const ((means P i)^2)))
    (by filter_upwards [P.nonnegative i,hb i] with x hx hu; exact hdom x hx hu)
  simp only [Pi.add_apply] at hh
  rw [integral_add hhi (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul] at hh
  change _ ≤ (1-2*means P i)*means P i + (means P i)^2 at hh
  linarith only [hh,sq_nonneg (means P i)]

lemma group_mean_mse (s : Finset (Fin n)) (hk : 1 ≤ k) :
    let M := ∑ i ∈ s, means P i
    Integrable (fun y => ((∑ i ∈ s, avg y i) - M)^2) (P.reservoirLaw k) ∧
    (∫ y, ((∑ i ∈ s, avg y i) - M)^2 ∂P.reservoirLaw k) ≤ M/k := by
  intro M
  let μ := fun i : Fin n × Fin k => P.law i.1
  let u := s ×ˢ (Finset.univ : Finset (Fin k))
  let X := fun (i : Fin n × Fin k) (w : (Fin n × Fin k) → ℝ) => w i - means P i.1
  let Z := fun w => ∑ i ∈ u, X i w
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hm (i : Fin n × Fin k) : Measurable (X i) := (measurable_pi_apply i).sub measurable_const
  have hZ : Measurable Z := Finset.measurable_fun_sum _ fun i _ => hm i
  have hB (i : Fin n × Fin k) : ∀ᵐ w ∂Measure.pi μ, |X i w| ≤ 1 := by
    have he := (measurePreserving_eval μ i).quasiMeasurePreserving
    filter_upwards [he.ae (P.nonnegative i.1),he.ae (hb i.1)] with w hw hw'
    change |w i-means P i.1| ≤ 1
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (means_nonneg P _)).trans hw',
      (sub_le_self _ hw).trans (mean_unit P hb _)⟩
  have hint (i : Fin n × Fin k) (j : ℕ) : (∫ w, X i w ^ j ∂Measure.pi μ) =
      ∫ x, (x-means P i.1)^j ∂P.law i.1 := by
    have he := integral_map (μ:=Measure.pi μ) (measurable_pi_apply i).aemeasurable
      (((measurable_id (α:=ℝ)).sub (measurable_const (a:=means P i.1))).pow_const j).aestronglyMeasurable
    rw [(measurePreserving_eval μ i).map_eq] at he
    exact he.symm
  have h2 (i : Fin n × Fin k) : (∫ w, X i w ^ 2 ∂Measure.pi μ) ≤ means P i.1 :=
    (hint i 2).trans_le (centered_mean P hb i.1).2
  have h4 (i : Fin n × Fin k) : (∫ w, X i w ^ 4 ∂Measure.pi μ) ≤ means P i.1 := by
    have hh := integrable_pow_of_bound (hm i) zero_le_one (hB i)
    refine le_trans (integral_mono_ae (hh 4) (hh 2) ?_) (h2 i)
    filter_upwards [hB i] with w hw
    have hs := (sq_le_one_iff_abs_le_one _).mpr hw
    nlinarith only [mul_le_of_le_one_right (sq_nonneg (X i w)) hs]
  have hsum := (centered_sum_moment_bounds u X (fun i => means P i.1) hm
    (iIndepFun_pi (μ:=μ) (X:=fun i x => x - means P i.1)
      (fun _ => (measurable_id.sub measurable_const).aemeasurable))
    hB (fun i => by simpa only [pow_one,(centered_mean P hb i.1).1] using hint i 1)
    (fun _ => means_nonneg P _) h2 h4).1
  have he (y : Reservoir n k) : (∑ i ∈ s, avg y i) - M = Z (reservoirCoordinates y) / k := by
    unfold Z u X
    rw [Finset.sum_product]
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum]
    rw [sub_div,mul_div_cancel_left₀ _ hk0.ne',Finset.sum_div]
    rfl
  have hh : (∑ i ∈ u, means P i.1) = k*M := by
    unfold u
    rw [Finset.sum_product]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    rfl
  rw [hh] at hsum
  have hi := integrable_finsetSum_pow_of_bound u X hm hB 2
  have hmp := P.reservoirCoordinates_measurePreserving k
  have hmap := integral_map (μ:=P.reservoirLaw k) hmp.measurable.aemeasurable
    (hZ.pow_const 2).aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  simp_rw [he, div_pow]
  refine ⟨(hmp.integrable_comp_of_integrable hi).div_const _,?_⟩
  rw [integral_div,← hmap]
  exact (div_le_div_of_nonneg_right hsum (sq_nonneg (k:ℝ))).trans_eq (by field_simp)


def meanFailure (s : Finset (Fin n)) (t : ℝ) : Set (Reservoir n k) :=
  {y | t ≤ |(∑ i ∈ s, avg y i) - ∑ i ∈ s, means P i|}

omit hb in
lemma meanFailure_meas (s : Finset (Fin n)) (t : ℝ) :
    MeasurableSet (meanFailure (k:=k) P s t) :=
  measurableSet_le measurable_const (continuous_abs.measurable.comp
    ((Finset.measurable_fun_sum _ (fun i _ => avg_meas i)).sub measurable_const))

lemma meanFailure_bound (s : Finset (Fin n)) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    (P.reservoirLaw k).real (meanFailure P s t) ≤ (∑ i ∈ s, means P i) / k / t^2 := by
  obtain ⟨hi,hu⟩ := group_mean_mse P hb s hk
  have hh := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi (t^2)
  rw [le_div_iff₀ (by positivity : 0 < t^2),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)).trans (hh.trans hu)
  intro y hy
  have h := pow_le_pow_left₀ ht.le (show t ≤ |(∑ i ∈ s, avg y i) - ∑ i ∈ s, means P i| from hy) 2
  rwa [sq_abs] at h

theorem branch_selection (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    ∃ F : Set (Reservoir n k), MeasurableSet F ∧ (P.reservoirLaw k).real F ≤
      (6 + 96/a^2)/k ∧ ∀ y ∉ F,
      (smallMeans a y → P.totalFirstMoment ≤ 6 ∧ ∀ i, means P i ≤ a) ∧
      (¬ smallMeans a y → 4 ≤ P.totalFirstMoment ∨ ∃ i, a/4 ≤ means P i) := by
  let S := P.totalFirstMoment
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hs : (∑ i, means P i) = S := rfl
  rcases le_or_gt S 6 with hS|hS
  · let A := meanFailure (k:=k) P Finset.univ 1
    let D := fun i => meanFailure (k:=k) P {i} (a/4)
    have hD : (P.reservoirLaw k).real (⋃ i, D i) ≤ 96/a^2/k := by
      refine (measureReal_iUnion_fintype_le D).trans ?_
      have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
        meanFailure_bound P hb {i} hk (show 0 < a/4 by positivity))
      simp only [Finset.sum_singleton,← Finset.sum_div,hs] at h
      refine h.trans ?_
      exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hS hk'.le)
        (sq_nonneg _)).trans_eq (by ring)
    have hA : (P.reservoirLaw k).real A ≤ 6/k := by
      have h := meanFailure_bound P hb Finset.univ hk zero_lt_one
      rw [hs,one_pow,div_one] at h
      exact h.trans (div_le_div_of_nonneg_right hS hk'.le)
    refine ⟨A ∪ ⋃ i, D i,(meanFailure_meas _ _ _).union
      (MeasurableSet.iUnion fun _ => meanFailure_meas _ _ _),?_,?_⟩
    · exact (measureReal_union_le _ _).trans ((add_le_add hA hD).trans_eq (by ring))
    intro y hy
    have hsum : |(∑ i, avg y i)-S| < 1 :=
      lt_of_not_ge fun h => hy (Or.inl h)
    have hsingle (i : Fin n) : |avg y i - means P i| < a/4 := by
      have h : y ∉ D i := fun h => hy (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
      simpa [D,meanFailure] using h
    constructor
    · intro h
      exact ⟨hS,fun i => by linarith only [h.2 i,(abs_lt.mp (hsingle i)).1,ha]⟩
    intro h
    by_contra! he
    apply h
    exact ⟨by have he1 : S < 4 := he.1; linarith only [he1,(abs_lt.mp hsum).2],
      fun i => by linarith only [he.2 i,(abs_lt.mp (hsingle i)).2]⟩
  · refine ⟨meanFailure P Finset.univ (S-5),meanFailure_meas _ _ _,?_,?_⟩
    · have h := meanFailure_bound P hb Finset.univ hk (show 0 < S-5 by linarith)
      rw [hs] at h
      refine h.trans (le_trans (b:=6/(k:ℝ)) ?_ (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) hk'.le))
      rw [show S/k/(S-5)^2 = S/(S-5)^2/k by ring]
      apply div_le_div_of_nonneg_right _ hk'.le
      rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < S-5))]
      nlinarith only [hS,sq_nonneg (S-6)]
    intro y hy
    refine ⟨?_,fun _ => Or.inl (by change 4 ≤ S; linarith)⟩
    intro h
    apply False.elim
    apply hy
    change S-5 ≤ |(∑ i, avg y i) - S|
    exact le_trans (by linarith only [h.1]) (neg_le_abs _)

end FreeOrder.Upper.Grouping
end
