import FreeOrder.FullInfo.Margin

/-! A uniform separating inequality for the simultaneous score vector. -/
noncomputable section
open MeasureTheory FreeOrder.Model FreeOrder.FullInfo Set Finset Cert.RealBridge Cert.Path
open scoped Classical
namespace FreeOrder.Upper

variable {n : ℕ} {a L α : ℝ}

def capOnly (n : ℕ) : Plan n Unit where
  rank _ := Equiv.refl _
  earlier i j := by by_cases h : i < j <;> simp [h]
  accept _ x i := 1 ≤ x i
  observable _ i _ _ he := by rw [he i le_rfl]
  measurable i := measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_fst)

def compatible (π : Plan n Unit) : Prop :=
  π.TakesCap 1 ∧ (∀ s x i, x i = 0 → ¬ π.accept s x i)

lemma capOnly_compatible : compatible (capOnly n) :=
  ⟨fun _ _ _ h => h,fun _ _ _ h => by change ¬ (1:ℝ) ≤ _; rw [h]; norm_num⟩

lemma capOnly_reach (P : Instance n) (i : Fin n) (hP : Integrable Instance.maximum P.valuesLaw) :
    1-P.expectedMaximum ≤ (capOnly n).reachProbability P (Measure.dirac ()) i := by
  let s := {x : Values n | 1 ≤ Instance.maximum x}
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall Instance.maximum_nonnegative) hP 1
  rw [one_mul] at h
  have hp : (P.valuesLaw.prod (Measure.dirac ())).real
      (sᶜ ×ˢ (univ : Set Unit)) = 1-P.valuesLaw.real s := by
    rw [← probReal_compl_eq_one_sub (show MeasurableSet s from
      measurableSet_le measurable_const Instance.measurable_maximum)]
    simp [measureReal_def,Measure.prod_prod]
  refine (sub_le_sub_left h 1).trans (hp.symm.trans_le (measureReal_mono ?_))
  intro z hz j _ hj
  exact hz.1 (le_trans hj (Instance.le_maximum z.1 j))

lemma plan_nonneg (P : Instance n) (π : Plan n Unit) :
    0 ≤ π.payoff P (Measure.dirac ()) := by
  apply integral_nonneg_of_ae
  filter_upwards [(measurePreserving_fst (μ:=P.valuesLaw) (ν:=Measure.dirac ())).quasiMeasurePreserving.ae
    P.ae_nonnegative] with z hz
  apply sum_nonneg
  intro i _
  by_cases h : z ∈ π.selected i
  · rw [Set.indicator_of_mem h]; exact hz i
  · rw [Set.indicator_of_notMem h]

def margin (a : ℝ) := min (1/100) (heavyMargin a/2)

theorem margin_pos (ha : 0 < a) : 0 < margin a :=
  lt_min (by norm_num) (half_pos (heavyMargin_pos ha))

def score (P : Instance n) (C : ℝ) (π : Plan n Unit) : Option (Fin n) → ℝ
  | none => π.payoff P (Measure.dirac ()) - C * P.expectedMaximum
  | some i => π.reachProbability P (Measure.dirac ()) i - C

lemma by_weight (P : Instance n) (π : Plan n Unit) (C : ℝ)
    (w : Option (Fin n) → ℝ) :
    (∑ j, w j * score P C π j) =
    w none * (π.payoff P (Measure.dirac ()) - C * P.expectedMaximum) +
    ∑ i, w (some i) * (π.reachProbability P (Measure.dirac ()) i - C) := by
  rw [Fintype.sum_option]
  rfl

theorem weighted_scores [Nontrivial (Fin n)] (P : Instance n)
    (hα : Params α) (hload : loadEstimate α)
    (ha : 0 < a) (hL : 1 ≤ L) (hcount : P.positiveCount ≤ L)
    (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (hM : P.expectedMaximum ≤ 6/1000)
    (hclass : 4 ≤ P.totalFirstMoment ∨ ∃ i, a ≤ ∫ x, x ∂P.law i)
    (w : Option (Fin n) → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ π : Plan n Unit, compatible π ∧
      (∑ j, w j) * (margin a/L) ≤ ∑ j, w j * score P (γ α) π j := by
  let u := w none
  let W := ∑ i, w (some i)
  have he : ∑ j, w j = u+W := Fintype.sum_option _
  have hu : 0 ≤ u := hw none
  have hW : 0 ≤ W := sum_nonneg fun i _ => hw _
  have hγ : γ α ≤ 3/4 := (div_le_iff₀ (add_pos zero_lt_one hα.pos)).mpr
    (by linarith only [hα.lo])
  rw [he]
  rcases le_or_gt u (9*W) with hlo|hhi
  · let π := capOnly n
    refine ⟨π,capOnly_compatible,?_⟩
    rw [by_weight]
    have hR (i : Fin n) : 24/100 ≤ π.reachProbability P (Measure.dirac ()) i - γ α := by
      have h := capOnly_reach P i (P.integrable_maximum_of_bounded hb)
      unfold π
      linarith only [h,hM,hγ]
    have hsum := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (hR i) (hw (some i)))
    rw [← sum_mul] at hsum
    have hpay : -(6/1000) ≤ π.payoff P (Measure.dirac ()) - γ α * P.expectedMaximum := by
      linarith only [plan_nonneg P π,hM,mul_le_of_le_one_left P.expectedMaximum_nonnegative (Cert.Order.γle hα)]
    have hm : margin a/L ≤ 1/100 := (div_le_self (margin_pos ha).le hL).trans (min_le_left _ _)
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hpay hu) hsum)
    change _ ≤ u * _ + W * _
    linarith only [hlo,hW,mul_le_mul_of_nonneg_left hm (add_nonneg hu hW)]
  have hup : 0 < u := lt_of_le_of_lt (by positivity) hhi
  let c := fun i => w (some i) / u
  have hc (i : Fin n) : 0 ≤ c i := div_nonneg (hw _) hup.le
  have hcu : (∑ i, c i) ≤ 1/9 := by
    unfold c
    rw [← sum_div,div_le_iff₀ hup]
    change W ≤ _
    linarith
  obtain ⟨π,hcap,hz,hpay⟩ := weighted_heavy P hα hload ha hL hcount hb hM hclass hc hcu
  refine ⟨π,⟨hcap,hz⟩,?_⟩
  rw [by_weight]
  have heq : (∑ i, w (some i)*(π.reachProbability P (Measure.dirac ()) i-γ α)) =
      u*((∑ i, π.reachProbability P (Measure.dirac ()) i*c i) - γ α * ∑ i, c i) := by
    rw [Finset.mul_sum,← sum_sub_distrib,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by unfold c; field_simp
  rw [heq]
  unfold bonusPay at hpay
  have hmargin : (u+W)*(margin a/L) ≤ u*(heavyMargin a/L) := by
    have ht : margin a/L ≤ heavyMargin a/2/L :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)
    have hm : 0 ≤ margin a/L := div_nonneg (margin_pos ha).le (by linarith)
    have he' : heavyMargin a/2/L = heavyMargin a/L/2 := by ring
    rw [he'] at ht
    linarith only [mul_le_mul_of_nonneg_right (show W ≤ u by linarith) hm,
      mul_le_mul_of_nonneg_left ht hu]
  change _ ≤ u * _ + _
  linarith only [hmargin,mul_le_mul_of_nonneg_left hpay hu]

end FreeOrder.Upper
end
