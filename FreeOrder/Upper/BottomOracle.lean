import FreeOrder.Upper.HeavyScore
import FreeOrder.Upper.BottomAuxiliary
import FreeOrder.Upper.BottomGrid

/-! Recognize the weighted oracle's decisions as upper cuts. This allows
the very same oracle to be used in the empirical score comparison. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.FullInfo Cert.Order
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots
variable {n : ℕ}

def UpperPlan (π : FreeOrder.Model.Plan n Unit) : Prop :=
  ∃ R : Rule n, (∀ i, Grouping.PositiveCut (R.take i)) ∧
    (∀ i j, π.rank () i < π.rank () j ↔ R.time i < R.time j) ∧
    ∀ x i, π.accept () x i ↔ x i ∈ R.take i

theorem threshold_upper (o : List (Fin n)) (ho : Full o) (v : ℕ → ℝ)
    (hc : compatible (thresholdPlan o ho v)) : UpperPlan (thresholdPlan o ho v) := by
  let π := thresholdPlan o ho v
  have he (i : Fin n) (x : ℝ) : π.accept () (fun _ => x) i ↔ v (o.idxOf i+1) < x := Iff.rfl
  have hn (i : Fin n) : 0 ≤ v (o.idxOf i+1) := le_of_not_gt
    (fun h => hc.2 () (fun _ => 0) i rfl ((he i 0).mpr h))
  let R : Rule n := {
    time := fun i => ((π.rank () i).val : ℝ)
    inj := fun i j h => (π.rank ()).injective (Fin.ext (Nat.cast_injective (R:=ℝ) h))
    take := fun i => Ioi (v (o.idxOf i+1))
    measurable := fun _ => measurableSet_Ioi
    positive := fun i => Ioi_subset_Ioi (hn i)
    cap := fun i x hx => (he i x).mp (hc.1 () (fun _ => x) i hx) }
  refine ⟨R,fun i => ⟨R.positive i,isUpperSet_Ioi _⟩,?_,fun _ _ => Iff.rfl⟩
  intro i j
  change (π.rank () i).val < (π.rank () j).val ↔
    ((π.rank () i).val:ℝ) < ((π.rank () j).val:ℝ)
  exact Nat.cast_lt.symm

lemma cap_upper (n : ℕ) : UpperPlan (capOnly n) := by
  let R : Rule n := {
    time := fun i => (i.val : ℝ)
    inj := fun i j h => Fin.ext (Nat.cast_injective (R:=ℝ) h)
    take := fun _ => Ici 1
    measurable := fun _ => measurableSet_Ici
    positive := fun _ x h => show (0:ℝ) < x from zero_lt_one.trans_le h
    cap := fun _ _ h => h }
  refine ⟨R,fun i => ⟨R.positive i,isUpperSet_Ici _⟩,?_,fun _ _ => Iff.rfl⟩
  intro i j
  change i.val < j.val ↔ (i.val:ℝ) < (j.val:ℝ)
  exact Nat.cast_lt.symm

theorem upper_realization {π : FreeOrder.Model.Plan n Unit} (hπ : UpperPlan π) :
    ∃ R : Rule n, (∀ i, Grouping.PositiveCut (R.take i)) ∧
      ∀ P : Instance n, ∀ C : ℝ, score P C (baseSchedule R).plan = score P C π := by
  obtain ⟨R,hcut,hr,ht⟩ := hπ
  let σ := (baseSchedule R).plan
  have he (i j : Fin n) : σ.rank () i < σ.rank () j ↔ π.rank () i < π.rank () j := by
    rw [hr,(baseSchedule R).earlier_iff]
    exact ⟨fun h => h.elim id (fun he => ((ne_of_lt he.2) (R.inj he.1)).elim),Or.inl⟩
  have ha (i : Fin n) (s : Unit) (x : Values n) : σ.accept s x i ↔ π.accept s x i := by
    cases s; exact (ht x i).symm
  have hre (i : Fin n) (s : Unit) (x : Values n) : σ.reaches s x i ↔ π.reaches s x i := by
    cases s
    simp only [FreeOrder.Model.Plan.reaches,he,ha]
  have hreach (i : Fin n) : σ.reached i = π.reached i := by
    ext z
    exact hre i z.2 z.1
  have hsel (i : Fin n) : σ.selected i = π.selected i := by
    ext z
    exact and_congr (hre i z.2 z.1) (ha i z.2 z.1)
  have hrew : σ.reward = π.reward := by
    funext z
    simp only [FreeOrder.Model.Plan.reward,hsel]
  refine ⟨R,hcut,?_⟩
  intro P C
  change score P C σ = _
  funext i
  cases i <;> simp [score,FreeOrder.Model.Plan.payoff,FreeOrder.Model.Plan.reachProbability,hrew,hreach]


open ProbabilityTheory Cert.Path Cert.RealBridge Finset
theorem bonus_upper_plan (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (o : List (Fin n)) (ho : Full o)
    (hcap : P.expectedMaximum + ∑ i, c i < 1) :
    ∃ π : FreeOrder.Model.Plan n Unit, π.TakesCap 1 ∧
      (∀ s x i, x i = 0 → ¬π.accept s x i) ∧
      UpperPlan π ∧ bonusPay P c π = evaluate (offerStep P c) o := by
  let T := offerStep P c
  let v := fun m => evaluate T (o.drop m)
  have hi := P.integrable_coordinate_of_maximum hP
  have hs (i : Fin n) (x : ℝ) : x ≤ T i x :=
    (priceOption hi i x).trans (le_add_of_nonneg_right (hc i))
  have hv (m : ℕ) : v m ≤ evaluate T o := by
    have h := extendOrder hs (o.take m) (o.drop m)
    rw [List.take_append_drop] at h
    exact h
  have hcomp : compatible (thresholdPlan o ho v) := by
    constructor
    · intro s x i hx
      exact (hv (o.idxOf i+1)).trans_lt
        ((bonus_upper P hP hc o ho).trans_lt (hcap.trans_le hx))
    · intro s x i hx
      change ¬ v (o.idxOf i+1) < x i
      rw [hx]
      exact not_lt_of_ge (Split.eval_nonneg hi hc _)

  exact ⟨_,hcomp.1,hcomp.2,threshold_upper o ho v hcomp,realize_bonus P hP c o ho⟩

variable {n : ℕ} [Nontrivial (Fin n)] {a L α : ℝ} {c : Fin n → ℝ}

theorem weighted_heavy_cut (P : Instance n) (hα : Params α) (hload : loadEstimate α)
    (ha : 0 < a) (hL : 1 ≤ L) (hcount : P.positiveCount ≤ L)
    (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (hM : P.expectedMaximum ≤ 6/1000)
    (hclass : 4 ≤ P.totalFirstMoment ∨ ∃ i, a ≤ ∫ x, x ∂P.law i)
    (hc : ∀ i, 0 ≤ c i) (hcost : (∑ i, c i) ≤ 1/9) :
    ∃ π : FreeOrder.Model.Plan n Unit, π.TakesCap 1 ∧
      (∀ s x i, x i = 0 → ¬π.accept s x i) ∧ UpperPlan π ∧
      γ α*(P.expectedMaximum + ∑ i, c i) + heavyMargin a/L ≤ bonusPay P c π := by
  haveI : NeZero n := ⟨by
    intro he
    subst n
    exact Fin.elim0 (Classical.arbitrary (Fin 0))⟩
  have hn := P.integrable_maximum_of_bounded hb
  let X := fun i (x : Values n) => x i
  let μ := P.valuesLaw
  have hm (i : Fin n) : Measurable (X i) := measurable_pi_apply _
  have hi (i : Fin n) : Integrable (X i) μ := P.integrable_coordinate_of_maximum hn i
  have hnn (i : Fin n) : ∀ᵐ x ∂μ, 0 ≤ X i x := P.ae_nonnegative.mono fun _ h => h i
  have hind : iIndepFun X μ :=
    iIndepFun_pi (μ:=P.law) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hcap : P.expectedMaximum + ∑ i, c i < 1 := by linarith
  have hmean (i : Fin n) : (∫ x, X i x ∂μ) = ∫ x, x ∂P.law i := P.integral_coordinate i
  have hsum : (∑ i, ∫ x, X i x ∂μ) = P.totalFirstMoment :=
    Finset.sum_congr rfl fun i _ => hmean i
  have hprop : (∫ x, prophet X x ∂μ) = P.expectedMaximum := prophet_eq_expectation P
  have hp (i : Fin n) : Split.positive μ X i = (P.law i).real (Ioi 0) := by
    change P.valuesLaw.real ((fun x => x i) ⁻¹' Ioi 0) = _
    rw [← map_measureReal_apply (measurable_pi_apply i) measurableSet_Ioi,
      show P.valuesLaw.map (fun x => x i) = P.law i from (measurePreserving_eval P.law i).map_eq]
  have hcnt : (∑ i, Split.positive μ X i) ≤ L := by simp_rw [hp]; exact hcount
  have sufficient (o : List (Fin n)) (ho : Full o)
      (hv : γ α*(P.expectedMaximum + ∑ i, c i) + heavyMargin a/L ≤ evaluate (offerStep P c) o) :
      ∃ π : FreeOrder.Model.Plan n Unit, π.TakesCap 1 ∧
        (∀ s x i, x i = 0 → ¬π.accept s x i) ∧ UpperPlan π ∧
        γ α*(P.expectedMaximum + ∑ i, c i) + heavyMargin a/L ≤ bonusPay P c π := by
    obtain ⟨π,hπ,hz,hup,hpay⟩ := bonus_upper_plan P hn hc o ho hcap
    exact ⟨π,hπ,hz,hup,hv.trans_eq hpay.symm⟩
  rcases le_or_gt 4 P.totalFirstMoment with hhigh|hlow
  · obtain ⟨o,ho,hv⟩ := Split.large_sum hα hload hm hi hnn hind hc hL hcnt
    dsimp only [Split.mean] at hv
    rw [hprop,hsum] at hv
    apply sufficient o ho
    refine le_trans (add_le_add le_rfl ?_) hv
    have hγ : γ α ≤ 3/4 := (div_le_iff₀ (add_pos zero_lt_one hα.pos)).mpr
      (by linarith only [hα.lo])
    have h₀ := mul_le_mul_of_nonneg_left hhigh (sub_nonneg.mpr (γle hα))
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add hM hcost) (γpos hα).le
    have hL' := zero_lt_one.trans_le hL
    rw [div_le_div_iff₀ hL' (by positivity : 0 < 2*L)]
    have h₂ : 2*heavyMargin a ≤ (1-γ α)*P.totalFirstMoment/2 -
        γ α*(P.expectedMaximum + ∑ i, c i) := by
      linarith only [h₀,h₁,hγ,show heavyMargin a ≤ 1/8 from min_le_left _ _]
    linarith only [mul_le_mul_of_nonneg_right h₂ hL'.le]
  obtain ⟨i,hi'⟩ := hclass.resolve_left (not_le.mpr hlow)
  obtain ⟨o,ho,hv⟩ := bounded_large_mean hα hload hc hm hi hnn hind (hsum.trans_le hlow.le) i
    ((measurePreserving_eval P.law i).quasiMeasurePreserving.ae (hb i)) ha
    (hi'.trans_eq (hmean i).symm)
  rw [hprop,show -8*(4:ℝ) = -32 by norm_num] at hv
  exact sufficient o ho ((add_le_add le_rfl ((div_le_self (heavyMargin_pos ha).le hL).trans
    (min_le_right _ _))).trans hv)


theorem weighted_scores_cut (P : Instance n)
    (hα : Params α) (hload : loadEstimate α)
    (ha : 0 < a) (hL : 1 ≤ L) (hcount : P.positiveCount ≤ L)
    (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (hM : P.expectedMaximum ≤ 6/1000)
    (hclass : 4 ≤ P.totalFirstMoment ∨ ∃ i, a ≤ ∫ x, x ∂P.law i)
    (w : Option (Fin n) → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ π : FreeOrder.Model.Plan n Unit, compatible π ∧ UpperPlan π ∧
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
    refine ⟨π,capOnly_compatible,cap_upper n,?_⟩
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
  obtain ⟨π,hcap,hz,hupc,hpay⟩ := weighted_heavy_cut P hα hload ha hL hcount hb hM hclass hc hcu
  refine ⟨π,⟨hcap,hz⟩,hupc,?_⟩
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


end FreeOrder.Upper.Slots
end
