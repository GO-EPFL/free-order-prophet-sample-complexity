import FreeOrder.Upper.BottomPilotAverage
import FreeOrder.Upper.BranchClosure

/-! The small-mean learner under a one-pilot, one-deployment estimate.
The statement quantifies over a single experiment before the true laws
are fixed. No exceptional set is used in the learner's definition. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small

variable {n m q : ℕ} {A : Type} [MeasurableSpace A]
variable {C η c K κ a δ : ℝ}

lemma pilot_square [NeZero m] (P : Instance n) :
    Integrable (fun y => (pilotError P y)^2) (P.reservoirLaw m) := by
  let f := fun (a : Reservoir n m) (t : ℝ) => (absErr P a t)^2
  have hf : Integrable (Function.uncurry f) ((P.reservoirLaw m).prod timeLaw) := by
    refine Integrable.of_bound ((measurable_absErr P).pow_const 2).aestronglyMeasurable
      ((n:ℝ)^2) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (absErr_bound P z.1 z.2) 2
  have hsm : StronglyMeasurable (fun a : Reservoir n m => pilotError P a) :=
    (measurable_absErr P).stronglyMeasurable.integral_prod_right'
  apply hf.integral_prod_left.mono' (hsm.measurable.pow_const 2).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact integrated_square P y

def firstCost (δ η c K : ℝ) := 6*(sensitivity c K + 2/δ^2) + fee η c K

lemma target_le (P : Instance n) (hP : domain P m) (hC : C ≤ 1) (i : Option (Fin n)) :
    target P C i ≤ 1 := by
  cases i with
  | none =>
    exact (mul_le_of_le_one_left P.expectedMaximum_nonnegative hC).trans
      (hP.2.2.1.trans (by norm_num))
  | some _ => exact hC

lemma premium_le (P : Instance n) (hκ : 0 < κ) (hs : κ * energy P ≤ 1)
    (i : Option (Fin n)) :
    premium P (κ/2) i ≤ premium P κ i ∧ premium P κ i ≤ 1 := by
  cases i with
  | none => exact ⟨mul_le_mul_of_nonneg_right (half_le_self hκ.le) (energy_nonneg P),hs⟩
  | some _ => exact ⟨le_rfl,zero_le_one⟩

theorem integrated_guarantee (E : Experiment n m q A) (ν : Measure A) [IsProbabilityMeasure ν]
    (r : Index m C) (hm : 1 ≤ m) (hC : C ∈ Icc (0:ℝ) 1) (hη : 0 < η) (hc : 0 < c)
    (hK : 0 < K) (hκ : 0 < κ) (hδ : 0 < δ)
    (P : Instance n) (hP : domain P m) (hmass : P.totalFirstMoment ≤ 6)
    (hs : 2*(K/c^2)*K*energy P ≤ κ/2) (hs' : κ*energy P ≤ 1)
    (hgood : ∀ᵐ y ∂P.reservoirLaw m, pilotError P y ≤ δ → E.GoodPilot ν P C η c K κ y)
    (i : Option (Fin n)) :
    target P C i + premium P (κ/2) i - firstCost δ η c K/m ≤ achievement (E.learner ν r) P i := by
  let u := target P C i + premium P (κ/2) i
  let W := sensitivity c K + 2/δ^2
  haveI : NeZero m := ⟨by omega⟩
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hInt := P.integrable_maximum_of_bounded hP.1
  have hsens : 0 ≤ sensitivity c K := by unfold sensitivity; positivity
  have hfee : 0 ≤ fee η c K / m := by unfold fee biasCost; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have ht : target P C i + premium P κ i ≤ 2 := by
    linarith only [target_le P hP hC.2 i,(premium_le P hκ hs' i).2]
  have hu : u ≤ 2 := (add_le_add le_rfl (premium_le P hκ hs' i).1).trans ht
  have hlo : ∀ᵐ y ∂P.reservoirLaw m,
      u - fee η c K/m - W*(pilotError P y)^2 ≤ E.conditionalValue ν r P i y := by
    filter_upwards [hgood] with y hy
    by_cases h : pilotError P y ≤ δ
    · have hrow := E.good_lower ν P hInt r hm hC hη hc hK hκ hs y (hy h) i ht
      have hle := mul_le_mul_of_nonneg_right
        (show sensitivity c K ≤ W from le_add_of_nonneg_right (by positivity)) (sq_nonneg (pilotError P y))
      unfold u
      exact le_trans (by linarith only [hle]) hrow
    have h₁ : 2 ≤ W*(pilotError P y)^2 := by
      have h₂ := pow_le_pow_left₀ hδ.le (not_le.mp h).le 2
      rw [show W = sensitivity c K + 2/δ^2 from rfl,add_mul]
      refine le_add_of_nonneg_of_le (mul_nonneg hsens (sq_nonneg _)) ?_
      exact (le_of_eq (div_mul_cancel₀ _ (by positivity : δ^2 ≠ 0)).symm).trans
        (mul_le_mul_of_nonneg_left h₂ (by positivity))
    exact (show u - fee η c K/m - W*(pilotError P y)^2 ≤ 0 by linarith only [hu,hfee,h₁]).trans
      (E.conditional_nonneg ν P r i y)
  obtain ⟨hi,he⟩ := E.learner_value ν r P hInt i
  rw [he]
  have hsq := pilot_square (m:=m) P
  have hlow := integral_mono_ae
    ((integrable_const (u-fee η c K/m)).sub (hsq.const_mul W)) hi hlo
  simp only [Pi.sub_apply] at hlow
  rw [integral_sub (integrable_const _) (hsq.const_mul W),integral_const,probReal_univ,
    one_smul,integral_const_mul] at hlow
  have hmse := (pilot_mse (k:=m) P hP.1).trans (div_le_div_of_nonneg_right hmass hm0.le)
  refine le_trans ?_ hlow
  change u - (6*W + fee η c K)/m ≤ _
  rw [add_div,show 6*W/m = W*(6/m) by ring]
  linarith only [mul_le_mul_of_nonneg_left hmse hW]


def LocalEstimate (C : ℝ) : Prop :=
  ∃ q : ℕ, ∃ a κ K c η δ : ℝ, 0 < a ∧ 0 < κ ∧ 0 < K ∧ 0 < c ∧ 0 < η ∧ 0 < δ ∧
    ∀ᶠ m : ℕ in Filter.atTop, ∀ n : ℕ, 1 ≤ n →
      ∃ (A : Type) (_ : MeasurableSpace A) (ν : Measure A) (_ : IsProbabilityMeasure ν)
          (E : Experiment n m q A), ∀ P : Instance n, domain P m → P.totalFirstMoment ≤ 6 →
          (∀ i, means P i ≤ a) →
          ∀ᵐ y ∂P.reservoirLaw m, pilotError P y ≤ δ → E.GoodPilot ν P C η c K κ y

theorem first_rate (hC : C ∈ Icc (1/2:ℝ) (3/4)) (h : LocalEstimate C) : FirstRate C := by
  obtain ⟨q,a,κ,K,c,η,δ,ha,hκ,hK,hc,hη,hδ,hE⟩ := h
  obtain ⟨m₀,h₀⟩ := Filter.eventually_atTop.1 hE
  let B := 2*(K/c^2)*K
  have hB : 0 < B := by unfold B; positivity
  let z := min a (min (1/(κ*6)) ((κ/2)/(B*6)))
  have hz : 0 < z := by unfold z; positivity
  have hza : z ≤ a := min_le_left _ _
  have hz₁ : z ≤ 1/(κ*6) := (min_le_right _ _).trans (min_le_left _ _)
  have hz₂ : z ≤ (κ/2)/(B*6) := (min_le_right _ _).trans (min_le_right _ _)
  have hC' : C ∈ Icc (0:ℝ) 1 := ⟨by linarith only [hC.1],by linarith only [hC.2]⟩
  let U := max (firstCost δ η c K) (2*(max m₀ 4 : ℕ))
  have hU₀ : firstCost δ η c K ≤ U := le_max_left _ _
  have hU₁ : 2*((max m₀ 4 : ℕ):ℝ) ≤ U := le_max_right _ _
  have hU : 0 < U := lt_of_lt_of_le (by positivity) hU₁
  refine ⟨z,κ/2,U,2+2*q,hz,by positivity,hU,by positivity,?_⟩
  intro n m hn hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hh (P : Instance n) (ht : P.totalFirstMoment ≤ 6) (hs : ∀ i, means P i ≤ z) :
      2*(K/c^2)*K*energy P ≤ κ/2 ∧ κ*energy P ≤ 1 := by
    have he := energy_le P ht hz.le hs
    constructor
    · exact (mul_le_mul_of_nonneg_left he hB.le).trans
        (le_trans (le_of_eq (by ring : B*(6*z) = z*(B*6))) ((le_div_iff₀ (by positivity)).mp hz₂))
    exact (mul_le_mul_of_nonneg_left he hκ.le).trans
      (le_trans (le_of_eq (by ring : κ*(6*z) = z*(κ*6))) ((le_div_iff₀ (by positivity)).mp hz₁))
  by_cases hbig : max m₀ 4 ≤ m
  · obtain ⟨A,inst,ν,hν,E,hE'⟩ := h₀ m ((le_max_left _ _).trans hbig) n hn
    obtain ⟨r⟩ := index_exists ((le_max_right _ _).trans hbig) hC
    refine ⟨cost m q,cost_le q m hm,E.learner ν r,E.learner_cap ν r,?_⟩
    intro P hP ht hs
    obtain ⟨he₁,he₂⟩ := hh P ht hs
    have hv (i : Option (Fin n)) : target P C i + premium P (κ/2) i - U/m ≤
        achievement (E.learner ν r) P i :=
      (sub_le_sub_left (div_le_div_of_nonneg_right hU₀ hm0.le) _).trans
        (integrated_guarantee E ν r hm hC' hη hc hK hκ hδ P hP ht he₁ he₂
          (hE' P hP ht (fun i => (hs i).trans hza)) i)
    refine ⟨hv none,?_⟩
    intro i
    simpa only [target,premium,Option.elim_some,add_zero,achievement,result] using hv (some i)
  have hle : 2 ≤ U/m := by
    rw [le_div_iff₀ hm0]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (not_le.mp hbig).le)
      (by norm_num : (0:ℝ) ≤ 2)).trans hU₁
  refine ⟨0,by rw [Nat.cast_zero]; positivity,capLearner n,fun _ _ _ ht => ht,?_⟩
  intro P hP ht hs
  have hp := (premium_le P hκ (hh P ht hs).2 none)
  have hpay : κ/2*energy P ≤ 1 := hp.1.trans hp.2
  have hM : C * P.expectedMaximum ≤ 1 := target_le P hP hC'.2 none
  refine ⟨le_trans ?_ (payoff_nonneg (capLearner n).policy P (dataLaw (capLearner n) P)),?_⟩
  · change C * P.expectedMaximum + κ/2*energy P - U/m ≤ 0
    linarith only [hpay,hle,hM]
  intro i
  exact (show C-U/m ≤ 0 by linarith only [hle,hC'.2]).trans measureReal_nonneg

end FreeOrder.Upper.Small
end
