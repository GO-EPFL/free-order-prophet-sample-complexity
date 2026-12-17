import FreeOrder.Upper.BottomMix
import Mathlib.Algebra.Order.Chebyshev

/-! Combining the two bounded learning tasks. The smaller of their
surpluses survives the pilot error and the extra cap-only coin. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Grouping
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Bottom

variable {n k j m : ℕ} {a b C ρ κ K D : ℝ}

def domain (P : Instance n) (m : ℕ) : Prop :=
    (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) ∧
    1/1000000 ≤ P.expectedMaximum ∧ P.expectedMaximum ≤ 5/1000 ∧
    P.valuesLaw.real {x | Instance.maximum x = 1} ≤ 3/1000 ∧
    P.positiveCount ≤ 2*(1+Real.log (m:ℝ))

def firstTask (C a κ K : ℝ) (m : ℕ) (L : Learner n k) : Prop :=
  L.policy.TakesCap 1 ∧
  ∀ P : Instance n, domain P m → P.totalFirstMoment ≤ 6 → (∀ i, means P i ≤ a) →
    C * P.expectedMaximum + κ * (∑ i, (means P i)^2) - K/m ≤ L.expectedReward P ∧
    ∀ i, C - K/m ≤ L.policy.reachProbability P (dataLaw L P) i

def secondTask (C a ρ K : ℝ) (m : ℕ) (L : Learner n k) : Prop :=
  L.policy.TakesCap 1 ∧
  ∀ P : Instance n, domain P m → (4 ≤ P.totalFirstMoment ∨ ∃ i, a/4 ≤ means P i) →
    C * P.expectedMaximum + ρ/(1+Real.log (m:ℝ)) - K/m ≤ L.expectedReward P ∧
    ∀ i, C + ρ/(1+Real.log (m:ℝ)) - K/m ≤ L.policy.reachProbability P (dataLaw L P) i

def target (P : Instance n) (C : ℝ) (i : Option (Fin n)) := i.elim (C*P.expectedMaximum) (fun _ => C)

def gain (n m : ℕ) : ℝ := min (1/(n:ℝ)) (1/(1+Real.log (m:ℝ)))

theorem size_floor (P : Instance n) (h : domain P m) :
    (1/1000000:ℝ)^2 ≤ (n:ℝ) * (∑ i, (means P i)^2) := by
  have hM := h.2.1.trans (P.expectedMaximum_le_totalFirstMoment (P.integrable_maximum_of_bounded h.1))
  have hs := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=means P)
  rw [Finset.card_univ,Fintype.card_fin] at hs
  exact (pow_le_pow_left₀ (by norm_num) hM 2).trans hs

theorem small_surplus (L : Learner n j) (P : Instance n) (h : domain P m)
    (hsmall : P.totalFirstMoment ≤ 6) (hmean : ∀ i, means P i ≤ a)
    (hL : firstTask C a κ K m L) (hκ : 0 < κ) (hK : 0 < K) (hn : 1 ≤ n)
    (hC : C ≤ 3/4) (hb : 0 < b) (hb1 : b ≤ 1) (hbκ : 2*b ≤ κ*(1/1000000:ℝ)^2)
    (hr : 0 < ρ) (hr' : ρ ≤ b/5) (i : Option (Fin n)) :
    target P C i + ρ*gain n m - K/m ≤ achievement (withCap L (b/n)) P i := by
  have hP := P.integrable_maximum_of_bounded h.1
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hp : b/(n:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hn0).mpr (hb1.trans hn1)⟩
  have hs : ρ*gain n m ≤ b/n/5 := by
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le).trans ?_
    exact (mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ 1/(n:ℝ))).trans_eq (by ring)
  obtain ⟨hpay,hreach⟩ := hL.2 P h hsmall hmean
  rw [withCap_result L P hP hp]
  cases i with
  | none =>
    have hQ := hbκ.trans (mul_le_mul_of_nonneg_left (size_floor P h) hκ.le)
    have hQ' : 2*(b/n) ≤ κ*(∑ i, (means P i)^2) := by
      rw [← mul_div_assoc,div_le_iff₀ hn0]
      exact hQ.trans_eq (by ring)
    have hval : L.expectedReward P ≤ 1 :=
      (L.policy.payoff_le P _ hP).trans (h.2.2.1.trans (by norm_num))
    have hzero := plan_nonneg P (capOnly n)
    change C * P.expectedMaximum + _ - _ ≤ b/n * (capOnly n).payoff P (Measure.dirac ()) +
      (1-b/n)*L.expectedReward P
    linarith only [hs,hpay,hQ',mul_nonneg hp.1 hzero,mul_le_of_le_one_right hp.1 hval,hp.1]
  | some i =>
    have hcap : C+1/5 ≤ (capOnly n).reachProbability P (Measure.dirac ()) i := by
      linarith only [capOnly_reach P i hP,h.2.2.1,hC]
    change C+_ - _ ≤ b/n*(capOnly n).reachProbability P (Measure.dirac ()) i +
      (1-b/n)*L.policy.reachProbability P (dataLaw L P) i
    linarith only [hs,mul_le_mul_of_nonneg_left hcap hp.1,
      mul_le_mul_of_nonneg_left (hreach i) (sub_nonneg.mpr hp.2),
      mul_nonneg hp.1 (by positivity : 0 ≤ K/m)]

theorem large_surplus (R : Learner n k) (P : Instance n) (h : domain P m)
    (hclass : 4 ≤ P.totalFirstMoment ∨ ∃ i, a/4 ≤ means P i)
    (hR : secondTask C a b K m R) (hm : 1 ≤ m) (hr : 0 < ρ) (hr' : ρ ≤ b)
    (i : Option (Fin n)) :
    target P C i + ρ*gain n m - K/m ≤ achievement R P i := by
  have hlog := Real.log_nonneg (show 1 ≤ (m:ℝ) by exact_mod_cast hm)
  have hs : ρ*gain n m ≤ b/(1+Real.log (m:ℝ)) := by
    rw [← mul_one_div]
    exact mul_le_mul hr' (min_le_right _ _) (by unfold gain; positivity) (hr.le.trans hr')
  obtain ⟨hval,hreach⟩ := hR.2 P h hclass
  cases i with
  | none => exact le_trans (sub_le_sub (add_le_add le_rfl hs) le_rfl) hval
  | some i => exact le_trans (sub_le_sub (add_le_add le_rfl hs) le_rfl) (hreach i)


def decision (n m : ℕ) (a : ℝ) : Set (Reservoir n m × Unit) :=
  Prod.fst ⁻¹' {y | smallMeans a y}

lemma decision_meas (n m : ℕ) (a : ℝ) : MeasurableSet (decision n m a) :=
  (smallMeans_meas a).preimage measurable_fst

def twoBranches (L : Learner n j) (R : Learner n k) (m : ℕ) (a b : ℝ) :=
  combined (withCap L (b/n)) R (Measure.dirac ()) (decision n m a) (decision_meas n m a)

lemma selector_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A F : Set Ω} (hA : MeasurableSet A) {x y z t : ℝ} (hF : μ.real F ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ 1)
    (h : ∀ w ∉ F, (w ∈ A → z ≤ x) ∧ (w ∉ A → z ≤ y)) :
    z-t ≤ μ.real A*x+(1-μ.real A)*y := by
  have hp : 0 ≤ μ.real A := measureReal_nonneg
  have hq : 0 ≤ 1-μ.real A := sub_nonneg.mpr measureReal_le_one
  have ht := (measureReal_nonneg (μ:=μ) (s:=F)).trans hF
  by_cases h₁ : z ≤ x
  · by_cases h₂ : z ≤ y
    · linarith only [ht,mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hq]
    have hsub : Aᶜ ⊆ F := fun w hw => Classical.byContradiction fun hn => h₂ ((h w hn).2 hw)
    have hm := (measureReal_mono hsub).trans hF
    rw [probReal_compl_eq_one_sub hA] at hm
    linarith only [hm,mul_nonneg hq hy,mul_le_mul_of_nonneg_left h₁ hp,
      mul_le_of_le_one_right hq hz]
  have hsub : A ⊆ F := fun w hw => Classical.byContradiction fun hn => h₁ ((h w hn).1 hw)
  have hm := (measureReal_mono hsub).trans hF
  by_cases h₂ : z ≤ y
  · linarith only [hm,mul_nonneg hp hx,mul_le_mul_of_nonneg_left h₂ hq,mul_le_of_le_one_right hp hz]
  have hfull : F = univ := eq_univ_of_forall fun w => by
    by_contra hn
    by_cases hw : w ∈ A
    · exact h₁ ((h w hn).1 hw)
    exact h₂ ((h w hn).2 hw)
  rw [hfull,probReal_univ] at hF
  linarith only [hz,hF,mul_nonneg hp hx,mul_nonneg hq hy]

theorem combined_surplus (L : Learner n j) (R : Learner n k) (P : Instance n) (h : domain P m)
    (hL : firstTask C a κ K m L) (hR : secondTask C a D K m R)
    (hκ : 0 < κ) (hK : 0 < K) (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : 0 < a)
    (hC : C ≤ 3/4) (hb : 0 < b) (hb1 : b ≤ 1) (hbκ : 2*b ≤ κ*(1/1000000:ℝ)^2)
    (hr : 0 < ρ) (hr' : ρ ≤ b/5) (hrD : ρ ≤ D) (i : Option (Fin n)) :
    target P C i + ρ*gain n m - (K+6+96/a^2)/m ≤ achievement (twoBranches L R m a b) P i := by
  have hP := P.integrable_maximum_of_bounded h.1
  obtain ⟨F,_,hF,hsel⟩ := branch_selection P h.1 hm ha
  have he := result_combined (withCap L (b/n)) R (Measure.dirac ()) (decision n m a)
    (decision_meas n m a) P hP i
  have hprob : ((P.reservoirLaw m).prod (Measure.dirac ())).real (decision n m a) =
      (P.reservoirLaw m).real {y | smallMeans a y} := by
    have hh := map_measureReal_apply (μ:=(P.reservoirLaw m).prod (Measure.dirac ()))
      measurable_fst (smallMeans_meas (n:=n) (k:=m) a)
    rw [measurePreserving_fst.map_eq] at hh
    exact hh.symm
  dsimp only at he
  rw [hprob] at he
  unfold twoBranches
  rw [he]
  have htarget : target P C i ≤ 3/4 := by
    cases i with
    | none =>
      exact (mul_le_mul_of_nonneg_right hC P.expectedMaximum_nonnegative).trans
        (mul_le_of_le_one_right (by norm_num) (h.2.2.1.trans (by norm_num)))
    | some j => exact hC
  have hg : ρ*gain n m ≤ 1/5 := by
    have hu : gain n m ≤ 1 := (min_le_left _ _).trans
      ((one_div_le_one_div_of_le zero_lt_one (by exact_mod_cast hn : (1:ℝ) ≤ n)).trans_eq (by norm_num))
    exact (mul_le_of_le_one_right hr.le hu).trans (by linarith)
  rw [show (K+6+96/a^2)/m = K/(m:ℝ)+(6+96/a^2)/m by ring, ← sub_sub]
  refine selector_bound _ (smallMeans_meas _) hF (result_nonneg _ _ _ _) (result_nonneg _ _ _ _)
    (by linarith only [htarget,hg,show 0 ≤ K/m by positivity]) ?_
  intro y hy
  exact ⟨fun hs => small_surplus L P h ((hsel y hy).1 hs).1 ((hsel y hy).1 hs).2
    hL hκ hK hn hC hb hb1 hbκ hr hr' i,
    fun hs => large_surplus R P h ((hsel y hy).2 hs) hR hm hr hrD i⟩


def BranchRates (C : ℝ) : Prop :=
  ∃ a κ γ K D : ℝ, 0 < a ∧ 0 < κ ∧ 0 < γ ∧ 0 < K ∧ 0 < D ∧
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
    (∃ j : ℕ, (j:ℝ) ≤ D*m ∧ ∃ L : Learner n j, firstTask C a κ K m L) ∧
    (∃ k : ℕ, (k:ℝ) ≤ D*m ∧ ∃ R : Learner n k, secondTask C a γ K m R)

theorem bounded_of_branches (hC : C ≤ 3/4) (h : BranchRates C) : BoundedRate C := by
  obtain ⟨a,κ,γ,K,D,ha,hκ,hγ,hK,hD,hlearn⟩ := h
  let b := min 1 (κ*(1/1000000:ℝ)^2/2)
  have hb : 0 < b := by unfold b; positivity
  have hb1 : b ≤ 1 := min_le_left _ _
  have hbκ : 2*b ≤ κ*(1/1000000:ℝ)^2 := by
    linarith only [show b ≤ κ*(1/1000000:ℝ)^2/2 from min_le_right _ _]
  let ρ := min (b/5) γ
  have hr : 0 < ρ := lt_min (by positivity) hγ
  have hr' : ρ ≤ b/5 := min_le_left _ _
  have hrD : ρ ≤ γ := min_le_right _ _
  refine ⟨ρ,K+6+96/a^2,1+2*D,hr,by positivity,by positivity,by linarith,?_⟩
  intro n m hn hm
  obtain ⟨⟨j,hj,L,hL⟩,⟨k,hk,R,hR⟩⟩ := hlearn n m hn hm
  refine ⟨m+((0+(0+j))+k),?_,twoBranches L R m a b,?_,?_⟩
  · push_cast
    linarith only [hj,hk]
  · refine combined_cap _ _ _ _ _ ?_ hR.1
    exact combined_cap _ _ _ _ _ (fun _ _ _ hi => hi) hL.1
  intro P hP hmin hmax hatom hcount
  have hdom : domain P m := ⟨hP,hmin,hmax,hatom,hcount⟩
  have hh := combined_surplus L R P hdom hL hR hκ hK hn hm ha hC hb hb1 hbκ hr hr' hrD
  exact ⟨hh none,fun i => hh (some i)⟩

end FreeOrder.Upper.Bottom
end
