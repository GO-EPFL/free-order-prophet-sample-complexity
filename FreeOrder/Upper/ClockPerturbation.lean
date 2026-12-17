import FreeOrder.Upper.ForwardReach
import FreeOrder.Upper.RaisedBounds

/-! The product clock and the corresponding Poisson curve differ by
a constant times the sum of the squared uncensored means. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Main
open FreeOrder.Upper.Pooling
variable {n : ℕ} {a b K t : ℝ} {X : ℝ → ℝ}
variable (P : Instance n) (i : Fin n) (c r : Fin n → ℝ) (d ρ : Fin n → ℝ → ℝ)

def forwardTail (P : Instance n) (X : ℝ → ℝ) (i : Fin n) (t : ℝ) :=
  tail P (X (1-t)) i

def intensityError (b K : ℝ) := K + 2*K*(1/b)
def productError (b K : ℝ) := (1/b + intensityError b K)^2 + intensityError b K

lemma forwardTail_int (hX : Measurable X) (t : ℝ) :
    IntegrableOn (forwardTail P X i) (Ioc 0 t) := by
  have hm : Antitone (fun u => tail P u i) := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  apply Integrable.of_bound (hm.measurable.comp
    (hX.comp (measurable_const.sub measurable_id))).aestronglyMeasurable 1
  filter_upwards with u
  change ‖tail P (X (1-u)) i‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tail P (X (1-u)) i from measureReal_nonneg)]
  exact measureReal_le_one

lemma forwardTail_eq (ht : 0 ≤ t) :
    cumulative (forwardTail P X) i t = raisedHazard P i X (1-t) := by
  unfold cumulative forwardTail raisedHazard
  rw [intervalIntegral.integral_comp_sub_left (fun u => tail P (X u) i) 1,
    sub_zero,intervalIntegral.integral_of_le (sub_le_self _ ht),integral_Icc_eq_integral_Ioc]

lemma forwardTail_sum (hX : Measurable X) (ht : 0 ≤ t) :
    (∑ j, cumulative (forwardTail P X) j t) = ∫ u in Icc (1-t) 1, P.tailCount (X u) := by
  change _ = ∫ u in Icc (1-t) 1, ∑ j, tail P (X u) j
  rw [integral_finsetSum _ (fun j _ => raised_tail_integrable P j hX (1-t))]
  exact Finset.sum_congr rfl fun j _ => forwardTail_eq P j ht

theorem intensity_perturbation (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1)
    (hb : 0 < b) (hX : Measurable X) (hx : ∀ u ∈ Icc (0:ℝ) 1, b*u ≤ X u)
    (ht : t ∈ Icc (0:ℝ) 1) (hK : 0 ≤ K)
    (hc : c i ∈ Icc 0 (K*(moment P i)^2))
    (hr : r i ∈ Icc (0:ℝ) 1) (hrm : r i ≤ K*moment P i)
    (hρ : ∀ u ∈ Icc (0:ℝ) 1, |ρ i u-1| ≤ K*moment P i)
    (hd : IntervalIntegrable (d i) volume 0 1)
    (he : ∀ u ∈ Icc (0:ℝ) 1,
      d i u = (1-r i)*ρ i u*tail (censored P a) (X (1-u)) i) :
    |c i+cumulative d i t-cumulative (forwardTail (censored P a) X) i t| ≤
      intensityError b K*(moment P i)^2 ∧
    c i+cumulative d i t ≤ (1/b+intensityError b K)*moment P i := by
  let Y := censored P a
  let F := forwardTail Y X i
  have hu : ∀ u ∈ Ioc (0:ℝ) t, u ∈ Icc (0:ℝ) 1 :=
    fun _ h => ⟨h.1.le,h.2.trans ht.2⟩
  have hi : IntegrableOn (d i) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp hd).mono_set (Ioc_subset_Ioc_right ht.2)
  have heq : Set.EqOn (d i) (fun u => (1-r i)*ρ i u*F u) (Ioc 0 t) :=
    fun _ h => he _ (hu _ h)
  have hi' : IntegrableOn (fun u => (1-r i)*ρ i u*F u) (Ioc 0 t) :=
    hi.congr (ae_restrict_of_forall_mem measurableSet_Ioc heq)
  have hF : (∫ u in (0:ℝ)..t, F u) ≤ 1/b*moment P i := by
    change cumulative (forwardTail Y X) i t ≤ _
    rw [forwardTail_eq Y i ht.1,one_div,inv_mul_eq_div]
    exact (raisedHazard_bound Y i (censored_bounded P a hP) hb hX hx le_rfl
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩).2.trans
        (div_le_div_of_nonneg_right (moment_censored_le P a i hP) hb.le)
  have hh := density_error F (ρ i) ht.1 (forwardTail_int Y i hX t)
    (fun _ _ => measureReal_nonneg) hi' hr hrm (fun _ h => hρ _ (hu _ h)) hF
  have hd' : cumulative d i t = ∫ u in (0:ℝ)..t, (1-r i)*ρ i u*F u := by
    rw [cumulative,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc heq
  rw [hd']
  have h₁ : |c i + (∫ u in (0:ℝ)..t, (1-r i)*ρ i u*F u) - (∫ u in (0:ℝ)..t, F u)| ≤
      intensityError b K*(moment P i)^2 := by
    rw [add_sub_assoc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hc.1,intensityError,add_mul]
    exact add_le_add hc.2 hh
  refine ⟨h₁,?_⟩
  have hm : 0 ≤ moment P i := integral_nonneg_of_ae (P.nonnegative i)
  have hm₁ : moment P i ≤ 1 := by
    have hj := (P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hP)) i
    exact (integral_mono_ae hj (integrable_const (1:ℝ)) (hP i)).trans_eq (by simp)
  have hE : 0 ≤ intensityError b K := by unfold intensityError; positivity
  have hsq : (moment P i)^2 ≤ moment P i := by
    rw [sq]
    exact mul_le_of_le_one_right hm hm₁
  linarith only [(abs_le.mp h₁).2,hF,mul_le_mul_of_nonneg_left hsq hE]

theorem clock_perturbation (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1)
    (hb : 0 < b) (hX : Measurable X) (hx : ∀ u ∈ Icc (0:ℝ) 1, b*u ≤ X u)
    (ht : t ∈ Icc (0:ℝ) 1) (hK : 0 ≤ K)
    (hc : ∀ i, c i ∈ Icc 0 (K*(moment P i)^2))
    (hr : ∀ i, r i ∈ Icc (0:ℝ) 1) (hrm : ∀ i, r i ≤ K*moment P i)
    (hρ : ∀ i, ∀ u ∈ Icc (0:ℝ) 1, |ρ i u-1| ≤ K*moment P i)
    (hd : ∀ i, IntervalIntegrable (d i) volume 0 1)
    (hp : ∀ i, c i+cumulative d i t ∈ Icc (0:ℝ) 1)
    (he : ∀ i, ∀ u ∈ Icc (0:ℝ) 1,
      d i u = (1-r i)*ρ i u*tail (censored P a) (X (1-u)) i) :
    |alive c d t - flowSurvival (censored P a).tailCount X (1-t)| ≤
      productError b K * squareMass P := by
  let Y := censored P a
  have h (i : Fin n) := intensity_perturbation P i c r d ρ hP hb hX hx ht hK
    (hc i) (hr i) (hrm i) (hρ i) (hd i) (he i)
  have hn (i : Fin n) : 0 ≤ cumulative (forwardTail Y X) i t := by
    rw [forwardTail_eq Y i ht.1]
    exact integral_nonneg fun _ => measureReal_nonneg
  have hh := survival_error c d (forwardTail Y X) t (moment P) (1/b+intensityError b K)
    (intensityError b K) hp hn (fun i => (h i).2) (fun i => (h i).1)
  rw [forwardTail_sum Y hX ht.1] at hh
  exact hh

end FreeOrder.Upper.Main
end
