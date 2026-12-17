import FreeOrder.Upper.UniformInspection
import FreeOrder.Upper.MeanDensity

/-! The empirical density and the reserve experiment give the inputs
of the uniform comparison simultaneously for all multipliers in range. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main
variable {n k m : ℕ} {P : Instance n} {y : Reservoir n k}
    {a b l θ δ η K ε ξ p q x A τ ζ s : ℝ}

lemma amplification_unit (m : ℕ) (hs : s ∈ Icc (0:ℝ) 1) :
    amplification m s ∈ Icc (0:ℝ) (m:ℝ) := by
  refine ⟨Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
    sub_nonneg.mpr hs.2,?_⟩
  have hh (j : Fin m) (_ : j ∈ Finset.univ) :
      (∏ _i ∈ Finset.univ.filter (fun i => i < j), (1-s)) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => sub_nonneg.mpr hs.2) (fun _ _ => sub_le_self _ hs.1)
  exact (Finset.sum_le_sum hh).trans_eq (by simp)

lemma amp_moment_bound (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1)
    (i : Fin n) (m : ℕ) (ζ : ℝ) :
    |ζ * amplification m (moment P i)| ≤ |ζ| * m := by
  have hi := (P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hP)) i
  have hh : moment P i ∈ Icc (0:ℝ) 1 :=
    ⟨integral_nonneg_of_ae (P.nonnegative i),
      (integral_mono_ae hi (integrable_const (1:ℝ)) (hP i)).trans_eq (by simp)⟩
  have hu := amplification_unit m hh
  rw [abs_mul,abs_of_nonneg hu.1]
  exact mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)

lemma empirical_value_mono (y : Reservoir n k) (a : ℝ) :
    poissonValue (empiricalTail y a) ≤ poissonValue (pilotTail y) := by
  apply integral_mono (max_integrable (empirical_integrable y a) (empirical_nonneg y a)
    (empirical_antitone y a).measurable) (max_integrable (pilot_integrable y)
      (pilot_nonneg y) (pilot_antitone y).measurable)
  intro t
  exact sub_le_sub_left (Real.exp_le_exp.mpr
    (neg_le_neg (censor_dom (pilot_nonneg y) (pilot_antitone y) _ _))) _

namespace TimeLaw
variable {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ} {ν : Fin n → Measure S}
    (B : TimeLaw T ν)

theorem trained_bounds (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1)
    (limits : InspectionLimits l η K ξ p q x A τ ε)
    (ha : 0 ≤ a) (hcap : 2*a < 1) (hl : 0 < l) (hb : b ∈ Icc l (1/4))
    (hδ : δ ∈ Icc (0:ℝ) 1) (hη : η ∈ Icc (0:ℝ) (1/100))
    (hm : θ ∈ Icc (1/2) (1+δ)) (hθ : |θ-1| ≤ τ) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hx : 0 ≤ x) (hqK : q ≤ K)
    (hK : 2/5/l+2*(|ζ| *m)*projectionNorm η ≤ K)
    (hζ : |ζ| * (projectionNorm η*2) ≤ 1/5)
    (hM : poissonValue (pilotTail y) ≤ 1/100) (hD : pilotError P y ≤ τ)
    (hpilot : ∀ u ∈ Icc (0:ℝ) 1, |threshold (empiricalTail y a) b u -
      threshold (censored P a).tailCount b u| ≤ 3*pilotError P y*u)
    (hr : ∀ i, B.r i = reserveChance P i a x p q)
    (hρ : ∀ i, B.ρ i = meanDensity P i m η a ζ (empiricalPath y a b (1+δ))) :
    InspectionBounds B P y a b l θ δ η K (fun i => ζ*amplification m (moment P i)) := by
  have hη' : η ∈ Ico (0:ℝ) 1 := ⟨hη.1,hη.2.trans_lt (by norm_num)⟩
  have ht : |θ| ≤ 2 := abs_le.mpr ⟨by linarith only [hm.1],by linarith only [hm.2,hδ.2]⟩
  refine ⟨ha,hcap,hl,hb,hm,hδ,hη,(empirical_value_mono y a).trans hM,hpilot,
    (deviation_le P y hl hb.1 ht hD hθ).trans limits.path,?_,?_,?_,?_⟩
  · intro i
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (amp_moment_bound hP i m ζ) (by norm_num : (0:ℝ) ≤ 2))
      (zero_le_one.trans (projectionNorm_one hη')))).trans hK
  · intro i
    rw [hr]
    exact (reserveChance_bound P i hP a hx hp hpq).1.trans
      (mul_le_mul_of_nonneg_right hqK (integral_nonneg_of_ae (P.nonnegative i)))
  · intro i t hu
    rw [hρ]
    exact mean_inside P i hP a m hη' (empiricalPath_measurable y a (1+δ) (hl.trans_le hb.1))
      hζ (fun _ hs => (mul_nonneg hl.le (hη.1.trans hs.1)).trans
        (raised_path_lower y hl hb.1 hδ.1 a (hη.1.trans hs.1))) hu
  intro i u hu
  rw [hρ]
  exact mean_outside P i a ζ m _ hu

end TimeLaw
end FreeOrder.Upper.Clock
end
