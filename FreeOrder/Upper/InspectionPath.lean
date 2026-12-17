import FreeOrder.Upper.ClockDeployment
import FreeOrder.Upper.EmpiricalSurvival

/-! Deterministic input bounds for the empirical inspection path. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Pooling
variable {n k : ℕ} (P : Instance n) (y : Reservoir n k)
    {a b l θ δ t K η : ℝ} {ρ : Fin n → ℝ → ℝ} {D : Fin n → ℝ}

def inspectionPath (a b θ t : ℝ) := empiricalPath y a b θ (1-t)

lemma inspection_measurable (a θ : ℝ) (hb : 0 < b) :
    Measurable (inspectionPath y a b θ) :=
  (empiricalPath_measurable y a θ hb).comp (measurable_const.sub measurable_id)

lemma inspection_range (hb : b ∈ Ioc (0:ℝ) (1/4)) (hθ : θ ∈ Icc (0:ℝ) 2)
    (hM : poissonValue (empiricalTail y a) ≤ 1/100) (ht : t ∈ Icc (0:ℝ) 1) :
    inspectionPath y a b θ t ∈ Ico (0:ℝ) 1 := by
  have hi := empirical_integrable y a
  have hn := empirical_nonneg y a
  have hv := threshold_flow hi hn hb.1
  have hu := threshold_small hi hn (empirical_antitone y a) hM hb.1
  have h₀ : 0 ≤ threshold (empiricalTail y a) b (1-t) :=
    hv.2.2.1.symm.trans_le (hv.2.1.monotone (sub_nonneg.mpr ht.2))
  have hh := (hv.2.1.monotone (sub_le_self _ ht.1)).trans hu
  exact ⟨mul_nonneg hθ.1 h₀,(mul_le_mul hθ.2 hh h₀ (by norm_num)).trans_lt
    (by linarith only [hb.2])⟩

lemma raised_path_lower (hl : 0 < l) (hb : l ≤ b) (hδ : 0 ≤ δ) (a : ℝ) (ht : 0 ≤ t) :
    l*t ≤ empiricalPath y a b (1+δ) t := by
  have hd : 1 ≤ 1+δ := le_add_of_nonneg_right hδ
  have hh := hb.trans (le_mul_of_one_le_left (hl.le.trans hb) hd)
  exact (mul_le_mul_of_nonneg_right hh ht).trans
    (empiricalPath_lower y a (hl.trans_le hb) (zero_le_one.trans hd) ht)

lemma inspection_path_lower (hl : 0 < l) (hb : l ≤ b) (hθ : 1/2 ≤ θ)
    (a : ℝ) (ht : 0 ≤ t) : l/2*t ≤ empiricalPath y a b θ t := by
  have ht' : 0 ≤ θ := by linarith only [hθ]
  have h : l/2 ≤ θ*b := by
    linarith only [mul_le_mul hθ hb hl.le ht']
  exact (mul_le_mul_of_nonneg_right h ht).trans
    (empiricalPath_lower y a (hl.trans_le hb) ht' ht)

lemma inspect_below_raised (hb : 0 < b) (hθ : θ ≤ 1+δ) (a : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    inspectionPath y a b θ t ≤ empiricalPath y a b (1+δ) (1-t) := by
  have hv := threshold_flow (empirical_integrable y a) (empirical_nonneg y a) hb
  exact mul_le_mul_of_nonneg_right hθ
    (hv.2.2.1.symm.trans_le (hv.2.1.monotone (sub_nonneg.mpr ht.2)))

theorem empirical_density (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (hl : 0 < l) (hb : l ≤ b) (hδ : 0 ≤ δ) (hη : η ∈ Ico (0:ℝ) 1)
    (hK : ∀ i, 2/5/l+2*|D i| *projectionNorm η ≤ K)
    (hρ : ∀ i, ∀ t ∈ Icc η 1,
      ρ i (1-t) = 1 + raisedTilt (censored P a) i (empiricalPath y a b (1+δ)) η (D i) t)
    (h₁ : ∀ i, ∀ u ∈ Ioc (1-η) 1, ρ i u = 1)
    (i : Fin n) (ht : t ∈ Icc (0:ℝ) 1) : |ρ i t-1| ≤ K*moment P i := by
  have hv := empiricalPath_measurable y a (1+δ) (hl.trans_le hb)
  have hlow (u : ℝ) (hu : u ∈ Icc η 1) :=
    raised_path_lower y hl hb hδ a (hη.1.trans hu.1)
  have hm : 0 ≤ moment P i := integral_nonneg_of_ae (P.nonnegative i)
  have hk : 0 ≤ 2/5/l+2*|D i| *projectionNorm η := by
    have hp := zero_le_one.trans (projectionNorm_one hη)
    positivity
  rcases le_or_gt t (1-η) with ht'|ht'
  · have hu : 1-t ∈ Icc η 1 := ⟨by linarith only [ht'],sub_le_self _ ht.1⟩
    have hρ' := hρ i _ hu
    rw [sub_sub_cancel] at hρ'
    rw [hρ',add_sub_cancel_left]
    exact (raisedTilt_bound (censored P a) i (censored_bounded P a hP) hl hv hlow hη hu (D i)).trans
      (mul_le_mul (hK i) (moment_censored_le P a i hP)
        (integral_nonneg_of_ae ((censored P a).nonnegative i)) (hk.trans (hK i)))
  rw [h₁ i t ⟨ht',ht.2⟩,sub_self,abs_zero]
  exact mul_nonneg (hk.trans (hK i)) hm

end FreeOrder.Upper.Pooling
end
