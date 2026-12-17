import FreeOrder.Upper.RaisedMoments

/-! Each conditional main-block reach dominates the overall duration.
Here the comparison is on the tilted prefix only. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Pooling
variable {η c D ε : ℝ} {X q u d ρ : ℝ → ℝ}

lemma actual_prefix_duration (hη : η ∈ Ico (0:ℝ) 1) (hq : ContinuousOn q (Icc η 1))
    (he : ε ≤ 1/1000) (hclose : ∀ t ∈ Icc η 1, |q t-referenceSurvival t| ≤ ε) :
    (∫ t in Icc η 1, q t) ≤ 751/1000 := by
  have hi : IntegrableOn referenceSurvival (Icc (0:ℝ) 1) :=
    reference_survival_continuous.integrableOn_Icc
  have hs : Icc η 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hη.1 le_rfl
  have hu := setIntegral_mono_set hi (Filter.Eventually.of_forall fun t =>
    (reference_survival_positive t).le) hs.eventuallyLE
  rw [reference_duration] at hu
  have h := setIntegral_mono_on hq.integrableOn_Icc ((hi.mono_set hs).add
    (integrable_const (1/1000:ℝ))) measurableSet_Icc (fun t ht => by
      change q t ≤ referenceSurvival t + 1/1000
      linarith only [(abs_le.mp (hclose t ht)).2,he])
  rw [integral_add' (hi.mono_set hs) (integrable_const _),setIntegral_const,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hη.2.le),smul_eq_mul] at h
  linarith only [h,hu,hη.1,Cert.IID.Scalar.fractionBounds.2]

variable {n : ℕ} (P : Instance n) (i : Fin n)

theorem raised_reach (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1)
    (hη : η ∈ Icc (0:ℝ) (1/100)) (hX : Measurable X) (hx : ∀ t ∈ Icc η 1, 0 ≤ X t)
    (hq : ContinuousOn q (Icc η 1)) (hu : ContinuousOn u (Icc η 1))
    (he : ε ∈ Icc (0:ℝ) (1/1000))
    (hclose : ∀ t ∈ Icc η 1, |q t-referenceSurvival t| ≤ ε)
    (hsmall : 2*|D| *projectionNorm η*ε ≤ 1/100)
    (hr : ∀ t ∈ Icc η 1, ρ t = 1 + raisedTilt P i X η D t)
    (hr₀ : ∀ t ∈ Icc η 1, 0 ≤ ρ t)
    (hc : 0 ≤ c) (hd : ∀ t ∈ Icc η 1, 0 ≤ d t)
    (hu₀ : ∀ t ∈ Icc η 1, 0 ≤ u t)
    (hprod : ∀ t ∈ Icc η 1, q t = u t*(1-c-d t))
    (hpay : ∀ t ∈ Icc η 1, 99/100*raisedHazard P i X t ≤ ρ t*d t) :
    (∫ t in Icc η 1, q t) ≤ ∫ t in Icc η 1, ρ t * u t := by
  have hη' : η ∈ Ico (0:ℝ) 1 := ⟨hη.1,hη.2.trans_lt (by norm_num)⟩
  let μ := prefixLaw η
  let J := adjustment μ (prefixWeight η) referenceSurvival (raisedExcess P i X)
  let ψ := fun t => D*J t
  let A := raisedHazard P i X
  let m := raisedMean P i X η
  let K := 2*|D| *projectionNorm η
  have hm : 0 ≤ m :=
    div_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => measureReal_nonneg)
      (sub_nonneg.mpr hη'.2.le)
  have hA : Integrable A μ := (raisedHazard_continuous P i hX hη'.2.le).integrableOn_Icc
  have havg : (∫ t, A t ∂μ) = (1-η)*m := (mul_div_cancel₀ _ (sub_pos.mpr hη'.2).ne').symm
  have hI := raisedExcess_integrable P i hP hX hx
  have hJ : Integrable J μ := prefix_adjustment_integrable hI
  have hψ : Integrable ψ μ := hJ.const_mul D
  have horth : (∫ t, referenceSurvival t*ψ t ∂μ) = 0 := by
    have heq : (fun t => referenceSurvival t*ψ t) = (fun t => D*(referenceSurvival t*J t)) :=
      funext fun t => mul_left_comm _ _ _
    rw [heq,integral_const_mul]
    exact mul_eq_zero_of_right _ (prefix_moments hη' hI).2
  have herr : (∫ t, |ψ t| ∂μ) ≤ K*m := by
    simp only [ψ,abs_mul,integral_const_mul]
    have hb := raisedProjection_mass P i hP hη' hX hx
    refine (mul_le_mul_of_nonneg_left hb (abs_nonneg D)).trans ?_
    change _ ≤ (2*|D| *projectionNorm η)*m
    have hn := zero_le_one.trans (projectionNorm_one hη')
    have hh := mul_le_of_le_one_left hm (sub_le_self 1 hη.1)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn)) (abs_nonneg D)).trans_eq (by ring)
  have hρ : IntegrableOn ρ (Icc η 1) := by
    apply ((integrable_const (1:ℝ) (μ:=volume.restrict (Icc η 1))).add
      (raisedTilt_integrable P i hP hη'.2.le hX hx D)).congr
    exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht => (hr t ht).symm
  have hpt : ∀ᵐ t ∂μ, (99/100+2/5)*(249/1000)*A t - 2/5*m*q t + q t*ψ t ≤ ρ t*u t-q t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hqu : q t ≤ u t := by
      rw [hprod t ht]
      exact mul_le_of_le_one_right (hu₀ t ht) (by linarith only [hc,hd t ht])
    have hlow : 249/1000 ≤ q t := by
      linarith only [(reference_range t).1,(abs_le.mp (hclose t ht)).1,he.2]
    have hψt : ψ t = ρ t - 1 - 2/5*(A t-m) := by
      rw [hr t ht,raisedTilt]
      change D*J t = 1 + (2/5*(A t-m) + D*J t) - 1 - 2/5*(A t-m)
      ring
    rw [hψt]
    exact reach_base_point hqu hlow (by norm_num) (hr₀ t ht) (by norm_num)
      (integral_nonneg fun _ => measureReal_nonneg) (by norm_num) hc (hd t ht) (hpay t ht) (hprod t ht)
  have hh := reach_prefix horth (IntegrableOn.continuousOn_mul hq hψ isCompact_Icc)
    (survival_integrable hψ) hψ (ae_restrict_of_forall_mem measurableSet_Icc hclose) he.1
    (hρ.mul_continuousOn hu isCompact_Icc) hq.integrableOn_Icc hA havg herr hpt
  apply sub_nonneg.mp
  refine (mul_nonneg ?_ hm).trans hh
  change 0 ≤ (99/100+2/5)*(249/1000)*(1-η) - 2/5*(∫ t in Icc η 1, q t) -
    ε*(2*|D| *projectionNorm η)
  linarith only [actual_prefix_duration hη' hq he.2 hclose,hη.2,hsmall]

end FreeOrder.Upper.Pooling
end
