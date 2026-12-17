import FreeOrder.Upper.SurvivalStability

/-! The weighted generator identity follows from Fubini on a triangle.
There is no differentiability assumption on the aggregate tail. -/
noncomputable section
open Set MeasureTheory
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock

private lemma shifted_triangle {N z D : ℝ → ℝ} {a V : ℝ} (hN : IntegrableOn N (Ioc a V))
    (hD : IntegrableOn D (Ioc a V))
    (hz : ∀ t ∈ Ioc a V, z t = ∫ s in Ioc a t, D s) :
    (∫ t in Ioc a V, z t * N t) =
      ∫ s in Ioc a V, D s * (∫ t in Ioc s V, N t) := by
  let m := (volume : Measure ℝ).restrict (Ioc a V)
  haveI : IsFiniteMeasure m :=
    ⟨by rw [show m = volume.restrict (Ioc a V) from rfl,Measure.restrict_apply_univ,
         Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F := fun t s => if s < t then D s * N t else 0
  have hi : Integrable (Function.uncurry F) (m.prod m) := by
    have hp : Integrable (fun p : ℝ × ℝ => N p.1 * D p.2) (m.prod m) :=
      Integrable.mul_prod hN hD
    have he : Function.uncurry F = {p : ℝ × ℝ | p.2 < p.1}.indicator
        (fun p => N p.1 * D p.2) := by
      ext p
      simp [Function.uncurry,F,Set.indicator,mul_comm]
    rw [he]
    exact hp.indicator (measurableSet_lt measurable_snd measurable_fst)
  calc
    _ = ∫ t, ∫ s, F t s ∂m ∂m := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have he : F t = (Iio t).indicator (fun s => D s * N t) := by
        ext s
        simp [F,Set.indicator]
      have hs : Iio t ∩ Ioc a V = Ioo a t := by
        ext s
        exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩⟩
      dsimp only
      rw [he,integral_indicator measurableSet_Iio,integral_mul_const,hz t ht]
      unfold m
      rw [Measure.restrict_restrict measurableSet_Iio,hs,integral_Ioc_eq_integral_Ioo]
    _ = ∫ s, ∫ t, F t s ∂m ∂m := integral_integral_swap hi
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      have he : (fun t => F t s) = (Ioi s).indicator (fun t => D s * N t) := by
        ext t
        simp [F,Set.indicator]
      have hset : Ioi s ∩ Ioc a V = Ioc s V := by
        ext t
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans h.1,h.2⟩⟩
      dsimp only
      rw [he,integral_indicator measurableSet_Ioi,integral_const_mul]
      unfold m
      rw [Measure.restrict_restrict measurableSet_Ioi,hset]

variable {N v G q D w : ℝ → ℝ} {t η b δ : ℝ}

theorem weighted_tail (ht : t ≤ 1) (hq : Continuous q) (hG : Continuous G)
    (hw : IntegrableOn w (Ioc t 1)) (hD : IntegrableOn D (Ioc t 1))
    (hd : ∀ u ∈ Ioo t 1, HasDerivAt q (D u) u)
    (hg : ∀ u ∈ Icc t 1, G u - G 1 = ∫ s in Ioc u 1, w s) :
    q t * G t - q 1 * G 1 = ∫ u in Ioc t 1, q u * w u - D u * G u := by
  have hz (u : ℝ) (hu : u ∈ Ioc t 1) :
      q u - q t = ∫ s in Ioc t u, D s := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.le hq.continuousOn
      (fun x hx => hd x ⟨hx.1,hx.2.trans_le hu.2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1.le).mpr
        (hD.mono_set (Ioc_subset_Ioc_right hu.2)))
    rwa [intervalIntegral.integral_of_le hu.1.le,eq_comm] at he
  have hq1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hq.continuousOn hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hD)
  rw [intervalIntegral.integral_of_le ht] at hq1
  have hcross := shifted_triangle (z := fun u => q u - q t) hw hD hz
  have hright : (∫ s in Ioc t 1, D s * ∫ x in Ioc s 1, w x) =
      ∫ s in Ioc t 1, D s * (G s - G 1) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only
    rw [hg s (Ioc_subset_Icc_self hs)]
  have hqw : IntegrableOn (fun u => q u * w u) (Ioc t 1) := by
    simpa only [mul_comm] using hw.mul_continuousOn_of_subset
      hq.continuousOn measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hdg : IntegrableOn (fun u => D u * G u) (Ioc t 1) :=
    hD.mul_continuousOn_of_subset hG.continuousOn measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  rw [hright] at hcross
  simp only [sub_mul,mul_sub] at hcross
  rw [integral_sub hqw (hw.const_mul _), integral_sub hdg (hD.mul_const _),
    integral_const_mul,integral_mul_const,hq1,← hg t (left_mem_Icc.mpr ht)] at hcross
  rw [integral_sub hqw hdg]
  linarith only [hcross]

def referenceSlope (t : ℝ) := -Real.log (Z t) * referenceSurvival t

lemma reference_derivative {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt referenceSurvival (referenceSlope u) u := by
  have h := ((velocity_deriv (Z_interior hu).1).comp u (Z_deriv hu)).const_mul
    Cert.IID.Scalar.fraction
  rw [show Cert.IID.Scalar.fraction * (-Real.log (Z u) * velocity (Z u)) = referenceSlope u by
    unfold referenceSlope referenceSurvival; ring] at h
  exact h

def pathRate (N : ℝ → ℝ) (b : ℝ) (v : ℝ → ℝ) (t : ℝ) := comparisonRate N b (v t)

lemma flow_integrals (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hb : 0 < b) (hv : Continuous v) (h0 : v 0 = 0)
    (hd : ∀ u, HasDerivAt v (comparisonRate N b (v u)) u)
    (ht : t ∈ Icc (0:ℝ) 1) :
    IntegrableOn (fun u => pathRate N b v u * N (v u)) (Ioc t 1) ∧
    pathRate N b v t - pathRate N b v 1 =
      ∫ u in Ioc t 1, pathRate N b v u * N (v u) := by
  let w := pathRate N b v
  have hp (u : ℝ) : 0 < w u := hb.trans_le (rate_lower hn b _)
  have hv' : StrictMono v := strictMono_of_hasDerivAt_pos hd hp
  have ht0 : 0 ≤ v t := h0.symm.trans_le (hv'.monotone ht.1)
  have ht1 := hv'.monotone ht.2
  have hdi (u : ℝ) (_ : u ∈ Ioo t 1) : HasDerivAt v (w u) u := hd u
  have hp' (u : ℝ) (_ : u ∈ Ioo t 1) : 0 ≤ w u := (hp u).le
  have hi : IntegrableOn N (Icc (v t) (v 1)) := by
    rw [integrableOn_congr_set_ae Ioc_ae_eq_Icc.symm]
    exact hN.mono_set (fun x hx => ht0.trans_lt hx.1)
  have hweight := (integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg (g:=N)
    hv.continuousOn hdi hp' ht.2).mpr hi
  refine ⟨hweight.mono_set Ioc_subset_Icc_self,?_⟩
  have he := integral_Icc_deriv_smul_of_deriv_nonneg (g:=N) hv.continuousOn hdi hp' ht.2
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc] at he
  simp only [smul_eq_mul,w] at he
  rw [he,pathRate,pathRate,comparisonRate,comparisonRate,max_eq_right ht0,
    max_eq_right (ht0.trans ht1),split_tail N hN ht0 ht1]
  ring

theorem weighted_clock_identity (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hb : 0 < b) (hv : Continuous v) (h0 : v 0 = 0)
    (hd : ∀ u, HasDerivAt v (comparisonRate N b (v u)) u)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    referenceSurvival t * pathRate N b v t - pathRate N b v 1 =
      ∫ u in Ioc t 1, referenceSurvival u * pathRate N b v u *
        (N (v u) + Real.log (Z u)) := by
  have hG : Continuous (pathRate N b v) := (rate_continuous hN b).comp hv
  have hw := (flow_integrals hN hn hb hv h0 hd (Ioc_subset_Icc_self ht)).1
  have hD : IntegrableOn referenceSlope (Ioc t 1) :=
    ((reference_log_integrable ht).mul_continuousOn
      reference_survival_continuous.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h := weighted_tail ht.2 reference_survival_continuous hG hw hD
    (fun _ hu => reference_derivative ⟨ht.1.trans hu.1,hu.2⟩)
    (fun _ hu => (flow_integrals hN hn hb hv h0 hd ⟨ht.1.le.trans hu.1,hu.2⟩).2)
  rw [reference_start,one_mul] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  dsimp only [referenceSlope]
  ring

end FreeOrder.Upper.Pooling
end
