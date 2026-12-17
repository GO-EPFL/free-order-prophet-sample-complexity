import FreeOrder.Lower.Euler
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral

/-!
# One-step error for ordinary draws and their rare replacement

The error bound uses a second moment of the logarithmic tail, and is
uniform down to a fallback of zero even when the intensity is infinite there.
-/

noncomputable section
open MeasureTheory Set

namespace FreeOrder.Lower

/-- The second-order remainder for replacing a Poisson intensity by the
probability of a nonempty interval. -/
theorem poisson_remainder {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - (1 - Real.exp (-x)) ∧ x - (1 - Real.exp (-x)) ≤ x^2/2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-x)], ?_⟩
  rcases hx.eq_or_lt with he | hpos
  · rw [← he]
    norm_num
  let f := fun t : ℝ => t*t/2-t+1-Real.exp (-t)
  let g := fun t : ℝ => t-1+Real.exp (-t)
  have hc : Continuous f := by unfold f; fun_prop
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have h := hasDerivAt_id' t
    have hder := (((((h.mul h).div_const 2).sub h).add_const 1).sub h.neg.exp)
    convert hder using 1 <;> first | rfl | (simp only [g, Pi.neg_apply]; ring)
  obtain ⟨c,_,he⟩ := exists_hasDerivAt_eq_slope f g hpos hc.continuousOn (fun t _ => hd t)
  have hg : 0 ≤ g c := by dsimp [g]; linarith [Real.add_one_le_exp (-c)]
  have hge : 0 ≤ f x - f 0 := by
    rw [← (eq_div_iff (sub_ne_zero.mpr hpos.ne')).mp he]
    exact mul_nonneg hg (sub_nonneg.mpr hx)
  simp only [f, neg_zero, Real.exp_zero] at hge
  nlinarith

/-- The ordinary Bellman step is fallback plus the integrated strict tail. -/
theorem bellman_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ => x) μ) (t : ℝ) :
    bellman μ t = t + ∫ s in Ioi t, μ.real (Ioi s) := by
  let f := fun x : ℝ => max x t - t
  have hm : Integrable (fun x : ℝ => max x t) μ := hμ.sup (integrable_const t)
  have hi : Integrable f μ := hm.sub (integrable_const t)
  have hnn : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun x => sub_nonneg.mpr (le_max_right x t)
  have hint : ∫ x, f x ∂μ = bellman μ t - t := by
    unfold f bellman
    rw [integral_sub hm (integrable_const t)]
    simp
  have hpre : (fun x : ℝ => x+t) ⁻¹' Ioi t = Ioi 0 := by
    ext x
    simp
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) t).setIntegral_preimage_emb
    (MeasurableEquiv.addRight t).measurableEmbedding (fun s => μ.real (Ioi s)) (Ioi t)
  rw [hpre] at hmp
  have htail : ∫ s in Ioi (0:ℝ), μ.real {x | s < f x} = ∫ s in Ioi (0:ℝ), μ.real (Ioi (s+t)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    apply congrArg μ.real
    ext x
    change s < max x t - t ↔ s + t < x
    rw [lt_sub_iff_add_lt, lt_max_iff]
    have hst : ¬ s + t < t := not_lt.mpr (le_add_of_nonneg_left (le_of_lt hs))
    simp [hst]
  rw [hi.integral_eq_integral_meas_lt hnn, htail, hmp] at hint
  linarith

/-- The law formed by replacing an ordinary offer by H with probability p. -/
def replaceLaw (μ : Measure ℝ) (p H : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • μ + ENNReal.ofReal p • Measure.dirac H

theorem replaceLaw_probability {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p H : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (replaceLaw μ p H) := by
  constructor
  simp [replaceLaw, ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1]

theorem replaceLaw_integrable {μ : Measure ℝ} (p H : ℝ)
    (hμ : Integrable (fun x : ℝ => x) μ) :
    Integrable (fun x : ℝ => x) (replaceLaw μ p H) := by
  have hi : Integrable (fun x : ℝ => x) (Measure.dirac H) := integrable_dirac (by finiteness)
  exact (hμ.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hi.smul_measure ENNReal.ofReal_ne_top)

theorem replaceLaw_bellman {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ => x) μ) {p H t : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (ht : t ≤ H) :
    bellman (replaceLaw μ p H) t = (1-p)*bellman μ t + p*H := by
  have hm : Integrable (fun x : ℝ => max x t) μ := hμ.sup (integrable_const t)
  have hi : Integrable (fun x : ℝ => max x t) (Measure.dirac H) := integrable_dirac (by finiteness)
  unfold bellman replaceLaw
  rw [integral_add_measure (hm.smul_measure ENNReal.ofReal_ne_top)
    (hi.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, max_eq_left ht, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2),
    ENNReal.toReal_ofReal hp.1, smul_eq_mul, smul_eq_mul]

/-- A one-step error bound derived from the actual tail of the ordinary law.
The nonzero intensity is required only at positive levels. -/
theorem ordinary_defect {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ => x) μ) {n : ℝ} (hn : 0 < n)
    {N : ℝ → ℝ} (hN : IntegrableOn N (Ioi 0)) (hNN : IntegrableOn (fun x => N x ^ 2) (Ioi 0))
    (hpos : ∀ s > 0, 0 ≤ N s)
    (htail : ∀ s > 0, μ.real (Ioi s) = 1-Real.exp (-(N s/n)))
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t + (∫ s in Ioi t, N s)/n - bellman μ t ∧
    t + (∫ s in Ioi t, N s)/n - bellman μ t ≤ (∫ s in Ioi 0, N s ^ 2)/(2*n^2) := by
  have hsub : Ioi t ⊆ Ioi 0 := Ioi_subset_Ioi ht
  let F := fun s : ℝ => μ.real (Ioi s)
  have hanti : Antitone F := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  have hi : IntegrableOn F (Ioi t) := by
    refine ((hN.mono_set hsub).div_const n).mono_nonneg
      hanti.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))] with s hs
    dsimp [F]
    rw [htail s (hsub hs)]
    exact sub_nonneg.mp (poisson_remainder (div_nonneg (hpos s (hsub hs)) hn.le)).1
  have hi' : IntegrableOn (fun s => N s/n - F s) (Ioi t) :=
    ((hN.mono_set hsub).div_const n).sub hi
  have hi'' : IntegrableOn (fun s => N s^2/(2*n^2)) (Ioi t) :=
    (hNN.mono_set hsub).div_const _
  have heq : t + (∫ s in Ioi t, N s)/n - bellman μ t = ∫ s in Ioi t, N s/n - F s := by
    rw [bellman_tail μ hμ, integral_sub ((hN.mono_set hsub).div_const n) hi, integral_div]
    dsimp [F]
    ring
  rw [heq]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))] with s hs
    dsimp [F]
    rw [htail s (hsub hs)]
    exact (poisson_remainder (div_nonneg (hpos s (hsub hs)) hn.le)).1
  · refine le_trans (setIntegral_mono_on hi' hi'' measurableSet_Ioi ?_) ?_
    · intro s hs
      dsimp [F]
      rw [htail s (hsub hs)]
      apply (poisson_remainder (div_nonneg (hpos s (hsub hs)) hn.le)).2.trans
      exact le_of_eq (by rw [div_pow]; ring)
    · rw [integral_div]
      exact div_le_div_of_nonneg_right (integral_mono_measure
        (Measure.restrict_mono hsub le_rfl)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hNN) (by positivity)

/-- Finite approximation for the actual replacement distribution. In the
paper p=b/(nH), the ordinary offers and trajectory are bounded by U.
The terms on the right account for the Poisson approximation, replacement,
and the endpoints of the Euler mesh respectively. -/
theorem replacement_euler {n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ => x) μ)
    {N : ℝ → ℝ} (hN : IntegrableOn N (Ioi 0)) (hNN : IntegrableOn (fun x => N x ^ 2) (Ioi 0))
    (hpos : ∀ s > 0, 0 ≤ N s)
    (htail : ∀ s > 0, μ.real (Ioi s) = 1-Real.exp (-(N s/n)))
    {p H b U : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hb : p*H = b/n)
    (hU : 0 ≤ U) (hH : U ≤ H) (hbdd : ∀ᵐ x ∂μ, x ≤ U)
    {g v : ℝ → ℝ} (hgdef : ∀ x ≥ 0, g x = b + ∫ s in Ioi x, N s)
    (h0 : v 0 = 0) (hv : ContinuousOn v (Icc 0 1))
    (hvbd : ∀ t ∈ Icc (0:ℝ) 1, v t ∈ Icc 0 U)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt v (g (v t)) t)
    (hs : AntitoneOn (fun t => g (v t)) (Icc 0 1))
    (hg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g (v t)) :
    |(bellman (replaceLaw μ p H))^[m] 0 - v ((m:ℝ) / n)| ≤
      (∫ s in Ioi 0, N s ^ 2)/(2*n) + n*p*U + g 0 / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  letI : IsProbabilityMeasure (replaceLaw μ p H) := replaceLaw_probability hp
  let δ := (∫ s in Ioi 0, N s ^ 2)/(2*(n:ℝ)^2) + p*U
  have hnn : 0 ≤ ∫ s in Ioi 0, N s ^ 2 := integral_nonneg (fun s => sq_nonneg _)
  have hδ : 0 ≤ δ := add_nonneg (div_nonneg hnn (by positivity)) (mul_nonneg hp.1 hU)
  have hloc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |bellman (replaceLaw μ p H) (v t) - (v t + g (v t) / n)| ≤ δ := by
    obtain ⟨hvt, hvt'⟩ := hvbd t ht
    have hi : Integrable (fun x => max x (v t)) μ := hμ.sup (integrable_const _)
    have hlow : 0 ≤ bellman μ (v t) := integral_nonneg (fun x => hvt.trans (le_max_right x _))
    have hupp : bellman μ (v t) ≤ U := by
      have ha := integral_mono_ae hi (integrable_const (μ := μ) U)
        (hbdd.mono fun x hx => max_le hx hvt')
      simpa [bellman] using ha
    obtain ⟨h₁,h₂⟩ := ordinary_defect hμ hn' hN hNN hpos htail hvt
    rw [replaceLaw_bellman hμ hp (hvt'.trans hH), hgdef _ hvt, add_div, hb, abs_sub_comm]
    dsimp only [δ]
    apply abs_le.mpr
    constructor
    · linarith [mul_nonneg hp.1 hlow, hδ]
    · linarith [mul_le_mul_of_nonneg_left hupp hp.1]
  refine (bellman_euler hn hm _ (replaceLaw_integrable _ _ hμ) h0 hv hd hs hg hδ hloc).trans ?_
  apply le_of_eq
  unfold δ
  field_simp

end FreeOrder.Lower
