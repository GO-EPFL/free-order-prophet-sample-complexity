import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Threshold disagreement for discrete or continuous marks

The threshold band argument adapts the one-dimensional geometric estimate
from the Prophet Secretary formalization. All remaining estimates are for
the free-order main clock. The policy threshold may be selected arbitrarily
from training data. The time and mark integrations concern fresh offers.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FreeOrder.Upper

def SlopeLowerBoundOn (g : ℝ → ℝ) (a : ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ s ∈ S, t ≤ s → a * (s - t) ≤ g s - g t

def thresholdBand (g : ℝ → ℝ) (δ : ℝ) : Set ℝ :=
  Icc (0 : ℝ) 1 ∩ {t | |g t| ≤ δ}

lemma measurableSet_thresholdBand {g : ℝ → ℝ} (hg : Measurable g) (δ : ℝ) :
    MeasurableSet (thresholdBand g δ) :=
  measurableSet_Icc.inter (measurableSet_le (continuous_abs.measurable.comp hg) measurable_const)

lemma dist_le_of_band {g : ℝ → ℝ} {a δ : ℝ} (ha : 0 < a)
    (hslope : SlopeLowerBoundOn g a (Icc (0 : ℝ) 1)) {t s : ℝ}
    (ht : t ∈ thresholdBand g δ) (hs : s ∈ thresholdBand g δ) :
    dist t s ≤ 2 * δ / a := by
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨hs0, hs1⟩ := hs
  change |g t| ≤ δ at ht1
  change |g s| ≤ δ at hs1
  obtain ⟨hgt0, hgt1⟩ := abs_le.mp ht1
  obtain ⟨hgs0, hgs1⟩ := abs_le.mp hs1
  rcases le_total t s with hts | hst
  · have h := hslope t ht0 s hs0 hts
    have hd : s - t ≤ 2 * δ / a := (le_div_iff₀ ha).mpr (by nlinarith)
    simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub] using hd
  · have h := hslope s hs0 t ht0 hst
    have hd : t - s ≤ 2 * δ / a := (le_div_iff₀ ha).mpr (by nlinarith)
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] using hd

/-- Outer Lebesgue measure already obeys the estimate, so this geometric statement
requires no measurability assumption beyond the pairwise increment condition. -/
theorem volume_thresholdBand_le {g : ℝ → ℝ} {a δ : ℝ} (ha : 0 < a)
    (hslope : SlopeLowerBoundOn g a (Icc (0 : ℝ) 1)) :
    volume (thresholdBand g δ) ≤ ENNReal.ofReal (2 * δ / a) :=
  (Real.volume_le_diam _).trans
    (Metric.ediam_le_of_forall_dist_le fun _ ht _ hs => dist_le_of_band ha hslope ht hs)

theorem volumeReal_thresholdBand_le {g : ℝ → ℝ} {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (hslope : SlopeLowerBoundOn g a (Icc (0 : ℝ) 1)) :
    volume.real (thresholdBand g δ) ≤ 2 * δ / a :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_thresholdBand_le ha hslope)

/-- The positive-rate hypothesis makes exact threshold equalities a null event in time. -/
theorem volume_zero_threshold_eq_zero {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hslope : SlopeLowerBoundOn g a (Icc (0 : ℝ) 1)) :
    volume (Icc (0 : ℝ) 1 ∩ {t | g t = 0}) = 0 := by
  have h := volume_thresholdBand_le (δ := 0) ha hslope
  simpa only [thresholdBand, abs_nonpos_iff, mul_zero, zero_div, ENNReal.ofReal_zero, nonpos_iff_eq_zero] using h

/-- A measurable nonnegative local loss supported on the threshold band is quadratic
in the threshold error. The expectation here is integration over elapsed unit time. -/
theorem integral_local_loss_le {g loss : ℝ → ℝ} {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ) (hg : Measurable g)
    (hslope : SlopeLowerBoundOn g a (Icc (0 : ℝ) 1))
    (hloss : AEStronglyMeasurable loss (volume.restrict (Icc (0 : ℝ) 1)))
    (h0 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ loss t)
    (hband : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      loss t ≤ (thresholdBand g δ).indicator (fun _ => δ) t) :
    (∫ t in Icc (0 : ℝ) 1, loss t) ≤ 2 * δ ^ 2 / a := by
  have hm := measurableSet_thresholdBand hg δ
  have hi : Integrable loss (volume.restrict (Icc (0 : ℝ) 1)) := by
    apply Integrable.of_bound hloss δ
    filter_upwards [h0, hband] with t ht hb
    rw [Real.norm_eq_abs, abs_of_nonneg ht]
    exact hb.trans (by by_cases h : t ∈ thresholdBand g δ <;> simp [h, hδ])
  have hiBand := (integrable_const δ : Integrable (fun _ : ℝ => δ)
    (volume.restrict (Icc (0 : ℝ) 1))).indicator hm
  have hInt := integral_mono_ae hi hiBand hband
  have hsubset : thresholdBand g δ ∩ Icc (0 : ℝ) 1 = thresholdBand g δ :=
    inter_eq_left.mpr (fun _ ht => ht.1)
  rw [integral_indicator_const δ hm, measureReal_restrict_apply hm, hsubset, smul_eq_mul] at hInt
  calc
    (∫ t in Icc (0 : ℝ) 1, loss t) ≤ volume.real (thresholdBand g δ) * δ := hInt
    _ ≤ (2 * δ / a) * δ := mul_le_mul_of_nonneg_right (volumeReal_thresholdBand_le ha hδ hslope) hδ
    _ = 2 * δ ^ 2 / a := by ring

/-- A nonnegative Bellman action cost. The estimated rule takes exactly
those offers strictly above the estimated continuation. -/
def actionLoss (v u x : ℝ) : ℝ :=
  max (x-v) 0 - if u < x then x-v else 0

theorem actionLoss_nonneg (v u x : ℝ) : 0 ≤ actionLoss v u x := by
  unfold actionLoss
  split
  · exact sub_nonneg.mpr (le_max_left _ _)
  · exact sub_nonneg.mpr (le_max_right _ _)

/-- If the action incurs any cost, the true threshold is within 2 h x
of x. Thus the band shrinks with the observation, not only with h. -/
theorem actionLoss_band {v u x h : ℝ} (he : |u-v| ≤ h*v) (hn : 0 ≤ h) (hs : h ≤ 1/2)
    (hp : 0 < actionLoss v u x) :
    actionLoss v u x = |x-v| ∧ |x-v| ≤ 2*h*x := by
  have hb := abs_le.mp he
  unfold actionLoss at hp ⊢
  by_cases hx : u < x
  · rw [if_pos hx] at hp ⊢
    have hneg : x-v < 0 := by
      by_contra! h
      rw [max_eq_left h] at hp
      linarith
    rw [max_eq_right hneg.le, zero_sub, abs_of_neg hneg]
    have hv : v ≤ 2*x := by
      have hpos : 0 < v := by
        by_contra! hv'
        have := mul_nonpos_of_nonneg_of_nonpos hn hv'
        linarith
      nlinarith only [hb.1,hx,mul_le_mul_of_nonneg_right hs hpos.le]
    exact ⟨rfl,by linarith only [hb.1,hx,mul_le_mul_of_nonneg_left hv hn]⟩
  · rw [if_neg hx] at hp ⊢
    have hle := le_of_not_gt hx
    have hpos : 0 < x-v := by simpa only [sub_zero, lt_max_iff, lt_self_iff_false, or_false] using hp
    rw [max_eq_left hpos.le, sub_zero, abs_of_pos hpos]
    have hv : v ≤ 2*x := by
      have hnn : 0 < v := by
        by_contra! hv'
        have := mul_nonpos_of_nonneg_of_nonpos hn hv'
        linarith
      linarith
    exact ⟨rfl,by linarith only [hb.2,hle,mul_le_mul_of_nonneg_left hv hn]⟩

theorem measurable_actionLoss {Ω : Type*} [MeasurableSpace Ω] {v u x : Ω → ℝ}
    (hv : Measurable v) (hu : Measurable u) (hx : Measurable x) :
    Measurable (fun z ↦ actionLoss (v z) (u z) (x z)) :=
  ((hx.sub hv).max measurable_const).sub
    (Measurable.ite (measurableSet_lt hu hx) (hx.sub hv) measurable_const)

variable {v u : ℝ → ℝ} {b h : ℝ}

/-- A pointwise expected loss bound valid simultaneously for all x ≥ 0.
The proof uses Lebesgue time, hence allows atoms in the value distribution. -/
theorem actionLoss_time (hv : Measurable v) (hu : Measurable u)
    (hb : 0 < b)
    (hspeed : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, t ≤ s → b*(s-t) ≤ v t - v s)
    (he : ∀ t ∈ Icc (0:ℝ) 1, |u t-v t| ≤ h*v t)
    (hn : 0 ≤ h) (hs : h ≤ 1/2) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Icc (0:ℝ) 1, actionLoss (v t) (u t) x) ≤ (8*h^2/b) * x^2 := by
  have hg : SlopeLowerBoundOn (fun t ↦ x - v t) b (Icc (0:ℝ) 1) := by
    intro t ht s hst hts
    linarith only [hspeed t ht s hst hts]
  have hloss := measurable_actionLoss hv hu (measurable_const (a := x))
  have hw : 0 ≤ 2*h*x := by positivity
  calc
    _ ≤ 2*(2*h*x)^2/b := by
      refine integral_local_loss_le (g := fun t ↦ x - v t) hb hw (measurable_const.sub hv) hg
        hloss.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun _ ↦ actionLoss_nonneg _ _ _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      by_cases hpos : 0 < actionLoss (v t) (u t) x
      · obtain ⟨ha,hb'⟩ := actionLoss_band (he t ht) hn hs hpos
        have hm : t ∈ thresholdBand (fun z ↦ x - v z) (2*h*x) := ⟨ht,hb'⟩
        rw [indicator_of_mem hm,ha]
        exact hb'
      · exact (le_of_not_gt hpos).trans (Set.indicator_nonneg (fun _ _ ↦ hw) _)
    _ = _ := by ring

/-- Aggregate bound in Section 6, proved from finite mark intensity and
support in [0,1]. In particular it does not require a smooth mark law. -/
theorem actionLoss_aggregate (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1)
    (hv : Measurable v) (hu : Measurable u)
    (hb : 0 < b)
    (hspeed : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, t ≤ s → b*(s-t) ≤ v t - v s)
    (he : ∀ t ∈ Icc (0:ℝ) 1, |u t-v t| ≤ h*v t)
    (hn : 0 ≤ h) (hs : h ≤ 1/2) :
    (∫ t in Icc (0:ℝ) 1, ∫ x, actionLoss (v t) (u t) x ∂ν) ≤
      (8*h^2/b) * ∫ x, x ∂ν := by
  let τ := volume.restrict (Icc (0:ℝ) 1)
  have hprod : Integrable
      (Function.uncurry (fun t x ↦ actionLoss (v t) (u t) x)) (τ.prod ν) := by
    have hm := measurable_actionLoss (hv.comp (measurable_fst (β := ℝ)))
      (hu.comp measurable_fst) measurable_snd
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    have ht : ∀ᵐ z ∂τ.prod ν, z.1 ∈ Icc (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    have hx : ∀ᵐ z ∂τ.prod ν, z.2 ∈ Icc (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae hν
    filter_upwards [ht,hx] with z hzt hzx
    change ‖actionLoss (v z.1) (u z.1) z.2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (actionLoss_nonneg _ _ _)]
    by_cases hp : 0 < actionLoss (v z.1) (u z.1) z.2
    · obtain ⟨ha,hb'⟩ := actionLoss_band (he _ hzt) hn hs hp
      rw [ha]
      exact hb'.trans (by nlinarith only [hzx.1,hzx.2,hs])
    · exact (le_of_not_gt hp).trans zero_le_one
  have hid : Integrable (fun x : ℝ ↦ x) ν := by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable 1
    filter_upwards [hν] with x hx
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  rw [integral_integral_swap hprod, ← integral_const_mul]
  apply integral_mono_ae hprod.integral_prod_right (hid.const_mul _)
  filter_upwards [hν] with x hx
  have h2 := actionLoss_time hv hu hb hspeed he hn hs hx.1
  exact h2.trans (mul_le_mul_of_nonneg_left (by nlinarith [hx.1,hx.2]) (by positivity))

/-- The pilot error vanishes at terminal time. Consequently a relative
bound remains valid right up to the endpoint, where v(1) = 0. -/
theorem multiplier_relative_error {scale v₀ vhat d t : ℝ}
    (ht : t ≤ 1) (hb : 0 < b) (hd : 0 ≤ d) (hv : b*(1-t) ≤ v₀)
    (he : |vhat-v₀| ≤ (1-t)*d) :
    |scale*vhat-v₀| ≤ (|scale| * d/b + |scale-1|)*v₀ := by
  have hv0 : 0 ≤ v₀ := (mul_nonneg hb.le (sub_nonneg.mpr ht)).trans hv
  have ht' : 1-t ≤ v₀/b := (le_div_iff₀ hb).mpr (by linarith only [hv])
  calc
    _ = |scale*(vhat-v₀)+(scale-1)*v₀| := by congr 1; ring
    _ ≤ |scale| * |vhat-v₀| + |scale-1| * v₀ := by
      simpa only [abs_mul,abs_of_nonneg hv0] using abs_add_le (scale*(vhat-v₀)) ((scale-1)*v₀)
    _ ≤ |scale| * (v₀/b*d)+|scale-1| * v₀ := add_le_add_left
      (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right ht' hd)) (abs_nonneg _)) _
    _ = _ := by ring

end FreeOrder.Upper
