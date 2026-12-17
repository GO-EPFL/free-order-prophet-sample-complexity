import FreeOrder.Upper.Checkpoint
import FreeOrder.Upper.CalibrationGuarantee

/-!
# Population calibration for independent schedules

This module ties together the conditional score law, independent tags,
uniform rank moments, and the local-slope estimate. The retained assumptions
are estimates for one independent label family before any validation draws.
-/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Checkpoint
open Ranks

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  (τ : Measure ℝ) [IsProbabilityMeasure τ]
  (P : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]
  (g : Fin n → ℝ × Ω → ℝ)

def duration (τ : Measure ℝ) (P : Fin n → Measure Ω)
    (g : Fin n → ℝ × Ω → ℝ) (s : ℝ) : ℝ := ∫ t, ∏ i, factor P g s i t ∂τ

theorem integrable_survival (hg : ∀ i, Measurable (g i)) (s : ℝ) :
    Integrable (fun t ↦ ∏ i, factor P g s i t) τ := by
  have hm : ∀ i, Measurable (factor P g s i) := by
    intro i
    exact (measurable_measure_prodMk_left (ν := P i)
      (measurableSet_le (hg i) (measurable_const (a := s)))).ennreal_toReal
  apply Integrable.of_bound (Finset.measurable_prod _ (fun i _ ↦ hm i)).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro t
  have h0 (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ factor P g s i t := measureReal_nonneg
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg h0)]
  exact Finset.prod_le_one h0 (fun _ _ ↦ measureReal_le_one)

theorem duration_slope (hg : ∀ i, Measurable (g i))
    {J : Set ℝ} (hJ : MeasurableSet J) {p m x y : ℝ} (hp : 0 ≤ p)
    (hxy : x ≤ y)
    (hbase : ∀ t ∈ J, p ≤ ∏ i, factor P g x i t)
    (hmove : ∀ t ∈ J, m*(y-x) ≤ ∑ i, (factor P g y i t - factor P g x i t)) :
    (τ.real J * p * m) * (y-x) ≤ duration τ P g y - duration τ P g x := by
  exact checkpoint_cdf_lower_slope Finset.univ τ (factor P g x) (factor P g y) J hJ
    (integrable_survival τ P g hg x) (integrable_survival τ P g hg y)
    (fun _ _ _ ↦ measureReal_nonneg)
    (fun _ _ _ ↦ measureReal_mono (fun _ h ↦ le_trans h hxy))
    (fun _ _ _ ↦ measureReal_le_one) hp hbase hmove

/-- The order-statistic calibration argument, for the maximum of n
independent (conditional on checkpoint) labeled scores. The lower bound on
the total marginal movement only has to hold in a late checkpoint window. -/
theorem calibrated_duration (hg : ∀ i, Measurable (g i))
    (x t : Fin n → Ω → ℝ) (ν ρ : Fin n → Measure ℝ)
    [∀ i, IsFiniteMeasure (ρ i)] [∀ i, NullSingletonClass (ρ i)]
    (hρ : ∀ i, ∀ᵐ u ∂ρ i, u ∈ Icc (0:ℝ) 1)
    (hpair : ∀ i, MeasurePreserving (fun ω ↦ (x i ω, t i ω)) (P i) ((ν i).prod (ρ i)))
    {v : ℝ → ℝ} (hv : Measurable v) (hmono : StrictAntiOn v (Icc (0:ℝ) 1))
    {η p m d C : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hgatt : ∀ s ∈ Icc (1-η) (1+η), ∀ i w z, g i (w,z) = s → x i z / v (t i z) = s)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJp : 0 < τ.real J)
    (hp : 0 < p) (hm : 0 < m)
    (hbase : ∀ s ∈ Icc (1-η) (1+η), ∀ u ∈ J, p ≤ ∏ i, factor P g s i u)
    (hmove : ∀ a ∈ Icc (1-η) (1+η), ∀ b ∈ Icc (1-η) (1+η), a ≤ b →
      ∀ u ∈ J, m*(b-a) ≤ ∑ i, (factor P g b i u - factor P g a i u))
    (hpilot : |duration τ P g 1 - C| ≤ d) (hd : d ≤ (τ.real J*p*m)*η/2)
    (hC : C ∈ Icc (1/2:ℝ) (3/4)) (k : ℕ) (hk : 4 ≤ k) :
    ∃ (j : ℕ) (hj : 0 < j) (hj1 : j+1 ≤ k) (r : ℝ), r ∈ Icc (0:ℝ) 1 ∧
      (j:ℝ)+r=((k:ℝ)+1)*C ∧
      let L := multiplier k j hj hj1 r
      let A := L ⁻¹' Icc (1-η) (1+η)
      let D := mixedLaw ((law τ P).map (maximum g)) k
      let c := τ.real J*p*m
      D.real Aᶜ * (c*η/2)^2 ≤ 1/(4*((k:ℝ)+1)) ∧
      c^2 * (∫ z in A, (L z - 1)^2 ∂D) ≤ 2/(4*((k:ℝ)+1)) + 2*d^2 ∧
      |∫ z in A, duration τ P g (L z) - C ∂D| ≤ D.real Aᶜ := by
  let μ := (law τ P).map (maximum g)
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (measurable_maximum g hg).aemeasurable
  obtain ⟨j,hj,hj1,r,hr,hindex⟩ := adjacent_indices k hk hC.1 hC.2
  refine ⟨j,hj,hj1,r,hr,hindex,?_⟩
  let L := multiplier k j hj hj1 r
  let A := L ⁻¹' Icc (1-η) (1+η)
  let D := mixedLaw μ k
  let c := τ.real J*p*m
  have hpos (s : ℝ) (hs : s ∈ Icc (1-η) (1+η)) : 0 < s := by
    linarith only [hη1,hs.1]
  have he (s : ℝ) (hs : 0 ≤ s) : orderCDF μ s = duration τ P g s :=
    cdf_eq_integrated_survival τ P g hg hs
  have ht : ∀ s ∈ Icc (1-η) (1+η), μ.real {s} = 0 :=
    fun s hs ↦ maximum_atom_zero τ P g hg x t ν ρ hρ hpair hv hmono (hpos s hs) (hgatt s hs)
  have hsl : ∀ a ∈ Icc (1-η) (1+η), ∀ b ∈ Icc (1-η) (1+η), a ≤ b →
      c*(b-a) ≤ orderCDF μ b - orderCDF μ a := by
    intro a ha b hb hab
    rw [he a (hpos a ha).le,he b (hpos b hb).le]
    exact duration_slope τ P g hg hJ hp.le hab (hbase a ha) (hmove a ha b hb hab)
  have h0 : |orderCDF μ 1 - C| ≤ d := by rw [he 1 zero_le_one]; exact hpilot
  have hC' : C ∈ Icc (0:ℝ) 1 := ⟨by linarith [hC.1],by linarith [hC.2]⟩
  obtain ⟨ha,hb,hc⟩ := calibration_guarantee μ k j hj hj1 r hr hindex hC' hη
    (mul_pos (mul_pos hJp hp) hm) h0 hd ht hsl
  refine ⟨ha,hb,?_⟩
  have hA : MeasurableSet A :=
    measurableSet_Icc.preimage (measurable_multiplier k j hj hj1 r)
  have heq : (∫ z in A, duration τ P g (L z) - C ∂D) =
      ∫ z in A, orderCDF μ (L z) - C ∂D := by
    apply setIntegral_congr_fun hA
    intro z hz
    exact congrArg (fun y ↦ y-C) (he _ (hpos _ hz).le).symm
  exact (congrArg abs heq).le.trans hc

end FreeOrder.Upper.Checkpoint
