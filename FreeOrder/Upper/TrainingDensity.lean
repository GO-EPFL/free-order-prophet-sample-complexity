import FreeOrder.Upper.RealizedTilt
import FreeOrder.Upper.SampleHazard
import FreeOrder.Upper.ClockSampler

/-! The main clock uses one observation for the centered hazard and a
fixed number for the projected excess. Each training realization is
a valid density, and its mean is the analytic inspection density. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Pooling
open scoped Classical
namespace FreeOrder.Upper.Clock
variable {n m : ℕ} {η a t ζ : ℝ} {X : ℝ → ℝ}

abbrev Draws (m : ℕ) := (ℝ × ℝ) × Signals m
def drawLaw (P : Instance n) (i : Fin n) (m : ℕ) :=
  (marks P i).prod (Measure.pi (fun _ : Fin m => marks P i))
instance drawLaw_prob (P : Instance n) (i : Fin n) (m : ℕ) : IsProbabilityMeasure (drawLaw P i m) := by
  unfold drawLaw; infer_instance

def change (η a ζ : ℝ) (X : ℝ → ℝ) (z : Draws m) (t : ℝ) :=
  2/5 * (sampleHazard a X z.1 t - sampleCenter η a X z.1) +
    ζ * simulatedProjection η a X z.2 t

def density (η a ζ : ℝ) (X : ℝ → ℝ) (z : Draws m) (t : ℝ) :=
  1 + (Icc η 1).indicator (change η a ζ X z) (1-t)

lemma change_int (hη : η ∈ Ico (0:ℝ) 1) (hX : Measurable X) (z : Draws m) (a ζ : ℝ) :
    IntegrableOn (change η a ζ X z) (Icc η 1) :=
  (((sampleHazard_int a hX z.1 hη.1).sub' (integrable_const _)).const_mul _).add
    ((prefix_adjustment_integrable (realized_integrable a hX z.2 η)).const_mul _)

lemma change_zero (hη : η ∈ Ico (0:ℝ) 1) (hX : Measurable X) (z : Draws m) (a ζ : ℝ) :
    (∫ t in Icc η 1, change η a ζ X z t) = 0 := by
  have hi := sampleHazard_int a hX z.1 hη.1
  have hj : IntegrableOn (simulatedProjection η a X z.2) (Icc η 1) :=
    prefix_adjustment_integrable (realized_integrable a hX z.2 η)
  unfold change
  rw [integral_add ((hi.sub' (integrable_const _)).const_mul _) (hj.const_mul ζ),
    integral_const_mul,integral_const_mul,simulated_zero hη hX,
    integral_sub hi (integrable_const _),setIntegral_const,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hη.2.le),smul_eq_mul,sampleCenter,
    mul_div_cancel₀ _ (sub_pos.mpr hη.2).ne']
  ring

theorem density_bounds (hη : η ∈ Ico (0:ℝ) 1) (hX : Measurable X)
    (hζ : |ζ| *(projectionNorm η*2) ≤ 1/5) (z : Draws m) (t : ℝ) :
    density η a ζ X z t ∈ Icc (2/5:ℝ) (8/5) := by
  by_cases ht : 1-t ∈ Icc η 1
  · rw [density,indicator_of_mem ht,change]
    have h := sampleHazard_unit a X z.1 (hη.1.trans ht.1)
    have c := sampleCenter_unit a X z.1 hη
    have hp : |ζ*simulatedProjection η a X z.2 (1-t)| ≤ 1/5 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (simulated_bound hη hX _ ht) (abs_nonneg _)).trans hζ
    constructor <;> linarith only [h.1,h.2,c.1,c.2,(abs_le.mp hp).1,(abs_le.mp hp).2]
  rw [density,indicator_of_notMem ht]
  constructor <;> norm_num

theorem density_integral (hη : η ∈ Ico (0:ℝ) 1) (hX : Measurable X)
    (z : Draws m) (a ζ : ℝ) :
    Integrable (density η a ζ X z) timeLaw ∧ (∫ t, density η a ζ X z t ∂timeLaw) = 1 := by
  let f := (Icc η 1).indicator (change η a ζ X z)
  have he : Icc η 1 ∩ Icc (0:ℝ) 1 = Icc η 1 := inter_eq_left.mpr (Icc_subset_Icc hη.1 le_rfl)
  have hi : IntegrableOn f (Icc 0 1) := by
    rw [show f = _ from rfl,integrableOn_indicator_iff measurableSet_Icc,he]
    exact change_int hη hX z a ζ
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hi
  have hk : IntervalIntegrable (fun t => f (1-t)) volume 0 1 := by
    simpa only [sub_self,sub_zero] using (hj.comp_sub_left 1).symm
  have hl : Integrable (fun t => f (1-t)) timeLaw :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hk
  have hz : (∫ t, f (1-t) ∂timeLaw) = 0 := by
    rw [timeLaw,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left f 1,sub_self,sub_zero,
      intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
    unfold f
    rw [integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,he]
    exact change_zero hη hX z a ζ
  refine ⟨(integrable_const _).add hl,?_⟩
  change (∫ t, 1 + f (1-t) ∂timeLaw) = 1
  rw [integral_add (integrable_const _) hl,hz]; simp

end FreeOrder.Upper.Clock
end
