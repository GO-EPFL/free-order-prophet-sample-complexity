import FreeOrder.Upper.ReserveMargin
import FreeOrder.Lower.HKWorld

/-! The two missing mean shares on a null profile are controlled by one
quantity, the drop of the reference generator from zero to the cutoff.
The drop tends uniformly to zero over every compact range of scales. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock FreeOrder.FullInfo FreeOrder.Lower.HillKertz
local notation "C₀" => Cert.IID.Scalar.fraction
variable {η b s a c r y δ b₀ : ℝ} {f : ℝ → ℝ}

def unitDrop (t : ℝ) :=
  generator fraction_pos fraction_lt 0 - generator fraction_pos fraction_lt t

lemma unit_drop_control {t : ℝ} (ht : 0 < t) :
    t * intensity fraction_pos fraction_lt t ≤ unitDrop t := by
  have hI : IntegrableOn (intensity fraction_pos fraction_lt) (Ioi 0) := by
    simpa using log_moment fraction_pos fraction_lt 1 one_ne_zero
  have hl : intensity fraction_pos fraction_lt t * volume.real (Ioc 0 t) ≤
      ∫ x in Ioc 0 t, intensity fraction_pos fraction_lt x := by
    apply setIntegral_ge_of_const_le_real measurableSet_Ioc
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) _ (hI.mono_set Ioc_subset_Ioi_self)
    intro x hx
    exact neg_le_neg (Real.log_le_log (G_positive fraction_pos fraction_lt hx.1)
      ((curve fraction_pos fraction_lt).mono hx.2))
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left ht.le,mul_comm] at hl
  rw [unitDrop,generator_tail _ _ le_rfl,generator_tail _ _ ht.le,
    split_tail _ hI le_rfl ht.le]
  linarith only [hl]

lemma unit_drop_small (hδ : 0 < δ) :
    ∃ t₀ > 0, ∀ t ∈ Icc (0:ℝ) t₀, unitDrop t ≤ δ * (C₀/(1-C₀)) := by
  have h0 : unitDrop 0 = 0 := by simp [unitDrop]
  have hc : Continuous unitDrop :=
    continuous_const.sub (generator_continuous fraction_pos fraction_lt)
  have hp := mul_pos hδ (div_pos fraction_pos (sub_pos.mpr fraction_lt))
  have hh := hc.continuousAt.eventually (gt_mem_nhds (h0.trans_lt hp))
  obtain ⟨t,ht,hu⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨t/2, half_pos ht,fun x hx => le_of_lt (hu ?_)⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
  exact hx.2.trans_lt (half_lt_self ht)

def amplitude (s b : ℝ) := s*b*C₀/(1-C₀)

lemma missing_share (hb : 0 < b) (hη : η ∈ Ioo (0:ℝ) 1)
    (hs : 0 ≤ s) (hshape : ∀ u ∈ Icc η 1, f (referencePath b u) = s*(b/referenceSurvival u-b))
    (ha : a ∈ Ioo (referencePath b η) (referencePath b 1))
    (hδ : unitDrop (a/b) ≤ δ * (C₀/(1-C₀)))
    (hy : y = a * profileTail f a)
    (he : c+r = 1-f a-y) :
    0 ≤ y ∧ y ≤ δ * amplitude s b ∧ 1 ≤ c+r+amplitude s b ∧
      c+r+amplitude s b ≤ 1 + δ * amplitude s b := by
  have hp := (reference_value_pos hb hη.1).trans ha.1
  have h0 : generator fraction_pos fraction_lt 0 = 1/(1-C₀) := by
    simp only [generator,(curve fraction_pos fraction_lt).zero,denom,clockCoordinate,
      zero_mul,sub_zero,mul_one]
  have hθ : amplitude s b - f a = s*b*unitDrop (a/b) := by
    rw [amplitude,shape_values hb hη hshape (Ioo_subset_Icc_self ha),refOption,unitDrop,h0]
    have hne := (sub_pos.mpr fraction_lt).ne'
    field_simp
    ring
  have hyl : y = s*b * (a/b * intensity fraction_pos fraction_lt (a/b)) := by
    rw [hy,shape_tail hb hη hshape ha,refIntensity]
    field_simp
  have h1 := div_pos hp hb
  have hyn : 0 ≤ y := by
    rw [hyl]
    exact mul_nonneg (mul_nonneg hs hb.le)
      (mul_nonneg h1.le (intensity_nonneg fraction_pos fraction_lt h1))
  have hyl' : y ≤ amplitude s b - f a := by
    rw [hyl,hθ]
    exact mul_le_mul_of_nonneg_left (unit_drop_control h1) (mul_nonneg hs hb.le)
  have hu : amplitude s b - f a ≤ δ * amplitude s b := by
    rw [hθ]
    exact (mul_le_mul_of_nonneg_left hδ (mul_nonneg hs hb.le)).trans_eq
      (by unfold amplitude; ring)
  exact ⟨hyn,hyl'.trans hu,by linarith only [he,hyl'],by linarith only [he,hyn,hu]⟩

end FreeOrder.Upper.Pooling
end
