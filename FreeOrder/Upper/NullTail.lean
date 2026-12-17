import FreeOrder.Upper.ClockGain
import FreeOrder.Lower.HKIdentity

/-! A null profile has the proportional tail on the interior of the
tested interval, and is identically zero above its upper endpoint.
The integrals of its tail then agree with the reference hazards. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock FreeOrder.FullInfo FreeOrder.Lower.HillKertz
local notation "C₀" => Cert.IID.Scalar.fraction

lemma fraction_lt : C₀ < 1 := by linarith only [Cert.IID.Scalar.fractionBounds.2]

def refCDF (b x : ℝ) := (curve fraction_pos fraction_lt).G (x/b)
def refIntensity (b x : ℝ) := intensity fraction_pos fraction_lt (x/b)
def refOption (b x : ℝ) := b * generator fraction_pos fraction_lt (x/b)
def profileTail (f : ℝ → ℝ) (x : ℝ) := -deriv f x

variable {η b s x t : ℝ} {f : ℝ → ℝ}

lemma refCDF_path (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    refCDF b (referencePath b t) = Z t := by
  rw [refCDF,reference_coordinate b ht,mul_div_cancel_left₀ _ hb.ne']
  exact inverse_coordinate fraction_pos fraction_lt (Z_range t)

lemma refOption_path (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    refOption b (referencePath b t) = b/referenceSurvival t := by
  have he : refOption b (referencePath b t) = b*(1/denom C₀ (refCDF b (referencePath b t))) := rfl
  rw [he,refCDF_path hb ht,← reference_denom,← mul_div_assoc,mul_one]

lemma refOption_deriv (hb : 0 < b) (hx : x ∈ Ioo 0 (referencePath b 1)) :
    HasDerivAt (refOption b) (-refIntensity b x) x := by
  have htop := hx.2
  rw [reference_coordinate b (right_mem_Icc.mpr zero_le_one),Z_one,mul_comm] at htop
  have hmem : x/b ∈ Ioo 0 (coordinate C₀ 1) := ⟨div_pos hx.1 hb,(div_lt_iff₀ hb).mpr htop⟩
  have hd := ((generator_derivative fraction_pos fraction_lt hmem).comp x
    ((hasDerivAt_id' x).div_const b)).const_mul b
  rw [show b*(-intensity fraction_pos fraction_lt (x/b)*(1/b)) = -refIntensity b x by
    unfold refIntensity; field_simp] at hd
  exact hd

lemma shape_values (hb : 0 < b) (hη : η ∈ Ioo (0:ℝ) 1)
    (hshape : ∀ u ∈ Icc η 1, f (referencePath b u) = s*(b/referenceSurvival u-b))
    (hx : x ∈ Icc (referencePath b η) (referencePath b 1)) :
    f x = s*(refOption b x-b) := by
  obtain ⟨u,hu,rfl⟩ := intermediate_value_Icc hη.2.le
    (reference_path_continuous b).continuousOn hx
  rw [hshape u hu,refOption_path hb ⟨hη.1.le.trans hu.1,hu.2⟩]

lemma shape_tail (hb : 0 < b) (hη : η ∈ Ioo (0:ℝ) 1)
    (hshape : ∀ u ∈ Icc η 1, f (referencePath b u) = s*(b/referenceSurvival u-b))
    (hx : x ∈ Ioo (referencePath b η) (referencePath b 1)) :
    profileTail f x = s*refIntensity b x := by
  have hd := ((refOption_deriv hb ⟨(reference_value_pos hb hη.1).trans hx.1,hx.2⟩).sub_const b).const_mul s
  have hf : HasDerivAt f (s * -refIntensity b x) x := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact shape_values hb hη hshape hy
  rw [profileTail,hf.deriv,mul_neg,neg_neg]

lemma shape_zero (hb : 0 < b)
    (hshape : ∀ u ∈ Icc η 1, f (referencePath b u) = s*(b/referenceSurvival u-b))
    (hη : η ≤ 1) (hm : AntitoneOn f (Ioi 0)) (hs : ∀ y ≥ 1, f y = 0)
    (hx : referencePath b 1 ≤ x) : f x = 0 := by
  have hv := reference_value_pos hb zero_lt_one
  have htop := hshape 1 (right_mem_Icc.mpr hη)
  rw [reference_start,div_one,sub_self,mul_zero] at htop
  have hx' : 0 < x := hv.trans_le hx
  exact le_antisymm ((hm hv hx' hx).trans_eq htop)
    ((hs _ (le_max_right x 1)).symm.trans_le (hm hx'
      (show 0 < max x 1 from zero_lt_one.trans_le (le_max_right _ _)) (le_max_left _ _)))

lemma shape_zero_tail (hb : 0 < b)
    (hshape : ∀ u ∈ Icc η 1, f (referencePath b u) = s*(b/referenceSurvival u-b))
    (hη : η ≤ 1) (hm : AntitoneOn f (Ioi 0)) (hs : ∀ y ≥ 1, f y = 0)
    (hx : referencePath b 1 < x) : profileTail f x = 0 := by
  have hd : HasDerivAt f 0 x := by
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    exact shape_zero hb hshape hη hm hs (le_of_lt hy)
  rw [profileTail,hd.deriv,neg_zero]

def profileHazard (f : ℝ → ℝ) (b t : ℝ) :=
  ∫ u in Icc t 1, profileTail f (referencePath b u)

lemma hazard_eq_integral (ht : t ∈ Ioc (0:ℝ) 1) :
    (∫ u in Icc t 1, -Real.log (Z u)) = refHazard t := by
  have h := congrArg Real.log (reference_cumulative ht)
  rw [Real.log_exp] at h
  exact neg_eq_iff_eq_neg.mp h

theorem hazard_proportional (hb : 0 < b) (hη : η ∈ Ioo (0:ℝ) 1)
    (hshape : ∀ u ∈ Icc η 1, f (referencePath b u) = s*(b/referenceSurvival u-b))
    (ht : t ∈ Icc η 1) :
    profileHazard f b t = s*refHazard t := by
  have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨hη.1.trans_le ht.1,ht.2⟩
  rw [profileHazard,← hazard_eq_integral ht',← integral_const_mul,
    integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hmem : referencePath b u ∈ Ioo (referencePath b η) (referencePath b 1) :=
    ⟨reference_path_strict hb (ht.1.trans_lt hu.1),reference_path_strict hb hu.2⟩
  have he : refIntensity b (referencePath b u) = -Real.log (Z u) :=
    congrArg (fun y => -Real.log y) (refCDF_path hb ⟨ht'.1.le.trans hu.1.le,hu.2.le⟩)
  exact (shape_tail hb hη hshape hmem).trans (congrArg (s*·) he)

end FreeOrder.Upper.Pooling
end
