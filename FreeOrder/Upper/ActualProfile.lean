import FreeOrder.Upper.ProfileSlope
import FreeOrder.Upper.CapLift
import FreeOrder.Upper.CensoredProduct

/-! Every bounded marginal with positive mean gives a point in the compact
profile family. Both the strict tail and the closed tail are supporting
slopes, so the argument is insensitive to a decision at equality. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Pooling
variable {n : ℕ} (P : Instance n) (i : Fin n)
def normalizedExcess (x : ℝ) := if 0 < x then excess P i x / moment P i else 0

variable (hB : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hμ : 0 < moment P i)

include hB in
lemma excess_int (x : ℝ) : Integrable (fun z => max (z-x) 0) (P.law i) := by
  have hi : Integrable id (P.law i) := (P.integrable_maximum_iff.mp
    (P.integrable_maximum_of_bounded hB)) i
  exact (hi.sub (integrable_const x)).sup (integrable_const 0)

include hB hμ in
theorem actual_support {x : ℝ} (hx : 0 < x)
    {E : Set ℝ} (hm : MeasurableSet E) (hl : Ioi x ⊆ E) (hu : E ⊆ Ici x) :
    SupportsTail (normalizedExcess P i) x ((P.law i).real E / moment P i) := by
  intro y hy
  rw [normalizedExcess,normalizedExcess,if_pos hx,if_pos hy,div_mul_eq_mul_div,
    ← add_div,div_le_div_iff_of_pos_right hμ]
  have hi := (integrable_const (μ:=P.law i) (x-y)).indicator hm
  have hsum : Integrable (fun z => max (z-x) 0 + E.indicator (fun _ => x-y) z) (P.law i) :=
    (excess_int P i hB x).add hi
  have h := integral_mono hsum (excess_int P i hB y)
    (show ∀ z, max (z-x) 0 + E.indicator (fun _ => x-y) z ≤ max (z-y) 0 by
      intro z
      by_cases h : z ∈ E
      · have hz : x ≤ z := hu h
        rw [indicator_of_mem h,max_eq_left (sub_nonneg.mpr hz)]
        linarith only [le_max_left (z-y) 0]
      · have hz : z ≤ x := le_of_not_gt (fun h' => h (hl h'))
        rw [indicator_of_notMem h,max_eq_right (sub_nonpos.mpr hz),add_zero]
        exact le_max_right _ _)
  rw [integral_add (excess_int P i hB x) hi,integral_indicator_const _ hm,smul_eq_mul] at h
  exact h

include hB hμ in
theorem strict_support {x : ℝ} (hx : 0 < x) :
    SupportsTail (normalizedExcess P i) x (tail P x i / moment P i) :=
  actual_support P i hB hμ hx measurableSet_Ioi (Subset.rfl) Ioi_subset_Ici_self

include hB hμ in
theorem actual_profile : normalizedExcess P i ∈ profiles := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x
    unfold normalizedExcess
    split
    · rename_i hx
      refine ⟨div_nonneg (excess_nonneg P i x) hμ.le,(div_le_one hμ).mpr ?_⟩
      have hi := (P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hB)) i
      apply integral_mono_ae (excess_int P i hB x) hi
      filter_upwards [P.nonnegative i] with z hz
      exact max_le (sub_le_self _ hx.le) hz
    exact ⟨le_rfl,zero_le_one⟩
  · exact fun x hx => if_neg (not_lt.mpr hx)
  · intro x hx
    have hz : excess P i x = 0 := by
      unfold excess
      apply integral_eq_zero_of_ae
      filter_upwards [hB i] with z hz
      exact max_eq_right (sub_nonpos.mpr (hz.trans hx))
    simp [normalizedExcess,hz]
  · intro x y hx hxy
    rw [normalizedExcess,normalizedExcess,if_pos hx,if_pos (hx.trans_le hxy),
      div_le_div_iff_of_pos_right hμ]
    exact integral_mono (excess_int P i hB y) (excess_int P i hB x)
      fun z => max_le_max (sub_le_sub_left hxy z) le_rfl
  · intro x y hx hxy
    have ht := strict_support P i hB hμ hx y (hx.trans_le hxy)
    have he : x * (tail P x i / moment P i) ≤ 1 := by
      rw [← mul_div_assoc,div_le_one hμ]
      have hi := (P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hB)) i
      have h := mul_meas_ge_le_integral_of_nonneg (f:=id) (P.nonnegative i) hi x
      exact (mul_le_mul_of_nonneg_left (measureReal_mono
        (show Ioi x ⊆ {z : ℝ | x ≤ id z} from fun z hz => show x ≤ z from le_of_lt hz))
        hx.le).trans h
    linarith only [mul_le_mul_of_nonneg_left ht hx.le,
      mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hxy)]
  intro x y a b hx hy ha hb hab
  have hxy : 0 < a*x+b*y := by
    rcases ha.eq_or_lt with he|he
    · rw [← he,zero_add] at hab
      rw [← he,hab,zero_mul,zero_add,one_mul]
      exact hy
    exact add_pos_of_pos_of_nonneg (mul_pos he hx) (mul_nonneg hb hy.le)
  rw [normalizedExcess,normalizedExcess,normalizedExcess,if_pos hxy,if_pos hx,if_pos hy,
    ← mul_div_assoc,← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right hμ]
  have hi := (excess_int P i hB x).const_mul a
  have hj := (excess_int P i hB y).const_mul b
  unfold excess
  rw [← integral_const_mul,← integral_const_mul,← integral_add hi hj]
  have hsum : Integrable (fun z => a*max (z-x) 0 + b*max (z-y) 0) (P.law i) := hi.add hj
  apply integral_mono (excess_int P i hB _) hsum
  intro z
  change max (z-(a*x+b*y)) 0 ≤ a * max (z-x) 0 + b * max (z-y) 0
  apply max_le
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left (z-x) 0) ha,
      mul_le_mul_of_nonneg_left (le_max_left (z-y) 0) hb,congrArg (fun t => t*z) hab]
  exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

def actualProfile (hB : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hμ : 0 < moment P i) : ProfileSpace :=
  ⟨normalizedExcess P i,actual_profile P i hB hμ⟩

end FreeOrder.Upper.Pooling
end
