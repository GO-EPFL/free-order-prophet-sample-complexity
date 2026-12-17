import FreeOrder.Upper.DualClock
import FreeOrder.Upper.Flow

/-! Express the entropy reference curve in value coordinates. The slope
is continuous up to the two endpoints even when the marginal laws have atoms. -/
noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper.DualClock

def path (g : ℝ → ℝ) (t : ℝ) := Z (elapsedTime g t)
def slope (g : ℝ → ℝ) (t : ℝ) := velocity (path g t) / g t

variable {g : ℝ → ℝ} {V b t : ℝ}

lemma clock_strict (hg : Continuous g) (hp : ∀ x, 0 < g x) : StrictMono (elapsedTime g) :=
  strictMono_of_hasDerivAt_pos (elapsed_derivative hg hp)
    (fun x => one_div_pos.mpr (hp x))

lemma clock_zero (g : ℝ → ℝ) : elapsedTime g 0 = 0 := by simp [elapsedTime]

lemma clock_continuous (hg : Continuous g) (hp : ∀ x, 0 < g x) :
    Continuous (elapsedTime g) :=
  continuous_iff_continuousAt.mpr fun x => (elapsed_derivative hg hp x).continuousAt

lemma path_continuous (hg : Continuous g) (hp : ∀ x, 0 < g x) :
    Continuous (path g) := Z_continuous.comp (clock_continuous hg hp)

lemma slope_continuous (hg : Continuous g) (hp : ∀ x, 0 < g x) :
    Continuous (slope g) :=
  (velocity_continuous.comp (path_continuous hg hp)).div hg (fun x => (hp x).ne')

lemma path_deriv (hg : Continuous g) (hp : ∀ x, 0 < g x)
    (he : elapsedTime g V = 1) (ht : t ∈ Ioo 0 V) :
    HasDerivAt (path g) (slope g t) t := by
  have hmono := clock_strict hg hp
  have ht' : elapsedTime g t ∈ Ioo (0:ℝ) 1 :=
    ⟨(clock_zero g).symm.trans_lt (hmono ht.1), (hmono ht.2).trans_eq he⟩
  have hd := (Z_deriv ht').comp t (elapsed_derivative hg hp t)
  rw [← mul_div_assoc, mul_one] at hd
  exact hd

lemma clock_upper (hg : Continuous g) (hb : 0 < b) (hlo : ∀ x, b ≤ g x) (ht : 0 ≤ t) :
    elapsedTime g t ≤ t/b := by
  rcases ht.eq_or_lt with h|h
  · subst t; simp [clock_zero]
  have hp := fun x => hb.trans_le (hlo x)
  obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope (elapsedTime g) (fun s => 1/g s)
    h (clock_continuous hg hp).continuousOn (fun t _ => elapsed_derivative hg hp t)
  rw [clock_zero,sub_zero,sub_zero] at hs
  have hu := (div_le_iff₀ h).mp (hs.symm.trans_le (one_div_le_one_div_of_le hb (hlo s)))
  rwa [one_div,inv_mul_eq_div] at hu

lemma path_eq_integral (hg : Continuous g) (hp : ∀ x, 0 < g x)
    (he : elapsedTime g V = 1) (ht : t ∈ Icc 0 V) :
    path g t = ∫ s in Ioc 0 t, slope g s := by
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (path g) (slope g s) s :=
    path_deriv hg hp he ⟨hs.1,hs.2.trans_le ht.2⟩
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (path_continuous hg hp).continuousOn hd ((slope_continuous hg hp).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le ht.1, show path g 0 = 0 by rw [path,clock_zero,Z_zero],
    sub_zero] at hi
  exact hi.symm

theorem path_data (hg : Continuous g) (hb : 0 < b) (hlo : ∀ x, b ≤ g x)
    (he : elapsedTime g V = 1) :
    0 < V ∧ Continuous (path g) ∧ IntegrableOn (slope g) (Ioc 0 V) ∧
    (∀ t ∈ Ioc 0 V, path g t = ∫ s in Ioc 0 t, slope g s) ∧
    (∫ s in Ioc 0 V, slope g s) = 1 ∧
    (∀ t ∈ Ioc 0 V, 0 < path g t) ∧
    (∀ s ∈ Ioc 0 V, slope g s * g s =
      Cert.IID.Scalar.fraction⁻¹-1+path g s * (1-Real.log (path g s))) ∧
    ∀ t ∈ Icc 0 V, 0 ≤ path g t ∧ path g t ≤ (2/b)*t := by
  have hp := fun x => hb.trans_le (hlo x)
  have hmono := clock_strict hg hp
  have hv : 0 < V := hmono.lt_iff_lt.mp (by rw [clock_zero,he]; exact zero_lt_one)
  refine ⟨hv,path_continuous hg hp,
    (slope_continuous hg hp).integrableOn_Icc.mono_set Ioc_subset_Icc_self,
    fun _ ht => path_eq_integral hg hp he (Ioc_subset_Icc_self ht),?_,?_,?_,?_⟩
  · rw [← path_eq_integral hg hp he (right_mem_Icc.mpr hv.le),path,he,Z_one]
  · intro t ht
    exact Z_positive ⟨(clock_zero g).symm.trans_lt (hmono ht.1),
      (hmono.monotone ht.2).trans_eq he⟩
  · intro s _
    rw [slope,div_mul_cancel₀ _ (hp _).ne']
    rfl
  intro t ht
  have ht' : elapsedTime g t ∈ Icc (0:ℝ) 1 :=
    ⟨(clock_zero g).symm.trans_le (hmono.monotone ht.1),(hmono.monotone ht.2).trans_eq he⟩
  refine ⟨(Z_range _).1,(Z_le ht').trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (clock_upper hg hb hlo ht.1)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end FreeOrder.Upper.DualClock
end
