import FreeOrder.FullInfo.GroupTails
import FreeOrder.FullInfo.Benchmark
import FreeOrder.FullInfo.Slopes
import FreeOrder.FullInfo.Panels

/-! A level-set form of the large-mean improvement. It applies to
integrable distributions with atoms and needs no limiting tie convention. -/
noncomputable section
open Cert Cert.Path Cert.Order Cert.RealBridge Finset MeasureTheory ProbabilityTheory
open scoped Classical
namespace FreeOrder.FullInfo

lemma exp_lower_survival {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    Real.exp (-2*x) ≤ 1-x := by
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x))
    (by linarith : 0 ≤ 1-x)
  nlinarith only [he, mul_nonneg hx (sub_nonneg.mpr hx')]

variable {I : Type*} [Fintype I] [DecidableEq I] {α y h K : ℝ}

omit [DecidableEq I] in
lemma outside_product (p : I → ℝ) (hn : ∀ j, 0 ≤ p j) (s : Finset I)
    (hs : ∀ j ∈ s, p j ≤ 1/2) (hK : (∑ j, p j) ≤ K) :
    Real.exp (-2*K) ≤ ∏ j ∈ s, (1-p j) := by
  have hu : (∑ j ∈ s, p j) ≤ K :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hn j).trans hK
  have he : Real.exp (-2*K) ≤ Real.exp (∑ j ∈ s, -2*p j) := by
    rw [← Finset.mul_sum,Real.exp_le_exp]
    linarith
  rw [Real.exp_sum] at he
  exact he.trans (Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le)
    (fun j hj => exp_lower_survival (hn j) (hs j hj)))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : I → Ω → ℝ}

theorem strict_large_mean [Nontrivial I] (ha : Params α) (hload : loadEstimate α)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hX : iIndepFun X μ)
    (hK : (∑ i, ∫ w, X i w ∂μ) ≤ K)
    (hy : 0 < y) (hh : 0 < h) (hh' : h ≤ 1/2)
    (i : I) (htail : h ≤ reach μ (X i) y) :
    ∃ o : List I, Full o ∧ γ α * (∫ w, prophet X w ∂μ) +
      y*h^2*Real.exp (-4*K/y) / 8000 ≤ evaluate (option μ X) o := by
  let p := fun j => reach μ (X j) y
  let s := univ.filter (fun j => h ≤ p j)
  have hMarkov (j : I) : y * p j ≤ ∫ w, X j w ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (hn j) (hi j) y
  have hB (j : I) (hj : j ∈ s) : y*h ≤ ∫ w, X j w ∂μ :=
    (mul_le_mul_of_nonneg_left (mem_filter.mp hj).2 hy.le).trans (hMarkov j)
  have he : i ∈ s := mem_filter.mpr ⟨mem_univ _,htail⟩
  have hu : (∑ j, p j) ≤ K/y := by
    rw [le_div_iff₀ hy,mul_comm,Finset.mul_sum]
    exact (sum_le_sum fun j _ => hMarkov j).trans hK
  have hs (j : I) (hj : j ∈ sᶜ) : p j ≤ 1/2 := by
    by_contra! hv
    exact mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,hh'.trans hv.le⟩)
  have hp := outside_product p (fun _ => measureReal_nonneg) sᶜ hs hu
  have hsq : Real.exp (-4*K/y) ≤ (∏ j ∈ sᶜ, (1-p j))^2 := by
    rw [show -4*K/y = -2*(K/y) + -2*(K/y) by ring,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hp 2
  obtain ⟨o,ho,hpay⟩ := strict_group_bound ha hload hm hi hn hX y s he
    (mul_pos hy hh).le hB
  refine ⟨o,ho,le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_
    (by norm_num : (0:ℝ) ≤ 8000))) hpay⟩
  rw [show y*h^2*Real.exp (-4*K/y) = y*h*(h*Real.exp (-4*K/y)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul htail hsq (Real.exp_pos _).le
    (hh.le.trans htail)) (mul_pos hy hh).le

theorem load_of_search
    (small : Cert.firstFailure Cert.makeTable Cert.initial 85 = none)
    (large : ∀ p ∈ Cert.panels, ∀ j : Cert.Large.Kind,
        Cert.Large.search Cert.Large.make p j (Cert.Large.start p j) 90 = none) :
    loadEstimate Cert.Scalar.root :=
  fun p => p.individual Cert.Scalar.calibrated Cert.Scalar.calibratedMean
    (small_check_iff_search.mpr small) (large_check_iff_search.mpr large)

theorem actual_ratio_of_search
    (small : Cert.firstFailure Cert.makeTable Cert.initial 85 = none)
    (large : ∀ p ∈ Cert.panels, ∀ j : Cert.Large.Kind,
        Cert.Large.search Cert.Large.make p j (Cert.Large.start p j) 90 = none) :
    FreeOrder.Model.optimalCompetitiveRatio = Cert.Scalar.fraction :=
  actual_ratio_eq (small_check_iff_search.mpr small) (large_check_iff_search.mpr large)

end FreeOrder.FullInfo
end
