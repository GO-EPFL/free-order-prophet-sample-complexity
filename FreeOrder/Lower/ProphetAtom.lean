import FreeOrder.Lower.EulerDefect
import FreeOrder.Model.Instance

/-!
# Realizing the prophet with one shared rare atom

We compute the finite maximum from product measures and layer cake.
No regularity or continuity of the ordinary marginal is needed.
-/
noncomputable section
open MeasureTheory Set FreeOrder.Model
open scoped Classical
namespace FreeOrder.Lower

theorem all_offers_below {n : ℕ} (P : Instance n) {μ : Measure ℝ}
    (hiid : ∀ i, P.law i = μ) (t : ℝ) :
    P.valuesLaw.real {x | ∀ i, x i ≤ t} = (μ.real (Iic t))^n := by
  have he : {x : Fin n → ℝ | ∀ i, x i ≤ t} = univ.pi (fun _ => Iic t) := by
    ext x
    simp only [mem_setOf_eq, mem_pi, mem_univ, forall_true_left, mem_Iic]
  unfold Instance.valuesLaw
  rw [he, measureReal_def, Measure.pi_pi]
  simp only [hiid, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, measureReal_def]

theorem replaceLaw_cdf {μ : Measure ℝ} {p H t : ℝ} (hp : p ≤ 1) (ht : t < H) :
    (replaceLaw μ p H).real (Iic t) = (1-p) * μ.real (Iic t) := by
  simp only [measureReal_def, replaceLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem
      (show H ∉ Iic t from not_le.mpr ht), smul_eq_mul, mul_zero,
    add_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp)]

/-- Exact CDF on the entire interval below the atom. -/
theorem all_replaced_below {n : ℕ} (P : Instance n) {μ : Measure ℝ}
    {p H t : ℝ} (hiid : ∀ i, P.law i = replaceLaw μ p H) (hp : p ≤ 1) (ht : t < H) :
    P.valuesLaw.real {x | ∀ i, x i ≤ t} = (1-p)^n * (μ.real (Iic t))^n := by
  rw [all_offers_below P hiid t, replaceLaw_cdf hp ht, mul_pow]

theorem maximum_integral_on_bounded {n : ℕ} (P : Instance n) {H : ℝ} (hH : 0 ≤ H)
    (hbdd : ∀ i, ∀ᵐ x ∂P.law i, x ≤ H) :
    P.expectedMaximum = ∫ t in Ioo 0 H, 1-P.valuesLaw.real {x | ∀ i, x i ≤ t} := by
  have hmax : ∀ᵐ x ∂P.valuesLaw, Instance.maximum x ≤ H := by
    have h : ∀ᵐ x ∂P.valuesLaw, ∀ i, x i ≤ H := by
      rw [ae_all_iff]
      intro i
      exact (measurePreserving_eval P.law i).quasiMeasurePreserving.ae (hbdd i)
    exact h.mono fun x hx => Instance.maximum_le x hH hx
  have hp : 0 ≤ᵐ[P.valuesLaw] (Instance.maximum (n := n)) :=
    Filter.Eventually.of_forall Instance.maximum_nonnegative
  let f := fun t : ℝ => 1-P.valuesLaw.real {x | ∀ i, x i ≤ t}
  unfold Instance.expectedMaximum
  rw [(P.integrable_maximum_of_bounded hbdd).integral_eq_integral_meas_lt hp]
  change _ = ∫ t in Ioo 0 H, f t
  rw [← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  by_cases h : t < H
  · rw [indicator_of_mem (show t ∈ Iio H from h)]
    have he : {x : Fin n → ℝ | t < Instance.maximum x} =
        {x : Fin n → ℝ | ∀ i, x i ≤ t}ᶜ := by
      ext x
      change t < Instance.maximum x ↔ ¬ ∀ i, x i ≤ t
      rw [← not_le]
      apply not_congr
      exact ⟨fun h i => (Instance.le_maximum x i).trans h,
        fun h => Instance.maximum_le x (le_of_lt ht) h⟩
    have hm : MeasurableSet {x : Fin n → ℝ | ∀ i, x i ≤ t} := by
      simp only [setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
    change P.valuesLaw.real {x | t < Instance.maximum x} = f t
    rw [he, measureReal_compl hm, probReal_univ]
  · rw [indicator_of_notMem (show t ∉ Iio H from h)]
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    simpa only [not_not] using (ae_iff.mp (hmax.mono fun _ hx => not_lt.mpr (hx.trans (not_lt.mp h))))

theorem maximum_factor_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ] (n : ℕ) (H : ℝ) :
    IntegrableOn (fun t => 1 - (μ.real (Iic t)) ^ n) (Ioo 0 H) := by
  have hmono : Monotone (fun t : ℝ => μ.real (Iic t)) :=
    fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  have hv : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 H)) :=
    ⟨by rw [Measure.restrict_apply_univ]; rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  haveI := hv
  have hm : Measurable (fun t => 1 - (μ.real (Iic t)) ^ n) :=
    measurable_const.sub (hmono.measurable.pow_const _)
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro x
  have ht : μ.real (Iic x) ≤ 1 := by
    simp
  have h₀ := pow_nonneg (show 0 ≤ μ.real (Iic x) from measureReal_nonneg) n
  have h₁ := pow_le_one₀ (show 0 ≤ μ.real (Iic x) from measureReal_nonneg) ht (n := n)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem prophet_replacement_exact {n : ℕ} (P : Instance n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {p H : ℝ} (hiid : ∀ i, P.law i = replaceLaw μ p H)
    (hH : 0 ≤ H) (hp : p ≤ 1) (hbdd : ∀ i, ∀ᵐ x ∂P.law i, x ≤ H) :
    P.expectedMaximum = (1-p)^n * (∫ t in Ioo 0 H, 1-(μ.real (Iic t))^n) +
      (1-(1-p)^n)*H := by
  rw [maximum_integral_on_bounded P hH hbdd]
  have h₀ := maximum_factor_integrable (μ := μ) n H
  calc
    _ = ∫ t in Ioo 0 H, (1-p)^n * (1-(μ.real (Iic t))^n) + (1-(1-p)^n) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [all_replaced_below P hiid hp ht.2]
      ring
    _ = _ := by
      rw [integral_add (h₀.const_mul _) (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)),
        integral_const_mul, setIntegral_const, Real.volume_real_Ioo,
        sub_zero, max_eq_left hH, smul_eq_mul]
      ring

/-- The pair-corrected union bound holds uniformly, including empty products. -/
theorem coin_union_bounds {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (n : ℕ) :
    n*p - (n*p)^2/2 ≤ 1 - (1-p)^n ∧ 1 - (1-p)^n ≤ n*p := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp' : 0 ≤ p := hp.1
    have hq' : 0 ≤ 1-p := sub_nonneg.mpr hp.2
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    rw [Nat.cast_succ, pow_succ (1-p) n]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right ih.1 hq', sq_nonneg p,
        mul_nonneg hp' (sq_nonneg ((n:ℝ)*p))]
    · nlinarith only [mul_le_mul_of_nonneg_right ih.2 hq', mul_nonneg hn (sq_nonneg p)]

/-- Lower-bound paper equation (9.5), for the actual objective.
The hypothesis about the ordinary CDF merely names its integrated maximum. -/
theorem prophet_replacement_bounds {n : ℕ} (P : Instance n)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {p H b M : ℝ}
    (hiid : ∀ i, P.law i = replaceLaw μ p H) (hp : p ∈ Icc (0:ℝ) 1)
    (hH : 0 < H) (hbdd : ∀ i, ∀ᵐ x ∂P.law i, x ≤ H)
    (hb : n*p*H = b) (hM : M = ∫ t in Ioo 0 H, 1-(μ.real (Iic t))^n) :
    M+b-(M*b+b^2/2)/H ≤ P.expectedMaximum ∧ P.expectedMaximum ≤ M+b := by
  have hm : 0 ≤ M := by
    rw [hM]
    exact integral_nonneg fun x => sub_nonneg.mpr
      (pow_le_one₀ (show 0 ≤ μ.real (Iic x) from measureReal_nonneg) (by simp))
  have hcoin := coin_union_bounds hp n
  have hl := mul_le_mul_of_nonneg_right hcoin.1 hH.le
  have hm' := mul_le_mul_of_nonneg_right hcoin.2 hm
  have hu := mul_le_mul_of_nonneg_right hcoin.2 hH.le
  have hpm : 0 ≤ 1 - (1-p)^n :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1))
  rw [prophet_replacement_exact P hiid hH.le hp.2 hbdd, ← hM, ← hb]
  constructor
  · have hcost : (M*((n:ℝ)*p*H) + ((n:ℝ)*p*H)^2/2)/H =
        M*((n:ℝ)*p) + ((n:ℝ)*p)^2/2*H := by field_simp
    rw [hcost]
    linarith only [hl, hm']
  · linarith only [hu, mul_nonneg hpm hm]

/-- The small-offer event under replacement retains at least half of its
original probability if the total replacement intensity is at most 1/2. -/
theorem replaced_low_event {n : ℕ} (P : Instance n) {μ : Measure ℝ}
    {p H t ρ : ℝ} (hiid : ∀ i, P.law i = replaceLaw μ p H)
    (hp : p ∈ Icc (0:ℝ) 1) (ht : t < H) (hrare : n*p ≤ 1/2)
    (hlow : ρ ≤ (μ.real (Iic t))^n) :
    ρ/2 ≤ P.valuesLaw.real {x | ∀ i, x i ≤ t} := by
  rw [all_replaced_below P hiid hp.2 ht]
  have hcoin := (coin_union_bounds hp n).2
  have h : 1/2 ≤ (1-p)^n := by linarith
  have hmul := mul_le_mul_of_nonneg_right h
    (pow_nonneg (show 0 ≤ μ.real (Iic t) from measureReal_nonneg) n)
  linarith only [hlow, hmul]

end FreeOrder.Lower
