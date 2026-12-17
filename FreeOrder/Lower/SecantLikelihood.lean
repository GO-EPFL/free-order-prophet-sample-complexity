import FreeOrder.Lower.LocalLikelihood
import FreeOrder.Lower.RootLaw
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Multiplicative bounds for CDF increments imply a localized
chi-square testing bound. This argument admits corners in either CDF. -/
open MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
namespace FreeOrder.Lower

theorem stieltjes_compare (f g : StieltjesFunction ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ x y, x ≤ y → d*(f y-f x) ≤ g y-g x) :
    ENNReal.ofReal d • f.measure ≤ g.measure := by
  let R : StieltjesFunction ℝ := {
    toFun := fun x => g x - d*f x
    mono' := fun x y hxy => by linarith only [hs x y hxy]
    right_continuous' := fun x => (g.right_continuous x).sub
      (continuousWithinAt_const.mul (f.right_continuous x)) }
  have he : g.measure = ENNReal.ofReal d • f.measure + R.measure := by
    apply Measure.ext_of_Ioc
    intro x y hxy
    rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, g.measure_Ioc,
      f.measure_Ioc, R.measure_Ioc, ← ENNReal.ofReal_mul hd,
      ← ENNReal.ofReal_add (mul_nonneg hd (sub_nonneg.mpr (f.mono hxy.le)))
        (sub_nonneg.mpr (R.mono hxy.le))]
    apply congrArg ENNReal.ofReal
    change g y - g x = d*(f y-f x) + ((g y-d*f y)-(g x-d*f x))
    ring
  exact (Measure.le_add_right (ν' := R.measure) le_rfl).trans_eq he.symm

theorem stieltjes_agree_outside (f g : StieltjesFunction ℝ)
    [IsFiniteMeasure f.measure] [IsFiniteMeasure g.measure]
    {a b : ℝ} (hab : a ≤ b) (hbot : ∀ x ≤ a, f x = g x) (htop : ∀ x ≥ b, f x = g x)
    (hF : ∀ x, f.measure (Iic x) = ENNReal.ofReal (f x))
    (hG : ∀ x, g.measure (Iic x) = ENNReal.ofReal (g x)) :
    f.measure.restrict (Ioc a b)ᶜ = g.measure.restrict (Ioc a b)ᶜ := by
  rw [compl_Ioc]
  have hdis : Disjoint (Iic a) (Ioi b) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge (le_trans hx hab)) hy
  rw [Measure.restrict_union hdis measurableSet_Ioi,
    Measure.restrict_union hdis measurableSet_Ioi]
  congr 1
  · apply Measure.ext_of_Iic
    intro t
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      Iic_inter_Iic, hF, hG, hbot _ (inf_le_right)]
  · apply Measure.ext_of_Iic
    intro t
    rw [Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      inter_comm, Ioi_inter_Iic, f.measure_Ioc, g.measure_Ioc]
    rcases le_total b t with ht|ht
    · rw [htop _ ht, htop _ le_rfl]
    · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (f.mono ht)),
        ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (g.mono ht))]

/-- Turning measure sandwiches into an everywhere bounded version of the
Radon--Nikodym derivative. The event need not contain the endpoints. -/
def likelihoodOfSandwich {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {δ η : ℝ} (hd : δ ∈ Icc (0:ℝ) 1)
    (hlo : ENNReal.ofReal (1-δ) • ν ≤ μ) (hhi : μ ≤ ENNReal.ofReal (1+δ) • ν)
    {A : Set ℝ} (ha : MeasurableSet A) (hsmall : ν.real A ≤ η)
    (hsame : μ.restrict Aᶜ = ν.restrict Aᶜ) : Likelihood μ ν (η*δ^2) := by
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hhi
  have hupper : (μ.rnDeriv ν) ≤ᵐ[ν] (fun _ => ENNReal.ofReal (1+δ)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv' hac hs, setLIntegral_const]
    exact hhi s
  have hlower : (fun _ => ENNReal.ofReal (1-δ)) ≤ᵐ[ν] (μ.rnDeriv ν) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv' hac hs, setLIntegral_const]
    exact hlo s
  have hout : ∀ᵐ x ∂ν, x ∈ Aᶜ → μ.rnDeriv ν x = 1 := by
    apply (ae_restrict_iff' ha.compl).mp
    have he : (ν.restrict Aᶜ).withDensity (μ.rnDeriv ν) = (ν.restrict Aᶜ).withDensity 1 := by
      rw [← restrict_withDensity ha.compl, Measure.withDensity_rnDeriv_eq _ _ hac,
        hsame, withDensity_one]
    exact (withDensity_eq_iff_of_sigmaFinite
      (Measure.measurable_rnDeriv _ _).aemeasurable measurable_const.aemeasurable).mp he
  let f := fun x => if x ∈ A then max (1-δ) (min (1+δ) (μ.rnDeriv ν x).toReal) else 1
  have hf : Measurable f :=
    Measurable.ite ha (measurable_const.max (measurable_const.min
      (Measure.measurable_rnDeriv μ ν).ennreal_toReal)) measurable_const
  have hfn : ∀ x, 0 ≤ f x := by
    intro x
    dsimp only [f]
    split
    · exact le_max_of_le_left (sub_nonneg.mpr hd.2)
    · exact zero_le_one
  have heq : μ = ν.withDensity (fun x => ENNReal.ofReal (f x)) := by
    refine (Measure.withDensity_rnDeriv_eq μ ν hac).symm.trans ?_
    apply withDensity_congr_ae
    filter_upwards [hupper,hlower,hout,Measure.rnDeriv_lt_top μ ν] with x hu hl ho ht
    have hu' : (μ.rnDeriv ν x).toReal ≤ 1+δ := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
      rwa [ENNReal.toReal_ofReal (by linarith [hd.1] : 0 ≤ 1+δ)] at h
    have hl' : 1-δ ≤ (μ.rnDeriv ν x).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal ht.ne).mp hl
    by_cases hx : x ∈ A
    · simp only [f, if_pos hx, min_eq_right hu', max_eq_right hl',
        ENNReal.ofReal_toReal ht.ne]
    · simp only [f, if_neg hx, ho hx, ENNReal.ofReal_one]
  refine localLikelihood f hf hfn heq ha hd.1 hsmall ?_ ?_
  · intro x hx
    simp only [f, if_pos hx]
    have hmin := min_le_left (1+δ) (μ.rnDeriv ν x).toReal
    have hmax : max (1-δ) (min (1+δ) (μ.rnDeriv ν x).toReal) ≤ 1+δ :=
      max_le (by linarith [hd.1]) hmin
    have hlow := le_max_left (1-δ) (min (1+δ) (μ.rnDeriv ν x).toReal)
    exact abs_le.mpr ⟨by linarith only [hlow], by linarith only [hmax]⟩
  · exact fun x hx => if_neg hx

/-- An upper bound on the density ratio in the reverse direction,
avoiding divisions by the lower coefficient in the measure argument. -/
theorem stieltjes_upper (f g : StieltjesFunction ℝ) {d : ℝ} (hd : 0 < d)
    (hs : ∀ x y, x ≤ y → f y-f x ≤ d*(g y-g x)) :
    f.measure ≤ ENNReal.ofReal d • g.measure := by
  have h := stieltjes_compare f g (inv_nonneg.mpr hd.le) (fun x y hxy =>
    (inv_mul_le_iff₀ hd).mpr (hs x y hxy))
  intro s
  have he := h s
  rw [Measure.smul_apply, smul_eq_mul] at he
  have hm := mul_le_mul_right he (ENNReal.ofReal d)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne',
    ENNReal.ofReal_one, one_mul] at hm
  exact hm

/-- A local change of CDF slopes determines a full likelihood witness
without requiring differentiability or absolute continuity at either
endpoint of the common support. -/
def MaximumCurve.likelihoodOfSecants {V : ℝ} (A B : MaximumCurve V)
    (n : ℕ) [NeZero n] {a b δ η : ℝ} (hab : a ≤ b) (hδ : δ ∈ Icc (0:ℝ) 1)
    (hl : ∀ x ≤ a, A.G x = B.G x) (hr : ∀ x ≥ b, A.G x = B.G x)
    (hsec : ∀ x y, x ≤ y →
      |(A.rootCDF n y - A.rootCDF n x) - (B.rootCDF n y - B.rootCDF n x)| ≤
        δ * (B.rootCDF n y - B.rootCDF n x))
    (hmass : B.rootCDF n b - B.rootCDF n a ≤ η) :
    Likelihood (A.ordinary n) (B.ordinary n) (η*δ^2) := by
  have hlo : ENNReal.ofReal (1-δ) • (B.rootCDF n).measure ≤ (A.rootCDF n).measure :=
    stieltjes_compare _ _ (sub_nonneg.mpr hδ.2)
      (fun x y hxy => by linarith only [(abs_le.mp (hsec x y hxy)).1])
  have hhi : (A.rootCDF n).measure ≤ ENNReal.ofReal (1+δ) • (B.rootCDF n).measure :=
    stieltjes_upper _ _ (by linarith [hδ.1])
      (fun x y hxy => by linarith only [(abs_le.mp (hsec x y hxy)).2])
  have he : (B.ordinary n).real (Ioc a b) ≤ η := by
    rw [measureReal_def, MaximumCurve.ordinary, StieltjesFunction.measure_Ioc, ENNReal.toReal_ofReal
      (sub_nonneg.mpr ((B.rootCDF n).mono hab))]
    exact hmass
  haveI : IsProbabilityMeasure (A.rootCDF n).measure := A.probability n
  haveI : IsProbabilityMeasure (B.rootCDF n).measure := B.probability n
  refine likelihoodOfSandwich hδ hlo hhi measurableSet_Ioc he ?_
  refine stieltjes_agree_outside _ _ hab ?_ ?_ ?_ ?_
  · intro x hx
    change A.G x ^ (n⁻¹:ℝ) = B.G x ^ (n⁻¹:ℝ)
    rw [hl x hx]
  · intro x hx
    change A.G x ^ (n⁻¹:ℝ) = B.G x ^ (n⁻¹:ℝ)
    rw [hr x hx]
  · intro x
    rw [StieltjesFunction.measure_Iic _ (A.bot_limit n), sub_zero]
  · intro x
    rw [StieltjesFunction.measure_Iic _ (B.bot_limit n), sub_zero]

/-- Every fixed positive interval is visited with probability O(1/n)
under a root law, even when its upper endpoint grows. -/
theorem MaximumCurve.band_bound {V : ℝ} (A : MaximumCurve V) (n : ℕ) [NeZero n]
    {a : ℝ} (ha : 0 < A.G a) (b : ℝ) :
    A.rootCDF n b - A.rootCDF n a ≤ -Real.log (A.G a)/n := by
  have h := Real.add_one_le_exp (Real.log (A.G a)*(n⁻¹:ℝ))
  have hi := A.root_le_one n b
  change A.rootCDF n b - (A.G a) ^ (n⁻¹:ℝ) ≤ _
  rw [Real.rpow_def_of_pos ha, div_eq_mul_inv]
  linarith only [h,hi]

end FreeOrder.Lower
