import FreeOrder.Upper.CDFTransfer

/-! Uniform transfer of the high part of the prophet loss. The error is
charged in units of the square of the original row mean, so summing does
not introduce a factor depending on the horizon. -/
noncomputable section
open Set Filter MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Pooling
open FreeOrder.Lower.HillKertz
local notation "C₀" => Cert.IID.Scalar.fraction
variable {n : ℕ} (P : Instance n) (i : Fin n) {a x b b₀ η p q K e D δ ε : ℝ}

def highCharge (x : ℝ) :=
  C₀/2 * ∫ t in Icc x 1, poissonCDF P t * (tail P t i)^2

lemma actual_profile_loss (hP : ∀ j, ∀ᵐ t ∂P.law j, t ≤ 1) (hp : 0 < moment P i)
    (hx : 0 < x) (b : ℝ) :
    (moment P i)^2 * profileLoss (normalizedExcess P i) b x =
      C₀/2 * ∫ t in Icc x 1, refCDF b t * (tail P t i)^2 := by
  let z := actualProfile P i hP hp
  rw [profileLoss,mul_left_comm,← integral_const_mul,integral_Icc_eq_integral_Ioo]
  apply congrArg (C₀/2*·)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (s:=Ioo x 1) z.ae_smooth] with t ht hd
  have htt := hx.trans ht.1
  have he := ProfileSpace.support_unique (p:=z) htt (strict_support P i hP hp htt) (hd htt)
  change tail P t i / moment P i = profileTail (normalizedExcess P i) t at he
  rw [← he]
  field_simp

lemma high_charge_bound (hP : ∀ j, ∀ᵐ t ∂P.law j, t ≤ 1) (hp : 0 < moment P i)
    (ha : 0 ≤ a) (hax : 2*a ≤ x) (hx : 0 < x)
    (hclose : (∫ t in Ioc (0:ℝ) 1, |poissonCDF (censored P a) t - refCDF b t|) ≤ ε*x^2) :
    highCharge (censored P a) i x ≤
      (moment P i)^2 * profileLoss (normalizedExcess P i) b x + ε*(moment P i)^2 := by
  let Y := censored P a
  let F := fun t => refCDF b t
  let G := poissonCDF Y
  let f := fun t => tail P t i
  let M := moment P i
  have hF (t : ℝ) : F t ∈ Icc (0:ℝ) 1 := (curve fraction_pos fraction_lt).range _
  have hG (t : ℝ) : G t ∈ Icc (0:ℝ) 1 := poissonCDF_unit _ _
  have hf (t : ℝ) : f t ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have hFm : Measurable F := (curve fraction_pos fraction_lt).continuous.measurable.comp
    (measurable_id.div_const b)
  have hGm : Measurable G := poissonCDF_measurable Y
  have hfm : Measurable f := Antitone.measurable (show Antitone f from
    fun _ _ h => measureReal_mono (Ioi_subset_Ioi h))
  have hmul (H : ℝ → ℝ) (hm : Measurable H) (hu : ∀ t, H t ∈ Icc (0:ℝ) 1) :
      IntegrableOn (fun t => H t*(f t)^2) (Icc x 1) := by
    apply Integrable.of_bound (hm.mul (hfm.pow_const 2)).aestronglyMeasurable 1
    filter_upwards with t
    change ‖H t * (f t)^2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hu _).1 (sq_nonneg _))]
    exact mul_le_one₀ (hu t).2 (sq_nonneg _) (pow_le_one₀ (hf t).1 (hf t).2)
  have hI : IntegrableOn (fun t => |G t - F t|) (Ioc 0 1) := by
    apply Integrable.of_bound (continuous_abs.measurable.comp (hGm.sub hFm)).aestronglyMeasurable 1
    filter_upwards with t
    change ‖|G t-F t|‖ ≤ 1
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hF t).1).trans (hG t).2,
      (sub_le_self _ (hG t).1).trans (hF t).2⟩
  have hsub : Icc x 1 ⊆ Ioc (0:ℝ) 1 := fun _ h => ⟨hx.trans_le h.1,h.2⟩
  have hprice : (∫ t in Icc x 1, G t * (f t)^2) - (∫ t in Icc x 1, F t * (f t)^2)
      ≤ ε*M^2 := by
    rw [← integral_sub (hmul G hGm hG) (hmul F hFm hF)]
    have hh : (∫ t in Icc x 1, |G t-F t|) ≤ ε*x^2 :=
      (setIntegral_mono_set (s:=Icc x 1) hI (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall fun _ h => hsub h)).trans hclose
    have hu := mul_le_mul_of_nonneg_right hh (sq_nonneg (M/x))
    rw [← integral_mul_const,show ε*x^2*(M/x)^2 = ε*M^2 by field_simp] at hu
    refine le_trans ?_ hu
    apply setIntegral_mono_on ((hmul G hGm hG).sub (hmul F hFm hF))
      ((hI.mono_set hsub).mul_const _) measurableSet_Icc
    intro t ht
    have hmt := cappedMoment_markov P (hsub ht) i
    rw [cappedMoment_one P hP] at hmt
    have hft : f t ≤ M/x := (le_div_iff₀ hx).mpr
      ((mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_right ht.1 (hf t).1).trans hmt))
    change G t * (f t)^2 - F t * (f t)^2 ≤ |G t-F t| * (M/x)^2
    rw [← sub_mul]
    exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (hf t).1 hft 2)
      (sq_nonneg _) (abs_nonneg _)
  have hn : 0 ≤ ε*x^2 := (integral_nonneg fun _ => abs_nonneg _).trans hclose
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left hn (sq_pos_of_pos hx)
  have ht : (∫ t in Icc x 1, poissonCDF Y t * (tail Y t i)^2) =
      ∫ t in Icc x 1, G t * (f t)^2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t h
    dsimp only [G,Y,f]
    rw [censored_tail_above P ha (hax.trans h.1)]
  rw [highCharge,ht,actual_profile_loss P i hP hp hx]
  have hle : C₀/2 ≤ 1 := by linarith only [fraction_lt]
  have hcost := (mul_le_mul_of_nonneg_left hprice (half_pos fraction_pos).le).trans
    (mul_le_of_le_one_left (mul_nonneg hε (sq_nonneg _)) hle)
  unfold M F f at hcost
  linarith only [hcost]

end FreeOrder.Upper.Pooling
end
