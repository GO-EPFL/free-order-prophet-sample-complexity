import FreeOrder.Upper.InspectedProcess
import FreeOrder.Upper.BottomFarTail
import FreeOrder.Upper.TerminalLimit

/-! Low retained marks and deleted observations have separate reserve
coefficients. The estimate uses only the pilot tail distance and the
pilot root equation. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Pooling
variable {n k : ℕ} (P : Instance n) (i : Fin n) (y : Reservoir n k)
    {a x b A B p q : ℝ}

lemma reserveChance_bound (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (a : ℝ)
    (hx : 0 ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q) :
    reserveChance P i a x p q ≤ q * moment P i ∧
      reserveChance P i a x p q ≤ p*moment P i + q*cappedMoment (censored P a) x i := by
  have hc : 0 ≤ moment (censored P a) i := integral_nonneg_of_ae ((censored P a).nonnegative i)
  have hd := moment_censored_le P a i hP
  have hr : keptLowMean P i a x ≤ cappedMoment (censored P a) x i :=
    sub_le_self _ (mul_nonneg hx measureReal_nonneg)
  have hr' := mul_le_mul_of_nonneg_left hr (hp.trans hpq)
  have hq := mean_cap_add (censored P a) i (censored_bounded P a hP) hx
  have he := excess_nonneg (censored P a) i x
  unfold reserveChance deletedMean
  constructor
  · linarith only [hr',mul_le_mul_of_nonneg_right hpq (sub_nonneg.mpr hd),
      mul_le_mul_of_nonneg_left (show cappedMoment (censored P a) x i ≤ moment (censored P a) i
        by linarith only [he,hq]) (hp.trans hpq)]
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ hc) hp) hr'

lemma reserveChance_sum (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (a : ℝ)
    (hx : 0 ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q) :
    (∑ i, reserveChance P i a x p q) ≤ p*P.totalFirstMoment +
      q*(∫ t in Ioc 0 x, (censored P a).tailCount t) := by
  let Y := censored P a
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    (reserveChance_bound P i hP a hx hp hpq).2
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hh
  refine hh.trans_eq ?_
  change _ = p*P.totalFirstMoment + q*(∫ t in Ioc 0 x, ∑ i, tail Y t i)
  rw [integral_finsetSum _ (fun i _ => tail_integrable Y i x)]
  simp_rw [FreeOrder.Upper.Small.Far.layer Y _ hx]
  rfl

lemma reserve_tail_error (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (a x : ℝ) :
    (∫ t in Ioc 0 x, (censored P a).tailCount t) ≤ (∫ t in Ioc 0 x, empiricalTail y a t) +
      tailDistance (empiricalTail y a) (censored P a).tailCount := by
  have hE := empirical_integrable y a
  have hY := tail_supported (censored P a) (censored_bounded P a hP)
  rw [← sub_le_iff_le_add',← neg_sub]
  refine (neg_le_abs _).trans ?_
  rw [← integral_sub (hE.mono_set Ioc_subset_Ioi_self) (hY.mono_set Ioc_subset_Ioi_self)]
  exact abs_integral_le_integral_abs.trans (setIntegral_mono_set (hE.sub' hY).abs
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) Ioc_subset_Ioi_self.eventuallyLE)

theorem reserve_mass (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1)
    (ha : 0 < a) (hax : a ≤ x) (hx : x ≤ b) (hA : 0 < A)
    (hroot : a = A*objective (empiricalTail y a) b)
    (hB : b + (∫ t in Ioi 0, empiricalTail y a t) ≤ B)
    (hd : tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y)
    (hp : 0 ≤ p) (hpq : p ≤ q) :
    (∑ i, reserveChance P i a x p q) ≤ p*P.totalFirstMoment +
      q*(32*B/A+smallRemainder B x + 3*pilotError P y) := by
  have hb := (ha.trans_le hax).trans_le hx
  have hN := empirical_integrable y a
  have hn := empirical_nonneg y a
  have hF := threshold_flow hN hn hb
  have hlow := flow_speed hN hn hb zero_le_one
  rw [hF.2.2.1,sub_zero,sub_zero,mul_one] at hlow
  have hh := small_marks_root hN hn (empirical_antitone y a).measurable hb (hF.2.2.2.1 1)
    hB ha (fun _ hu => censor_flat _ ha.le hu) hax (hx.trans hlow) hA hroot
  exact (reserveChance_sum P hP a (ha.le.trans hax) hp hpq).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((reserve_tail_error P y hP a x).trans (add_le_add hh hd))
      (hp.trans hpq)))

end FreeOrder.Upper.Pooling
end
