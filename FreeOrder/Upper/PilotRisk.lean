import FreeOrder.Upper.RateChoice
import FreeOrder.Upper.PoolActual

/-! The risk estimates apply to the true censored product at the
pilot-chosen rate, simultaneously for all cutoffs and rates. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Pooling
variable {n k : ℕ} {a b t A L : ℝ} {P : Instance n} {y : Reservoir n k}

def empiricalTail (y : Reservoir n k) (a : ℝ) := censor (pilotTail y) a

lemma empirical_nonneg (y : Reservoir n k) (a x : ℝ) : 0 ≤ empiricalTail y a x :=
  censor_nonneg (pilot_nonneg y) _ _

lemma empirical_antitone (y : Reservoir n k) (a : ℝ) : Antitone (empiricalTail y a) :=
  censor_antitone (pilot_nonneg y) (pilot_antitone y) _

lemma empirical_integrable (y : Reservoir n k) (a : ℝ) :
    IntegrableOn (empiricalTail y a) (Ioi 0) :=
  censor_integrable (pilot_integrable y) (pilot_nonneg y) (pilot_antitone y) _

lemma empirical_true_difference (P : Instance n) (y : Reservoir n k) (a : ℝ) {x : ℝ}
    (hx : 0 ≤ x) :
    empiricalTail y a x - (censored P a).tailCount x = censor (tailDifference P y) a x := by
  rw [empiricalTail,censored_tailCount P a hx,censor,censor,censor,
    ← integral_sub (censor_integrand (pilot_nonneg y) (pilot_antitone y) a x)
      (censor_integrand P.tailCount_nonnegative P.tailCount_antitone a x)]
  rfl

theorem empirical_distance (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (hy : ∀ i j, y i j ≤ 1) (a : ℝ) :
    tailDistance (empiricalTail y a) (censored P a).tailCount = censorError P y a := by
  have htail (x : ℝ) (hx : x > 1) : censor (tailDifference P y) a x = 0 := by
    have hz : (fun u => tailDifference P y (max x (u*a))) = fun _ => (0:ℝ) :=
      funext fun _ => tailDifference_zero P hP y hy _ (hx.trans_le (le_max_left _ _))
    rw [censor,hz,integral_zero]
  have hi := empirical_integrable y a
  have hj := tail_supported (censored P a) (censored_bounded P a hP)
  have hf : IntegrableOn (fun x => |empiricalTail y a x - (censored P a).tailCount x|) (Ioi 0) :=
    (hi.sub hj).abs
  rw [tailDistance,split_tail _ hf le_rfl zero_le_one]
  have he : (∫ x in Ioi (1:ℝ), |empiricalTail y a x-(censored P a).tailCount x|) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rw [empirical_true_difference P y a (zero_le_one.trans (le_of_lt hx)),htail x hx,abs_zero]
  rw [he,zero_add,censorError,timeLaw]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  exact congrArg abs (empirical_true_difference P y a hx.1.le)

theorem simultaneous_transfer [NeZero k] (P : Instance n)
    (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    ∀ᵐ y ∂P.reservoirLaw k, ∀ a ≥ 0, ∀ b > 0,
      |objective (empiricalTail y a) b - objective (censored P a).tailCount b| ≤
        (1+Cert.IID.Scalar.fraction) * (3*pilotError P y) ∧
      ∀ u ∈ Icc (0:ℝ) 1, |threshold (empiricalTail y a) b u -
        threshold (censored P a).tailCount b u| ≤ 3*pilotError P y*u := by
  have hY : ∀ᵐ y ∂P.reservoirLaw k, ∀ i j, y i j ≤ 1 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (P.reservoir_coordinate k i j).quasiMeasurePreserving.ae (hP i)
  filter_upwards [hY,simultaneous_censor P hP] with y hy hE a ha b hb
  let N := empiricalTail y a
  let M := (censored P a).tailCount
  have hN := empirical_integrable y a
  have hM := tail_supported (censored P a) (censored_bounded P a hP)
  have hn := empirical_nonneg y a
  have hm := (censored P a).tailCount_nonnegative
  have hdist : tailDistance N M ≤ 3*pilotError P y :=
    (empirical_distance hP hy a).trans_le (hE a ha)
  have ho := objective_transfer hN hn (empirical_antitone y a).measurable hM hm
    (censored P a).tailCount_antitone.measurable hb
  refine ⟨ho.trans (mul_le_mul_of_nonneg_left hdist (add_nonneg zero_le_one fraction_pos.le)),?_⟩
  intro u hu
  obtain ⟨hv,_,h0,_,hd⟩ := threshold_flow hN hn hb
  obtain ⟨hv',_,h0',_,hd'⟩ := threshold_flow hM hm hb
  have hg (z : ℝ) : |comparisonRate N b z - comparisonRate M b z| ≤ tailDistance N M := by
    have hs := Ioi_subset_Ioi (le_max_left (0:ℝ) z)
    rw [comparisonRate,comparisonRate,add_sub_add_left_eq_sub,
      ← integral_sub (hN.mono_set hs) (hM.mono_set hs)]
    exact abs_integral_le_integral_abs.trans (setIntegral_mono_set (hN.sub hM).abs
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hs h))
  exact (path_stability (integral_nonneg fun _ => abs_nonneg _) hv.continuousOn
    hv'.continuousOn (h0.trans h0'.symm) (fun u _ => hd u) (fun u _ => hd' u)
    (rate_antitone hN hn b) (rate_antitone hM hm b) hg hu).trans
    (mul_le_mul_of_nonneg_right hdist hu.1)

lemma cutoff_square {F D f : ℝ} (hL : 0 < L) (ha : a = A*f)
    (hd : |f-F| ≤ D) (hs : 8*L*A^2*F ≤ 1) (hF : 0 ≤ F) :
    L*a^2 ≤ F/4 + 2*L*A^2*D^2 := by
  have hq : f^2 ≤ 2*F^2+2*D^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at h
    linarith only [h,sq_nonneg (f-2*F)]
  rw [ha,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hs hF,
    mul_le_mul_of_nonneg_left hq (mul_nonneg hL.le (sq_nonneg A))]

end FreeOrder.Upper.Pooling
end
