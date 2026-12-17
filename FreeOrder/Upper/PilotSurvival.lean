import FreeOrder.Upper.EmpiricalSurvival
import FreeOrder.Upper.BottomFarTail

/-! Comparison at the pilot's own flow, including time zero. The dilation
is charged to the true tail, so no sample-dependent upper moment bound
is needed. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Pooling
variable {N M : ℝ → ℝ} {b θ t : ℝ}

theorem scaled_distance (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Antitone N) (hM : IntegrableOn M (Ioi 0))
    (hθ : |θ-1| ≤ 1/2) :
    tailDistance (fun x => N (θ*x)) M ≤
      4*|θ-1| *(∫ x in Ioi 0, N x)+tailDistance M N := by
  let h := |θ-1|
  have hp : 0 < θ := by linarith only [(abs_le.mp hθ).1]
  have hi : IntegrableOn (fun x => N (θ*x)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff N 0 hp,mul_zero]
    exact hN
  obtain ⟨hj,hh⟩ := dilation_mass hN hn ⟨abs_nonneg _,hθ⟩
  have hk : IntegrableOn (fun x => |M x-N x|) (Ioi 0) := (hM.sub' hN).abs
  unfold tailDistance
  refine le_trans ?_ (add_le_add_left hh _)
  rw [← integral_add hj hk]
  apply setIntegral_mono_on (hi.sub' hM).abs (show IntegrableOn
    (fun x => N ((1-h)*x)-N ((1+h)*x)+|M x-N x|) (Ioi 0) from hj.add hk) measurableSet_Ioi
  intro x hx
  have hx' : 0 ≤ x := le_of_lt hx
  have hl : 1-h ≤ θ := by unfold h; linarith only [neg_le_abs (θ-1)]
  have hu : θ ≤ 1+h := by unfold h; linarith only [le_abs_self (θ-1)]
  have hl' : 1-h ≤ 1 := sub_le_self _ (abs_nonneg _)
  have hu' : 1 ≤ 1+h := le_add_of_nonneg_right (abs_nonneg _)
  have hlx : (1-h)*x ≤ x := mul_le_of_le_one_left hx' hl'
  have hux : x ≤ (1+h)*x := le_mul_of_one_le_left hx' hu'
  exact (abs_sub_le _ (N x) _).trans (add_le_add (abs_sub_le_iff.mpr
    ⟨sub_le_sub (hm (mul_le_mul_of_nonneg_right hl hx')) (hm hux),
      sub_le_sub (hm hlx) (hm (mul_le_mul_of_nonneg_right hu hx'))⟩) (abs_sub_comm _ _).le)

theorem tilted_flow_distance (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Antitone N) (hM : IntegrableOn M (Ioi 0)) (hm' : Antitone M)
    (hm₀ : ∀ u, 0 ≤ M u) (hb : 0 < b) (hθ : |θ-1| ≤ 1/2) (ht : 0 ≤ t) :
    |flowSurvival N (fun u => θ*threshold M b u) t - flowSurvival M (threshold M b) t| ≤
      (4*|θ-1| *(∫ x in Ioi 0, N x)+tailDistance M N)/b := by
  let g := fun x => N (θ*x)
  let v := threshold M b
  have hθ' : 0 < θ := by linarith only [(abs_le.mp hθ).1]
  have hg : IntegrableOn g (Ioi 0) := by
    unfold g
    rw [integrableOn_Ioi_comp_mul_left_iff N 0 hθ',mul_zero]
    exact hN
  have hg' : Antitone g := fun _ _ h => hm (mul_le_mul_of_nonneg_left h hθ'.le)
  have hv : StrictMono v := (threshold_flow hM hm₀ hb).2.1
  have hi (x : ℝ) : IntegrableOn (fun u => g (v u)) (Icc x 1) :=
    ((hg'.comp_monotone hv.monotone).antitoneOn _).integrableOn_isCompact isCompact_Icc
  have hj (x : ℝ) : IntegrableOn (fun u => M (v u)) (Icc x 1) :=
    ((hm'.comp_monotone hv.monotone).antitoneOn _).integrableOn_isCompact isCompact_Icc
  have haux := FreeOrder.Upper.Small.Far.along_bound hM hm₀ hb le_rfl
    (hg.sub' hM).abs (fun _ => abs_nonneg _)
  change |Real.exp (-(∫ u in Icc t 1, g (v u))) - Real.exp (-(∫ u in Icc t 1, M (v u)))| ≤ _
  refine (FreeOrder.Lower.exp_neg_lipschitz (integral_nonneg fun _ => hn _)
    (integral_nonneg fun _ => hm₀ _)).trans ?_
  rw [← integral_sub (hi t) (hj t)]
  exact abs_integral_le_integral_abs.trans ((setIntegral_mono_set ((hi 0).sub' (hj 0)).abs
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Icc_subset_Icc ht le_rfl).eventuallyLE).trans
    (haux.trans (div_le_div_of_nonneg_right (scaled_distance hN hn hm hM hθ) hb.le)))

end FreeOrder.Upper.Pooling
end
