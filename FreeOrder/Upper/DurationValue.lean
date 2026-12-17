import FreeOrder.Upper.Duration

/-! For tails with jumps the primitive is Lipschitz on compact intervals.
We apply the absolutely continuous fundamental theorem to its logarithm
before changing variables to the trajectory. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace FreeOrder.Upper.Pooling
variable {N v : ℝ → ℝ} {b x y t : ℝ}

theorem rate_difference (hN : IntegrableOn N (Ioi 0)) (b : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    comparisonRate N b x - comparisonRate N b y = ∫ t in Ioc x y, N t := by
  rw [comparisonRate,comparisonRate,max_eq_right hx,max_eq_right (hx.trans hxy),
    add_sub_add_left_eq_sub,split_tail N hN hx hxy,add_sub_cancel_left]

lemma log_rate_step (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u) (hm : Antitone N)
    (hb : 0 < b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.log (comparisonRate N b x) - Real.log (comparisonRate N b y) ≤
      (N 0 / b) * (y-x) := by
  let g := comparisonRate N b
  have hp (z : ℝ) : 0 < g z := hb.trans_le (rate_lower hn b z)
  have hge : g x - g y ≤ N 0 * (y-x) := by
    rw [show g x - g y = ∫ t in Ioc x y, N t from rate_difference hN b hx hxy]
    have h := setIntegral_mono_on
      (hN.mono_set (show Ioc x y ⊆ Ioi 0 from fun _ h => hx.trans_lt h.1))
      (integrable_const (N 0)) measurableSet_Ioc (fun t ht => hm (hx.trans ht.1.le))
    rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hxy),smul_eq_mul,mul_comm] at h
    exact h
  rw [← Real.log_div (hp x).ne' (hp y).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (hp x) (hp y))).trans ?_
  change g x / g y - 1 ≤ _
  rw [div_sub_one (hp y).ne',div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hge (hp y).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (hn 0) (sub_nonneg.mpr hxy)) hb (rate_lower hn b y))

lemma log_rate_ac (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u) (hm : Antitone N)
    (hb : 0 < b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    AbsolutelyContinuousOnInterval (fun t => Real.log (comparisonRate N b t)) x y := by
  have hK := div_nonneg (hn 0) hb.le
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨_,hK⟩)
  rw [uIcc_of_le hxy]
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu t ht
  rw [Real.dist_eq,Real.dist_eq]
  change _ ≤ N 0/b * |u - t|
  have hl : Antitone (fun t => Real.log (comparisonRate N b t)) :=
    fun _ _ h => Real.log_le_log (hb.trans_le (rate_lower hn b _)) (rate_antitone hN hn b h)
  rcases le_total u t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hl h)),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact log_rate_step hN hn hm hb (hx.trans hu.1) h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hl h)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact log_rate_step hN hn hm hb (hx.trans ht.1) h

theorem log_rate_integral (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Antitone N) (hb : 0 < b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∫ t in Icc x y, N t / comparisonRate N b t) =
      Real.log (comparisonRate N b x) - Real.log (comparisonRate N b y) := by
  let g := comparisonRate N b
  let G := fun t => Real.log (g t)
  have hG : AbsolutelyContinuousOnInterval G x y := log_rate_ac hN hn hm hb hx hxy
  have hi : IntervalIntegrable N volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
      (hN.mono_set (fun _ h => hx.trans_lt h.1))
  have hd : (∫ t in x..y, deriv G t) = ∫ t in x..y, -(N t / g t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral,Measure.ae_ne volume y] with t ht hty hmem
    rw [uIoc_of_le hxy] at hmem
    have hu : t ∈ uIcc x y := by rw [uIcc_of_le hxy]; exact Ioc_subset_Icc_self hmem
    have hh := (ht hu x (by simp)).const_sub (g x)
    have he : HasDerivAt g (-N t) t := by
      apply hh.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 hty)] with z hz
      rw [intervalIntegral.integral_of_le hz.1.le,← rate_difference hN b hx hz.1.le]
      unfold g
      ring
    have hp : 0 < g t := hb.trans_le (rate_lower hn b t)
    exact (he.log hp.ne').deriv.trans (neg_div _ _)
  rw [hG.integral_deriv_eq_sub,intervalIntegral.integral_neg,intervalIntegral.integral_of_le hxy] at hd
  rw [integral_Icc_eq_integral_Ioc]
  change _ = G x - G y
  rw [← neg_sub,hd,neg_neg]

theorem survival_identity (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Antitone N) (hb : 0 < b) (hv : Continuous v) (h0 : v 0 = 0)
    (hd : ∀ u, HasDerivAt v (comparisonRate N b (v u)) u)
    (ht : t ∈ Icc (0:ℝ) 1) :
    flowSurvival N v t = comparisonRate N b (v 1) / comparisonRate N b (v t) := by
  let g := comparisonRate N b
  have hp (z : ℝ) : 0 < g z := hb.trans_le (rate_lower hn b z)
  have hv' := strictMono_of_hasDerivAt_pos hd (fun u => hp (v u))
  have h := integral_Icc_deriv_smul_of_deriv_nonneg (g:=fun z => N z / g z)
    (f' := fun u => g (v u)) hv.continuousOn (fun u _ => hd u)
    (fun u _ => (hp (v u)).le) ht.2
  have hh : (fun u => g (v u) • (N (v u) / g (v u))) = fun u => N (v u) := by
    funext u
    rw [smul_eq_mul,mul_div_cancel₀ _ (hp _).ne']
  rw [hh] at h
  unfold g at h
  rw [log_rate_integral hN hn hm hb (h0.symm.trans_le (hv'.monotone ht.1))
    (hv'.monotone ht.2)] at h
  rw [flowSurvival,h,neg_sub,← Real.log_div (hp _).ne' (hp _).ne',Real.exp_log
    (div_pos (hp _) (hp _))]

theorem duration_derivative (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Antitone N) (hb : 0 < b) :
    HasDerivAt (objective N)
      ((∫ u in Icc (0:ℝ) 1, flowSurvival N (threshold N b) u) - Cert.IID.Scalar.fraction) b := by
  obtain ⟨hv,_,h0,_,hd⟩ := threshold_flow hN hn hb
  have he : (∫ u in Icc (0:ℝ) 1, flowSurvival N (threshold N b) u) =
      comparisonRate N b (threshold N b 1) * response N b b := by
    rw [integral_Icc_eq_integral_Ioc,response,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only
    rw [survival_identity hN hn hm hb hv h0 hd (Ioc_subset_Icc_self hu),← mul_div_assoc,mul_one]
  rw [he]
  have h := (threshold_derivative hN hn hb).sub
    (((hasDerivAt_id' b).const_add (poissonValue N)).const_mul Cert.IID.Scalar.fraction)
  rw [mul_one] at h
  exact h


theorem minimum_duration (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Antitone N) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hupper : optimalRate N l r < r) :
    let b := optimalRate N l r
    let T := ∫ u in Icc (0:ℝ) 1, flowSurvival N (threshold N b) u
    Cert.IID.Scalar.fraction ≤ T ∧ (l < b → T = Cert.IID.Scalar.fraction) := by
  obtain ⟨hmem,heq,hmin,_⟩ := minimizing_rate hN hn hl hlr
  let b := optimalRate N l r
  let T := ∫ u in Icc (0:ℝ) 1, flowSurvival N (threshold N b) u
  have hd := duration_derivative hN hn hm (hl.trans_le hmem.1)
  have hth (x : ℝ) (hx : x ∈ Icc l r) : objective N b ≤ objective N x :=
    heq.trans_le (hmin x hx)
  constructor
  · apply sub_nonneg.mp
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hupper).filter_mono nhdsWithin_le_nhds]
      with x hx hx'
    have hxb : b < x := hx
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hth x ⟨hmem.1.trans hxb.le,le_of_lt hx'⟩))
      (sub_nonneg.mpr hxb.le)
  intro hlow
  have hlocal : IsLocalMin (objective N) b :=
    Filter.Eventually.mono (Icc_mem_nhds hlow hupper) (fun x hx => hth x hx)
  exact sub_eq_zero.mp (hlocal.hasDerivAt_eq_zero hd)

end FreeOrder.Upper.Pooling
end
