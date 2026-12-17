import FreeOrder.Upper.CutGap
import FreeOrder.Upper.Flow
import FreeOrder.Upper.EntropyIntegral
import FreeOrder.Upper.DualPath

/-! A finite-horizon Poisson comparison in reward coordinates.
The generator is continuous even when the tail has jumps. -/
noncomputable section
open Set MeasureTheory FreeOrder.Statistics
namespace FreeOrder.Upper.Pooling
variable {N z D : ℝ → ℝ} {V b : ℝ}

def comparisonRate (N : ℝ → ℝ) (b x : ℝ) :=
  b + ∫ t in Ioi (max 0 x), N t

def poissonValue (N : ℝ → ℝ) := ∫ t in Ioi 0, 1-Real.exp (-N t)

def surplus (N : ℝ → ℝ) (b V : ℝ) :=
  V - Cert.IID.Scalar.fraction * (poissonValue N + b)

theorem rate_continuous (hN : IntegrableOn N (Ioi 0)) (b : ℝ) :
    Continuous (comparisonRate N b) :=
  continuous_const.add (hN.continuousOn_Ici_primitive_Ioi.comp_continuous
    (continuous_const.max continuous_id) (fun x => show 0 ≤ max (0:ℝ) x from le_max_left _ _))

theorem rate_lower (hn : ∀ t, 0 ≤ N t) (b x : ℝ) :
    b ≤ comparisonRate N b x := le_add_of_nonneg_right (integral_nonneg hn)

theorem rate_upper (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t) (b x : ℝ) :
    comparisonRate N b x ≤ b + ∫ t in Ioi 0, N t :=
  add_le_add le_rfl (setIntegral_mono_set hN (Filter.Eventually.of_forall hn)
    (Filter.Eventually.of_forall fun _ ht => (le_max_left _ _).trans_lt ht))

theorem rate_antitone (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t) (b : ℝ) :
    Antitone (comparisonRate N b) := by
  intro x y h
  exact add_le_add le_rfl (setIntegral_mono_set
    (hN.mono_set (Ioi_subset_Ioi (le_max_left 0 x))) (Filter.Eventually.of_forall hn)
    (Filter.Eventually.of_forall fun _ ht => (max_le_max le_rfl h).trans_lt ht))

theorem max_integrable (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Measurable N) : IntegrableOn (fun t => 1 - Real.exp (-N t)) (Ioi 0) := by
  apply hN.mono' (measurable_const.sub hm.neg.exp).aestronglyMeasurable
  filter_upwards with t
  change ‖1 - Real.exp (-N t)‖ ≤ N t
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hn _))))]
  linarith only [Real.add_one_le_exp (-N t)]

theorem continuous_tail_product (hN : IntegrableOn N (Ioi 0)) (hz : Continuous z) (V : ℝ) :
    IntegrableOn (fun t => z t * N t) (Ioc 0 V) := by
  simpa only [mul_comm] using
    (hN.mono_set (show Ioc 0 V ⊆ Ioi 0 from Ioc_subset_Ioi_self)).mul_continuousOn_of_subset
      hz.continuousOn measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self

theorem cdf_integrable (hm : Measurable N) (hn : ∀ t, 0 ≤ N t) (V : ℝ) :
    IntegrableOn (fun t => Real.exp (-N t)) (Ioc 0 V) := by
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 V)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  apply Integrable.of_bound hm.neg.exp.aestronglyMeasurable 1
  filter_upwards with t
  change ‖Real.exp (-N t)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hn _))

theorem divergence_integrable (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Measurable N) (hz : Continuous z) (V : ℝ) :
    IntegrableOn (fun t => divergence (z t) (Real.exp (-N t))) (Icc 0 V) := by
  have hlog : Continuous (fun t => z t * Real.log (z t)) :=
    Real.continuous_mul_log.comp hz
  rw [integrableOn_congr_set_ae Ioc_ae_eq_Icc.symm]
  have he : (fun t => divergence (z t) (Real.exp (-N t))) =
      fun t => Real.exp (-N t) - z t + z t * Real.log (z t) + z t * N t := by
    funext t
    by_cases h : z t = 0
    · simp [divergence,h]
    rw [divergence,Real.log_div h (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [he]
  exact (((cdf_integrable hm hn V).sub hz.integrableOn_Ioc).add
    hlog.integrableOn_Ioc).add (continuous_tail_product hN hz V)

theorem entropy_identity (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Measurable N) (hV : 0 ≤ V) (hc : Continuous z)
    (hD : IntegrableOn D (Ioc 0 V))
    (hz : ∀ t ∈ Ioc 0 V, z t = ∫ s in Ioc 0 t, D s)
    (he : (∫ s in Ioc 0 V, D s) = 1)
    (hr : ∀ t ∈ Ioc 0 V, 0 < z t)
    (hg : ∀ s ∈ Ioc 0 V, D s * comparisonRate N b s = DualClock.velocity (z s)) :
    cutGap V z (fun x => Real.exp (-N x)) +
      (∫ t in Ioi V, N t - (1 - Real.exp (-N t))) =
      surplus N b V / Cert.IID.Scalar.fraction := by
  have hC : 0 < Cert.IID.Scalar.fraction := by linarith [Cert.IID.Scalar.fractionBounds.1]
  rw [cutGap,integral_Icc_eq_integral_Ioc]
  apply entropy_global hC hV hN hD hz he hr (continuous_tail_product hN hc V)
    (cdf_integrable hm hn V) (max_integrable hN hn hm)
  intro s hs
  have hh := hg s hs
  rwa [comparisonRate,max_eq_right hs.1.le] at hh

theorem entropy_comparison (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Measurable N) (hb : 0 < b) (he : elapsedTime (comparisonRate N b) V = 1) :
    let z := DualClock.path (comparisonRate N b)
    0 ≤ surplus N b V ∧
    cutGap V z (fun x => Real.exp (-N x)) ≤ 2 * surplus N b V := by
  obtain ⟨hV,hc,hD,hz,hend,hr,hg,hu⟩ := DualClock.path_data
    (rate_continuous hN b) hb (rate_lower hn b) he
  have h := entropy_identity hN hn hm hV.le hc hD hz hend hr hg
  have ht : 0 ≤ ∫ t in Ioi V, N t - (1 - Real.exp (-N t)) :=
    integral_nonneg fun t => by change 0 ≤ N t - (1 - Real.exp (-N t)); linarith only [Real.add_one_le_exp (-N t)]
  have hq := cutGap_nonneg (fun t ht => (hu t ht).1)
    (G := fun t => Real.exp (-N t)) (fun t _ => Real.exp_pos _)
  have hC : 1/2 ≤ Cert.IID.Scalar.fraction := by linarith [Cert.IID.Scalar.fractionBounds.1]
  have hp : 0 < Cert.IID.Scalar.fraction := by linarith only [hC]
  have hs := (le_div_iff₀ hp).mp ((le_add_of_nonneg_right ht).trans_eq h)
  exact ⟨(mul_nonneg hq hp.le).trans hs,by
    linarith only [hs,mul_le_mul_of_nonneg_left hC hq]⟩

theorem low_cdf (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (hb : 0 < b) (he : elapsedTime (comparisonRate N b) V = 1)
    {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-N x) ≤ 8*(1+2/b)*(x + Real.sqrt (surplus N b V)) := by
  obtain ⟨hV,hc,_,_,_,_,_,hu⟩ := DualClock.path_data
    (rate_continuous hN b) hb (rate_lower hn b) he
  have hlast := (hu V (right_mem_Icc.mpr hV.le)).2
  rw [DualClock.path,he,DualClock.Z_one] at hlast
  have hl : 2/b ≤ 1+2/b := le_add_of_nonneg_left zero_le_one
  have hs := entropy_comparison hN hn hm.measurable hb he
  exact cutGap_cdf_bound (le_add_of_nonneg_right (by positivity : 0 ≤ 2/b))
    (hlast.trans (mul_le_mul_of_nonneg_right hl hV.le)) hs.1
    (fun t ht => ⟨(hu t ht).1,(hu t ht).2.trans (mul_le_mul_of_nonneg_right hl ht.1)⟩)
    (fun t _ => Real.exp_pos _) (fun t => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hn t)))
    (fun _ _ h => Real.exp_le_exp.mpr (neg_le_neg (hm h)))
    (divergence_integrable hN hn hm.measurable hc V) hs.2 hx

theorem poisson_comparison (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (hb : 0 < b) :
    ∃ v : ℝ → ℝ, Continuous v ∧ StrictMono v ∧ v 0 = 0 ∧
      (∀ t, HasDerivAt v (comparisonRate N b (v t)) t) ∧
      (∀ t, elapsedTime (comparisonRate N b) (v t) = t) ∧
      0 ≤ surplus N b (v 1) ∧
      ∀ x ≥ 0, Real.exp (-N x) ≤ 8*(1+2/b)*(x + Real.sqrt (surplus N b (v 1))) := by
  obtain ⟨v,hv,hmono,h0,he,hd⟩ := global_flow (rate_continuous hN b)
    (fun x => hb.trans_le (rate_lower hn b x)) (rate_upper hN hn b)
  exact ⟨v,hv,hmono,h0,hd,he,(entropy_comparison hN hn hm.measurable hb (he 1)).1,
    fun _ hx => low_cdf hN hn hm hb (he 1) hx⟩

end FreeOrder.Upper.Pooling
end
