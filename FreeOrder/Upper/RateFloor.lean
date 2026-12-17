import FreeOrder.Upper.PoissonGap

/-! A direct positive margin at small rates. We bound the terminal
generator from below using the second half of the value interval.
The upper tail in the entropy identity controls the difference between
the terminal generator and the time payment. No compactness assumption
on the family of inputs is needed. -/
noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper.Pooling
variable {g N : ℝ → ℝ} {V b K m B δ : ℝ}

/-- On a final interval where the offer intensity is bounded by K, the
generator cannot decay faster than an exponential in elapsed time. -/
theorem terminal_floor (hg : Continuous g) (hp : ∀ x, 0 < g x)
    (he : elapsedTime g V = 1) (hV : 0 < V) (hK : 1 ≤ K)
    (hline : ∀ x ∈ Icc (V/2) V, g x ≤ g V + K*(V-x)) :
    V/2 * Real.exp (-K) ≤ g V := by
  have hK' : 0 < K := zero_lt_one.trans_le hK
  let w := fun x : ℝ => g V + K*(V-x)
  let F := fun x : ℝ => w x * Real.exp (K*elapsedTime g x)
  let d := fun x : ℝ => -K * Real.exp (K*elapsedTime g x) +
    w x * (Real.exp (K*elapsedTime g x) * (K * (1/g x)))
  have hd (x : ℝ) : HasDerivAt F (d x) x := by
    have hw : HasDerivAt w (-K) x := by
      have ht := ((((hasDerivAt_id' x).const_sub V).const_mul K).const_add (g V))
      simpa only [mul_neg,mul_one] using ht
    exact hw.mul (((elapsed_derivative hg hp x).const_mul K).exp)
  have hV' : V/2 < V := by linarith
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x,hx,hs⟩ := exists_hasDerivAt_eq_slope F d hV' hF.continuousOn (fun t _ => hd t)
  have hd' : 0 ≤ d x := by
    have hu : g x ≤ w x := hline x (Ioo_subset_Icc_self hx)
    have h := mul_le_mul_of_nonneg_right hu
      (mul_nonneg (Real.exp_pos (K*elapsedTime g x)).le
        (mul_nonneg hK'.le (one_div_pos.mpr (hp x)).le))
    have heq : g x * (Real.exp (K*elapsedTime g x) * (K * (1/g x))) =
        K * Real.exp (K*elapsedTime g x) := by
      have h0 := (hp x).ne'
      field_simp
    rw [heq] at h
    unfold d
    linarith only [h]
  rw [hs] at hd'
  have hinc : F (V/2) ≤ F V := by
    have h := (le_div_iff₀ (sub_pos.mpr hV')).mp hd'
    linarith only [h]
  have htime : 0 ≤ elapsedTime g (V/2) :=
    (DualClock.clock_zero g).symm.trans_le
      ((DualClock.clock_strict hg hp).monotone (half_pos hV).le)
  have hl : V/2 ≤ F (V/2) := by
    have hw : V/2 ≤ w (V/2) := by
      unfold w
      linarith only [hp V,le_mul_of_one_le_left (half_pos hV).le hK]
    exact hw.trans (le_mul_of_one_le_right ((half_pos hV).le.trans hw)
      (Real.one_le_exp_iff.mpr (mul_nonneg hK'.le htime)))
  have hu : F V = g V * Real.exp K := by simp [F,w,he]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact (hl.trans hinc).trans_eq hu

theorem intensity_floor (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (hb : 0 < b) (he : elapsedTime (comparisonRate N b) V = 1)
    (hm0 : 0 < m) (hV : m ≤ V) (hB : (∫ t in Ioi 0, N t) ≤ B) :
    m/2 * Real.exp (-(1 + 2*B/m)) ≤ comparisonRate N b V := by
  have hV' := hm0.trans_le hV
  have hB' := (integral_nonneg (μ:=volume.restrict (Ioi 0)) hn).trans hB
  let K := 1 + 2*B/m
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hmark : N (m/2) * (m/2) ≤ B := by
    have hm2 := (half_pos hm0).le
    have h' : N (m/2) * volume.real (Ioc 0 (m/2)) ≤ ∫ t in Ioi 0, N t := by
      refine (setIntegral_ge_of_const_le_real measurableSet_Ioc
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        (fun t ht => hm ht.2) (hN.mono_set Ioc_subset_Ioi_self)).trans ?_
      exact setIntegral_mono_set hN (Filter.Eventually.of_forall hn)
        (Filter.Eventually.of_forall fun _ h => h.1)
    rw [Real.volume_real_Ioc,sub_zero,max_eq_left hm2] at h'
    exact h'.trans hB
  have hNk : N (m/2) ≤ K := by
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [le_div_iff₀ hm0]
    linarith only [hmark]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hV (by norm_num : (0:ℝ) ≤ 2))
    (Real.exp_pos _).le).trans (terminal_floor (rate_continuous hN b)
      (fun x => hb.trans_le (rate_lower hn b x)) he hV' hK ?_)
  intro x hx
  have hx0 := (half_pos hV').le.trans hx.1
  have hNx : N x ≤ K := (hm (by linarith only [hx.1,hV] : m/2 ≤ x)).trans hNk
  have hI : (∫ t in Ioc x V, N t) ≤ ∫ _ in Ioc x V, K := by
    apply setIntegral_mono_on (hN.mono_set (fun _ h => hx0.trans_lt h.1))
      (integrable_const _) measurableSet_Ioc
    exact fun t ht => (hm ht.1.le).trans hNx
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hx.2),smul_eq_mul] at hI
  rw [comparisonRate,comparisonRate,max_eq_right hx0,max_eq_right hV'.le,
    split_tail N hN hx0 hx.2]
  linarith only [hI]

theorem entropy_tangent (x δ : ℝ) :
    (1 - Real.exp (-δ)) * (x-δ) ≤ x - (1 - Real.exp (-x)) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (δ-x)) (Real.exp_pos (-δ)).le
  rw [← Real.exp_add,show -δ+(δ-x) = -x by ring] at h
  linarith only [h,Real.add_one_le_exp (-δ)]


lemma escape_control (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Measurable N) (hs : ∀ t > 1, N t = 0) (hV : 0 ≤ V) (hδ : 0 ≤ δ) :
    (1-Real.exp (-δ)) * ((∫ t in Ioi V, N t) - δ) ≤
      ∫ t in Ioi V, N t - (1 - Real.exp (-N t)) := by
  let u := (Ioc V 1).indicator (fun _ => δ)
  have hi : IntegrableOn u (Ioi V) := by
    apply (IntegrableOn.integrable_indicator (s := Ioc V 1)
      (μ := volume.restrict (Ioi V)) _ measurableSet_Ioc)
    exact integrableOn_const (by
      rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Ioi_self,Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top)
  have hu : (∫ t in Ioi V, u t) ≤ δ := by
    unfold u
    rw [integral_indicator_const _ measurableSet_Ioc,measureReal_restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self,Real.volume_real_Ioc,smul_eq_mul]
    exact mul_le_of_le_one_left hδ (max_le (sub_le_self _ hV) zero_le_one)
  have hf := hN.mono_set (Ioi_subset_Ioi hV)
  have hg := (max_integrable hN hn hm).mono_set (Ioi_subset_Ioi hV)
  have hc := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ))
  calc
    _ ≤ (1-Real.exp (-δ)) * ((∫ t in Ioi V, N t) - ∫ t in Ioi V, u t) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hu _) hc
    _ = ∫ t in Ioi V, (1-Real.exp (-δ)) * (N t - u t) := by
      rw [integral_const_mul, integral_sub hf hi]
    _ ≤ _ := by
      apply setIntegral_mono_on ((hf.sub hi).const_mul _) (hf.sub hg) measurableSet_Ioi
      intro t ht
      change (1-Real.exp (-δ)) * (N t - u t) ≤ N t - (1 - Real.exp (-N t))
      rcases le_or_gt t 1 with h|h
      · rw [show u t = δ from indicator_of_mem (show t ∈ Ioc V 1 from ⟨ht,h⟩) _]
        exact entropy_tangent _ _
      · rw [show u t = 0 from indicator_of_notMem (show t ∉ Ioc V 1 from
          fun h' => (not_le.mpr h) h'.2) _,hs t h]
        simp

theorem surplus_from_escape (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Measurable N) (hs : ∀ t > 1, N t = 0) (hb : 0 < b)
    (he : elapsedTime (comparisonRate N b) V = 1) (hδ : 0 ≤ δ) :
    (1-Real.exp (-δ)) * (comparisonRate N b V - b - δ) ≤ 2 * surplus N b V := by
  obtain ⟨hV,hc,hD,hz,hend,hr,hg,hu⟩ := DualClock.path_data
    (rate_continuous hN b) hb (rate_lower hn b) he
  have h := entropy_identity hN hn hm hV.le hc hD hz hend hr hg
  have hq := cutGap_nonneg (fun t ht => (hu t ht).1)
    (G := fun t => Real.exp (-N t)) (fun t _ => Real.exp_pos _)
  have hC : 1/2 ≤ Cert.IID.Scalar.fraction := by linarith [Cert.IID.Scalar.fractionBounds.1]
  have hp : 0 < Cert.IID.Scalar.fraction := by linarith only [hC]
  have hS := (entropy_comparison hN hn hm hb he).1
  rw [comparisonRate,max_eq_right hV.le,add_sub_cancel_left]
  refine (escape_control hN hn hm hs hV.le hδ).trans
    (((le_add_of_nonneg_left hq).trans_eq h).trans ?_)
  rw [div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hC hS]

theorem small_rate_margin (hm0 : 0 < m) (B : ℝ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ < 1/100 ∧
    ∀ N : ℝ → ℝ, IntegrableOn N (Ioi 0) → (∀ t, 0 ≤ N t) → Antitone N →
      (∀ t > 1, N t = 0) → (∫ t in Ioi 0, N t) ≤ B → m ≤ poissonValue N →
    ∀ b V : ℝ, 0 < b → b ≤ b₀ → elapsedTime (comparisonRate N b) V = 1 →
      4*b₀ ≤ surplus N b V := by
  let a := m/2
  have ha : 0 < a := by unfold a; positivity
  let ε := a/2 * Real.exp (-(1 + 2*B/a))
  have hε : 0 < ε := by unfold ε; positivity
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : 0 < 1-Real.exp (-δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  let b₀ := min (1/200) (min δ ((1-Real.exp (-δ))*δ/4))
  refine ⟨b₀,by unfold b₀; positivity,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  intro N hN hn hm hs hB hM b V hb hsmall he
  have hC : 1/2 ≤ Cert.IID.Scalar.fraction := by linarith [Cert.IID.Scalar.fractionBounds.1]
  have hnon := (entropy_comparison hN hn hm.measurable hb he).1
  have hV : a ≤ V := by
    unfold surplus at hnon
    unfold a
    linarith only [hnon,hM,hb,mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ poissonValue N + b)]
  have hfloor : ε ≤ comparisonRate N b V := intensity_floor hN hn hm hb he ha hV hB
  have hu := surplus_from_escape hN hn hm.measurable hs hb he hδ.le
  have hbδ := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hf : 2*δ ≤ comparisonRate N b V - b - δ := by
    have h4 : 4*δ = ε := by unfold δ; ring
    linarith only [hfloor,hbδ,h4]
  have hlast : b₀ ≤ (1-Real.exp (-δ))*δ/4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_left hf ht.le,hu,hlast]

end FreeOrder.Upper.Pooling
end
