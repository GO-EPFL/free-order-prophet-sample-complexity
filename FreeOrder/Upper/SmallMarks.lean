import FreeOrder.Upper.NearEquality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The entropy integral itself controls the small retained marks. Censoring
makes the tail constant below the cutoff. On the remaining interval the
dual CDF is bounded below by a constant times the value. -/
noncomputable section
open Set MeasureTheory
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock FreeOrder.Statistics
variable {N g : ℝ → ℝ} {V b B a x y : ℝ}

lemma Z_lower (hx : x ∈ Icc (0:ℝ) 1) : x/4 ≤ Z x := by
  rcases hx.1.eq_or_lt with h|h
  · subst x; simp [Z_zero]
  obtain ⟨u,_,hu⟩ := exists_hasDerivAt_eq_slope Z (fun s => velocity (Z s)) h
    Z_continuous.continuousOn (fun _ hs => Z_deriv ⟨hs.1,hs.2.trans_le hx.2⟩)
  have hlow : 1/4 ≤ velocity (Z u) :=
    (reference_range u).1.trans (mul_le_of_le_one_left
      (velocity_bounds (Z_range u)).1.le (by linarith only [Cert.IID.Scalar.fractionBounds.2]))
  rw [Z_zero,sub_zero,sub_zero] at hu
  have ht := (le_div_iff₀ h).mp (hlow.trans_eq hu)
  linarith only [ht]

lemma path_lower (hg : Continuous g) (hp : ∀ t, 0 < g t) (hu : ∀ t, g t ≤ B)
    (he : elapsedTime g V = 1) (hx : x ∈ Icc 0 V) :
    x/(4*B) ≤ path g x := by
  have hmono := clock_strict hg hp
  have ht : elapsedTime g x ∈ Icc (0:ℝ) 1 :=
    ⟨(clock_zero g).symm.trans_le (hmono.monotone hx.1),(hmono.monotone hx.2).trans_eq he⟩
  have hl : x/B ≤ elapsedTime g x := by
    rcases hx.1.eq_or_lt with h|h
    · subst x; simp [clock_zero]
    obtain ⟨u,_,he'⟩ := exists_hasDerivAt_eq_slope (elapsedTime g) (fun t => 1/g t)
      h (clock_continuous hg hp).continuousOn (fun t _ => elapsed_derivative hg hp t)
    rw [clock_zero,sub_zero,sub_zero] at he'
    have hl' := (le_div_iff₀ h).mp ((one_div_le_one_div_of_le (hp u) (hu u)).trans_eq he')
    rwa [one_div,inv_mul_eq_div] at hl'
  rw [show x/(4*B) = x/B/4 by ring]
  exact (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 4)).trans (Z_lower ht)

lemma small_mark_point (hB : 0 < B) (ha : 0 < a) (hy : a/2 ≤ y)
    {r : ℝ} (hr : y/(4*B) ≤ r) (z : ℝ) :
    z ≤ (8*B/a) * divergence r (Real.exp (-z)) + (1+Real.log (4*B)-Real.log y) := by
  have hy' := (half_pos ha).trans_le hy
  have hr0 := (div_pos hy' (by positivity : 0 < 4*B)).trans_le hr
  have hl := Real.log_le_log (div_pos hy' (by positivity)) hr
  rw [Real.log_div hy'.ne' (by positivity : (4:ℝ)*B ≠ 0)] at hl
  have hsmall : 1/r ≤ 8*B/a := by
    rw [div_le_div_iff₀ hr0 ha]
    have h := (div_le_iff₀ (by positivity : 0 < 4*B)).mp hr
    linarith only [hy,h]
  have hd : z + Real.log r - 1 ≤ 1/r * divergence r (Real.exp (-z)) := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hr0,divergence,Real.log_div hr0.ne'
      (Real.exp_pos _).ne',Real.log_exp]
    linarith only [Real.exp_pos (-z)]
  have hh := hd.trans (mul_le_mul_of_nonneg_right hsmall
    (divergence_nonneg hr0.le (Real.exp_pos _)))
  linarith only [hh,hl]

lemma cutoff_constant (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (ha : 0 < a) (hx : a ≤ x) (hflat : ∀ t ∈ Ioc 0 a, N t = N 0) :
    (∫ t in Ioc 0 x, N t) ≤ 2 * ∫ t in Ioc (a/2) x, N t := by
  have hh := half_pos ha
  have hha := half_le_self ha.le
  have hs (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ a) :
      (∫ t in Ioc u v, N t) = (v-u)*N 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioc
       (show EqOn N (fun _ => N 0) (Ioc u v) from fun t ht => hflat t ⟨hu.trans_lt ht.1,ht.2.trans hv⟩),
       setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr huv),smul_eq_mul]
  have he := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl (a/2))) measurableSet_Ioc
    (hN.mono_set (show Ioc 0 (a/2) ⊆ Ioi 0 from Ioc_subset_Ioi_self))
    (hN.mono_set (show Ioc (a/2) x ⊆ Ioi 0 from fun _ h => hh.trans h.1))
  rw [Ioc_union_Ioc_eq_Ioc hh.le (hha.trans hx),hs 0 _ le_rfl hh.le hha] at he
  have hl := setIntegral_mono_set (s := Ioc (a/2) a)
    (hN.mono_set (show Ioc (a/2) x ⊆ Ioi 0 from fun _ h => hh.trans h.1))
    (Filter.Eventually.of_forall hn)
    (Filter.Eventually.of_forall (show ∀ t ∈ Ioc (a/2) a, t ∈ Ioc (a/2) x from
      fun t ht => ⟨ht.1,ht.2.trans hx⟩))
  rw [hs _ _ hh.le hha le_rfl] at hl
  linarith only [hl,he]

theorem small_marks (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Measurable N) (hb : 0 < b) (he : elapsedTime (comparisonRate N b) V = 1)
    (hB : b + (∫ t in Ioi 0, N t) ≤ B)
    (ha : 0 < a) (hflat : ∀ t ∈ Ioc 0 a, N t = N 0)
    (hx : a ≤ x) (hxV : x ≤ V) :
    (∫ t in Ioc 0 x, N t) ≤ 32*B/a * surplus N b V +
      2*x * (2+Real.log (4*B)-Real.log x) := by
  let g := comparisonRate N b
  let f := fun t => divergence (path g t) (Real.exp (-N t))
  let j := fun t => 1+Real.log (4*B)-Real.log t
  have hB' : 0 < B := hb.trans_le ((le_add_of_nonneg_right (integral_nonneg hn)).trans hB)
  have hx' := ha.trans_le hx
  have hh := half_pos ha
  have hsub : Ioc (a/2) x ⊆ Ioc 0 x := Ioc_subset_Ioc_left hh.le
  have hsub' : Ioc (a/2) x ⊆ Icc 0 V := fun _ h => ⟨hh.le.trans h.1.le,h.2.trans hxV⟩
  have hgc : Continuous g := rate_continuous hN b
  have hgp (t : ℝ) : 0 < g t := hb.trans_le (rate_lower hn b t)
  have hgu (t : ℝ) : g t ≤ B := (rate_upper hN hn b t).trans hB
  have hfi : IntegrableOn f (Icc 0 V) :=
    divergence_integrable hN hn hm (path_continuous hgc hgp) V
  have hfn (t : ℝ) : 0 ≤ f t := divergence_nonneg (Z_range _).1 (Real.exp_pos _)
  have hfu : (∫ t in Ioc (a/2) x, f t) ≤ 2*surplus N b V :=
    (setIntegral_mono_set (s := Ioc (a/2) x) hfi (Filter.Eventually.of_forall hfn)
      (Filter.Eventually.of_forall fun _ h => hsub' h)).trans (entropy_comparison hN hn hm hb he).2
  have hlog : IntegrableOn Real.log (Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx'.le).mp intervalIntegral.intervalIntegrable_log'
  have hconst : IntegrableOn (fun _ => 1 + Real.log (4*B)) (Ioc 0 x) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hji : IntegrableOn j (Ioc 0 x) := hconst.sub hlog
  have hjn : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] j := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hf := path_lower hgc hgp hgu he (show t ∈ Icc 0 V from ⟨ht.1.le,ht.2.trans hxV⟩)
    have hle : t ≤ 4*B := (div_le_one (by positivity : 0 < 4*B)).mp
      (hf.trans (Z_range _).2)
    change 0 ≤ 1+Real.log (4*B)-Real.log t
    linarith only [Real.log_le_log ht.1 hle]
  have hju : (∫ t in Ioc (a/2) x, j t) ≤ x * (2+Real.log (4*B)-Real.log x) := by
    refine (setIntegral_mono_set (s := Ioc (a/2) x) hji hjn
      (Filter.Eventually.of_forall fun _ h => hsub h)).trans_eq ?_
    unfold j
    rw [integral_sub hconst hlog,
      setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hx'.le,smul_eq_mul,
      ← intervalIntegral.integral_of_le hx'.le,integral_log_from_zero]
    ring
  have hcut := cutoff_constant hN hn ha hx hflat
  have hmain : (∫ t in Ioc (a/2) x, N t) ≤ ∫ t in Ioc (a/2) x, 8*B/a * f t + j t := by
    apply setIntegral_mono_on (hN.mono_set (fun _ h => hh.trans h.1))
      (((hfi.mono_set hsub').const_mul _).add (hji.mono_set hsub)) measurableSet_Ioc
    intro t ht
    exact small_mark_point hB' ha ht.1.le (path_lower hgc hgp hgu he (hsub' ht)) (N t)
  rw [integral_add ((hfi.mono_set hsub').const_mul _) (hji.mono_set hsub),integral_const_mul] at hmain
  have hfac : 32*B/a * surplus N b V = 2*(8*B/a * (2*surplus N b V)) := by ring
  rw [hfac]
  linarith only [hcut,hmain,hju,mul_le_mul_of_nonneg_left hfu (by positivity : 0 ≤ 8*B/a)]

lemma censor_flat (M : ℝ → ℝ) (ha : 0 ≤ a) (hy : y ∈ Ioc 0 a) :
    censor M a y = censor M a 0 := by
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ t ∂cutoffLaw, t ∈ Ioc (1:ℝ) 2 from
    ae_restrict_mem measurableSet_Ioc] with t ht
  have h := hy.2.trans (le_mul_of_one_le_left ha ht.1.le)
  rw [max_eq_right h,max_eq_right (hy.1.le.trans h)]

theorem small_marks_root {A : ℝ} (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Measurable N) (hb : 0 < b) (he : elapsedTime (comparisonRate N b) V = 1)
    (hB : b + (∫ t in Ioi 0, N t) ≤ B)
    (ha : 0 < a) (hflat : ∀ t ∈ Ioc 0 a, N t = N 0)
    (hx : a ≤ x) (hxV : x ≤ V) (hA : 0 < A) (hroot : a = A * surplus N b V) :
    (∫ t in Ioc 0 x, N t) ≤ 32*B/A + 2*x * (2+Real.log (4*B)-Real.log x) := by
  have heq : 32*B/a * surplus N b V = 32*B/A := by
    field_simp
    linarith only [congrArg (fun y => 32*B*y) hroot]
  rw [← heq]
  exact small_marks hN hn hm hb he hB ha hflat hx hxV

end FreeOrder.Upper.Pooling
end
