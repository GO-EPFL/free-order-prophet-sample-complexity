import FreeOrder.Lower.HKScale
import FreeOrder.Lower.TailShift

/-! A common-support perturbation of the Hill--Kertz law. Clipping the
logarithmic displacement by a tent preserves the scaled law on the
interior. Secant estimates do not require differentiability at the collars. -/

open Set MeasureTheory FreeOrder.FullInfo
noncomputable section
namespace FreeOrder.Lower.HillKertz
variable {c a r : ℝ} (hc : 0 < c) (h1 : c < 1)

def increment (r t : ℝ) := intensity hc h1 (t/r) - intensity hc h1 t

include hc h1

theorem increment_local (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ r ∈ Icc (1:ℝ) 2,
      ContinuousOn (increment hc h1 r) (Icc a (coordinate c 1 - a)) ∧
      ∀ x ∈ Icc a (coordinate c 1 - a), ∀ y ∈ Icc a (coordinate c 1 - a),
        |increment hc h1 r y - increment hc h1 r x| ≤ K*(r-1)*|y-x| := by
  let V := coordinate c 1
  have hV : 0 < V := endpoint_pos hc h1
  obtain ⟨K,hK,hs,hl⟩ := logSlope_compact hc h1 (half_pos ha)
    (show V-a < V by linarith)
  refine ⟨K*(V+1), by positivity, ?_⟩
  intro r hr
  have hrp := zero_lt_one.trans_le hr.1
  let I := Icc a (V-a)
  let d := fun t => logSlope hc h1 (t/r)*(1/r) - logSlope hc h1 t
  have hx (t : ℝ) (ht : t ∈ I) : t ∈ Icc (a/2) (V-a) :=
    ⟨(half_le_self ha.le).trans ht.1,ht.2⟩
  have hy (t : ℝ) (ht : t ∈ I) : t/r ∈ Icc (a/2) (V-a) := by
    refine ⟨(le_div_iff₀ hrp).mpr ?_,(div_le_self (ha.le.trans ht.1) hr.1).trans ht.2⟩
    linarith only [mul_le_mul_of_nonneg_left hr.2 ha.le,ht.1]
  have hsub : Icc (a/2) (V-a) ⊆ Ioo 0 (coordinate c 1) :=
    Icc_subset_Ioo (half_pos ha) (sub_lt_self _ ha)
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivAt (increment hc h1 r) (d t) t :=
    ((intensity_derivative hc h1 (hsub (hy t ht))).comp_of_eq t
      ((hasDerivAt_id' t).div_const r) rfl).sub (intensity_derivative hc h1 (hsub (hx t ht)))
  refine ⟨fun t ht => (hd t ht).continuousAt.continuousWithinAt, ?_⟩
  have hd' (t : ℝ) (ht : t ∈ I) : ‖d t‖ ≤ K*(V+1)*(r-1) := by
    let p := logSlope hc h1 (t/r)
    let q := logSlope hc h1 t
    have hdr := sub_nonneg.mpr hr.1
    have hfrac := div_le_self hdr hr.1
    have hpt : |p| ≤ K := hs _ (hy t ht)
    have hdelta : |p-q| ≤ K*(V*(r-1)) := by
      have hstep : |t/r-t| ≤ V*(r-1) := by
        rw [abs_of_nonpos (sub_nonpos.mpr (div_le_self (ha.le.trans ht.1) hr.1)),
          neg_sub, show t-t/r = t*((r-1)/r) by field_simp]
        exact mul_le_mul (ht.2.trans (sub_le_self _ ha.le)) hfrac
          (div_nonneg hdr hrp.le) hV.le
      exact (hl t (hx t ht) (t/r) (hy t ht)).trans (mul_le_mul_of_nonneg_left hstep hK.le)
    have hprod : |p*((r-1)/r)| ≤ K*(r-1) := by
      rw [abs_mul,abs_of_nonneg (div_nonneg hdr hrp.le)]
      exact mul_le_mul hpt hfrac (div_nonneg hdr hrp.le) hK.le
    rw [Real.norm_eq_abs]
    change |p*(1/r)-q| ≤ _
    rw [show p*(1/r)-q = (p-q)-p*((r-1)/r) by field_simp; ring]
    exact (abs_sub _ _).trans (by linarith only [hdelta,hprod])
  intro x hxx y hyy
  have h := (convex_Icc a (V-a)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt) hd' hxx hyy
  simpa only [Real.norm_eq_abs] using h

omit hc h1 in
private lemma tent_lipschitz {x y l u k : ℝ} (hk : 0 ≤ k) :
    |k*min (y-l) (u-y) - k*min (x-l) (u-x)| ≤ k*|y-x| := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hk]
  apply mul_le_mul_of_nonneg_left _ hk
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [show y-l-(x-l) = y-x by ring,show u-y-(u-x) = -(y-x) by ring,abs_neg,max_self]

omit hc h1 in
private lemma clamp_mass {V l u : ℝ} (A : MaximumCurve V) (h : l ≤ u)
    (x y : ℝ) (hxy : x ≤ y) :
    A.G (projIcc l u h y) - A.G (projIcc l u h x) ≤ A.G y - A.G x := by
  by_cases hl : y ≤ l
  · rw [projIcc_of_le_left h hl,projIcc_of_le_left h (hxy.trans hl),sub_self]
    exact sub_nonneg.mpr (A.mono hxy)
  by_cases hu : u ≤ x
  · rw [projIcc_of_right_le h hu,projIcc_of_right_le h (hu.trans hxy),sub_self]
    exact sub_nonneg.mpr (A.mono hxy)
  apply sub_le_sub (A.mono _) (A.mono _)
  · exact max_le (not_le.mp hl).le (min_le_right _ _)
  · exact le_max_of_le_right (le_min (not_le.mp hu).le le_rfl)


structure Splice (hc : 0 < c) (h1 : c < 1) (a r δ : ℝ)
    extends TailShift (curve hc h1) δ where
  left : ∀ x ≤ a, s x = 0
  right : ∀ x ≥ coordinate c 1 - a, s x = 0
  interior : ∀ x ∈ Icc (2*a) (coordinate c 1 - 2*a), s x = increment hc h1 r x
  upper : ∀ x > 0, s x ≤ increment hc h1 r x

theorem increment_nonneg (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) :
    0 ≤ increment hc h1 r x := by
  have hp := G_positive hc h1 (div_pos hx (zero_lt_one.trans_le hr))
  have hl := Real.log_le_log hp ((curve hc h1).mono (div_le_self hx.le hr))
  unfold increment intensity
  linarith only [hl]

/-- One local constant works for all sufficiently small positive scales.
The displacement bound relative to pure rescaling uses a global constant. -/
theorem splice_exists (ha : 0 < a) (haV : 4*a ≤ coordinate c 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ r ∈ Icc (1:ℝ) 2, L*(r-1) ≤ 1/4 →
      Nonempty (Splice hc h1 a r (L*(r-1))) := by
  let V := coordinate c 1
  have hV : 0 < V := endpoint_pos hc h1
  have hA : a ≤ V-a := by unfold V; linarith
  have hU : V-a ≤ V := sub_le_self _ ha.le
  let K := scaleConstant c
  have hK : 0 < K := scaleConstant_pos hc h1
  have hf := floor_pos hc h1
  obtain ⟨M,hM,hinc⟩ := increment_local hc h1 ha
  let H := max M (K/a)
  let L := max K (H / floorSlope c)
  have hLM : M ≤ L * floorSlope c :=
    (le_max_left M (K/a)).trans ((div_le_iff₀ hf).mp (le_max_right _ _))
  have hLK : K/a ≤ L * floorSlope c :=
    (le_max_right M (K/a)).trans ((div_le_iff₀ hf).mp (le_max_right _ _))
  have hL : 0 < L := lt_of_lt_of_le hK (le_max_left _ _)
  refine ⟨L,hL,?_⟩
  intro r hr hδ
  let I := Icc a (V-a)
  let P := fun x => (projIcc a (V-a) hA x : ℝ)
  have hP (x : ℝ) : P x ∈ I := (projIcc a (V-a) hA x).property
  have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  let k := K/a*(r-1)
  have hrn := sub_nonneg.mpr hr.1
  have hk : 0 ≤ k := mul_nonneg (div_nonneg hK.le ha.le) hrn
  let tent := fun x => k * min (x-a) (V-a-x)
  let f := increment hc h1 r
  let s := fun x => min (f (P x)) (tent (P x))
  have hct : Continuous tent := by unfold tent; fun_prop
  have hfs : Continuous (f ∘ P) := (hinc r hr).1.comp_continuous hPc hP
  have hsc : Continuous s := hfs.min (hct.comp hPc)
  have hfi (x : ℝ) (hx : x ∈ I) : f x ∈ Icc (0:ℝ) (K*(r-1)) :=
    scaled_increment hc h1 hr.1 (ha.trans_le hx.1)
      (hx.2.trans (hU.trans (le_mul_of_one_le_left hV.le hr.1)))
  have hti (x : ℝ) (hx : x ∈ I) : 0 ≤ tent x :=
    mul_nonneg hk (le_min (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
  have hnl (x : ℝ) : 0 ≤ s x := le_min (hfi _ (hP x)).1 (hti _ (hP x))
  have hl (x : ℝ) (hx : x ≤ a) : s x = 0 := by
    apply le_antisymm _ (hnl x)
    refine (min_le_right _ _).trans ?_
    simp only [P,tent,projIcc_of_le_left hA hx,sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos hk (min_le_left _ _)
  have hu (x : ℝ) (hx : V-a ≤ x) : s x = 0 := by
    apply le_antisymm _ (hnl x)
    refine (min_le_right _ _).trans ?_
    simp only [P,tent,projIcc_of_right_le hA hx,sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos hk (min_le_right _ _)
  have hvar (x y : ℝ) (hxy : x ≤ y) :
      |s y-s x| ≤ L*(r-1)*((curve hc h1).G y-(curve hc h1).G x) := by
    have hp : P x ≤ P y := monotone_projIcc hA hxy
    have hstep := (secant_bounds hc h1 (ha.le.trans (hP x).1) hp ((hP y).2.trans hU)).1
    have hm := clamp_mass (curve hc h1) hA x y hxy
    have hmono := mul_le_mul_of_nonneg_left (hstep.trans hm) (mul_nonneg hL.le hrn)
    refine (abs_min_sub_min_le_max _ _ _ _).trans ((max_le ?_ ?_).trans hmono)
    · refine ((hinc r hr).2 _ (hP x) _ (hP y)).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hp)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLM hrn)
        (sub_nonneg.mpr hp)).trans_eq (by ring)
    · refine (tent_lipschitz hk).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hp)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLK hrn)
        (sub_nonneg.mpr hp)).trans_eq (by ring)
  have hmid (x : ℝ) (hx : x ∈ Icc (2*a) (V-2*a)) : s x = f x := by
    have hxi : x ∈ Icc a (V-a) := ⟨by linarith only [ha,hx.1],by linarith only [ha,hx.2]⟩
    have hpx : P x = x := by simp only [P,projIcc_of_mem hA hxi]
    have hta : a ≤ min (x-a) (V-a-x) := le_min (by linarith only [hx.1]) (by linarith only [hx.2])
    unfold s
    rw [hpx,min_eq_left]
    exact (hfi x hxi).2.trans ((show K*(r-1) = k*a by unfold k; field_simp).trans_le
      (mul_le_mul_of_nonneg_left hta hk))
  have hupper (x : ℝ) (hx : 0 < x) : s x ≤ f x := by
    by_cases hi : x ∈ Icc a (V-a)
    · unfold s
      have he : P x = x := by simp only [P,projIcc_of_mem hA hi]
      rw [he]
      exact min_le_left _ _
    have hzero : s x = 0 := by
      rcases le_total x a with h|h
      · exact hl x h
      exact hu x (le_of_not_ge fun h' => hi ⟨h,h'⟩)
    rw [hzero]
    exact increment_nonneg hc h1 hr.1 hx
  exact ⟨⟨⟨s,hsc,fun x => ⟨hnl x,(min_le_left _ _).trans ((hfi _ (hP x)).2.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hrn))⟩,hvar,hu V hU,hδ⟩,
    hl,hu,hmid,hupper⟩⟩


namespace Splice
variable {hc h1} {δ : ℝ} (B : Splice hc h1 a r δ)
theorem error_range (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) (hxT : x ≤ r*coordinate c 1) :
    B.s x - increment hc h1 r x ∈ Icc (-(scaleConstant c*(r-1))) 0 := by
  have hu := (scaled_increment hc h1 hr hx hxT).2
  exact ⟨by unfold increment; linarith only [hu,(B.range x).1],
    sub_nonpos.mpr (B.upper x hx)⟩

def ordinaryLikelihood (n : ℕ) [NeZero n] (ha : 0 < a)
    (haV : 2*a ≤ coordinate c 1) :
    Likelihood ((curve hc h1).ordinary n) (B.shifted.ordinary n)
      ((-Real.log ((curve hc h1).G a)/n)*(4*δ)^2) :=
  B.toTailShift.likelihood n (by linarith : a ≤ coordinate c 1-a)
    (G_positive hc h1 ha) B.left B.right

theorem ordinaryDensity (n : ℕ) [NeZero n] :
    ENNReal.ofReal ((floorSlope c/2)/n) • volume.restrict (Ioc 0 (coordinate c 1)) ≤
      B.shifted.ordinary n := by
  exact B.toTailShift.shifted_density n (endpoint_pos hc h1).le (floor_pos hc h1).le
    (fun _ hx _ hy hxy => (secant_bounds hc h1 hx.1 hxy hy.2).1)

theorem replacedDensity (n : ℕ) [NeZero n] {q H : ℝ} (hq : q ≤ 1/2) :
    ENNReal.ofReal ((floorSlope c/4)/n) • volume.restrict (Ioc 0 (coordinate c 1)) ≤
      replaceLaw (B.shifted.ordinary n) q H := by
  have hnon : 0 ≤ 1-q := by linarith
  have hfd := (floor_pos hc h1).le
  have hle : (floorSlope c/4)/n ≤ (1-q)*((floorSlope c/2)/n) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  apply le_trans (b := ENNReal.ofReal ((1-q)*((floorSlope c/2)/n)) •
      volume.restrict (Ioc 0 (coordinate c 1)))
  · intro S
    rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _
  rw [ENNReal.ofReal_mul hnon,← smul_smul]
  unfold replaceLaw
  apply Measure.le_add_right
  intro S
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_right (B.ordinaryDensity n S) _

def replacedLikelihood (n : ℕ) [NeZero n] (ha : 0 < a)
    (haV : 2*a ≤ coordinate c 1) {p q H : ℝ} (hH : coordinate c 1 < H)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    Likelihood (replaceLaw ((curve hc h1).ordinary n) p H) (replaceLaw (B.shifted.ordinary n) q H)
      ((-Real.log ((curve hc h1).G a)/n)*(4*δ)^2 + (p-q)^2/(q*(1-q))) :=
  (B.ordinaryLikelihood n ha haV).withAtom
    ((B.shifted.supported n).mono fun _ hx => (hx.2.trans_lt hH).ne) hp hq

end Splice

end FreeOrder.Lower.HillKertz
