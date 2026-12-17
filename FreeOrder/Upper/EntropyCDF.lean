import FreeOrder.Upper.RealRow
import FreeOrder.Lower.HKScale

/-! Extend the entropy comparison beyond the terminal threshold by
saturating the reference CDF at one. This gives a quantitative L¹
estimate on the entire reward domain. -/
noncomputable section
open Set Filter MeasureTheory
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock FreeOrder.Lower.HillKertz
local notation "C₀" => Cert.IID.Scalar.fraction
variable {N g v : ℝ → ℝ} {r s δ x y b B V ε : ℝ}

theorem hellinger_scalar (hr : 0 ≤ r) (hs : 0 < s) :
    (Real.sqrt r - Real.sqrt s)^2 ≤ divergence r s := by
  rcases hr.eq_or_lt with h|h
  · subst r; simp [divergence, Real.sq_sqrt hs.le]
  have hu := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hs) (Real.sqrt_pos.mpr h))
  rw [Real.log_div (Real.sqrt_pos.mpr hs).ne' (Real.sqrt_pos.mpr h).ne',
    Real.log_sqrt hs.le,Real.log_sqrt h.le] at hu
  have he : r*(Real.sqrt s / Real.sqrt r) = Real.sqrt r*Real.sqrt s := by
    rw [← mul_div_assoc,div_eq_iff (Real.sqrt_pos.mpr h).ne']
    linarith only [congrArg (fun z => z * Real.sqrt s) (Real.sq_sqrt h.le)]
  have hmul := mul_le_mul_of_nonneg_left hu h.le
  rw [mul_sub r (Real.sqrt s / Real.sqrt r),he] at hmul
  rw [divergence,Real.log_div h.ne' hs.ne']
  linarith only [hmul,Real.sq_sqrt h.le,Real.sq_sqrt hs.le]

theorem cdf_scalar (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) 1) (hδ : 0 < δ) :
    |r-s| ≤ δ + divergence r s / δ := by
  have h₁ := (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hr.2⟩ : Real.sqrt r ≤ 1)
  have h₂ := (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hs.2⟩ : Real.sqrt s ≤ 1)
  have hd : |r-s| ≤ |Real.sqrt r - Real.sqrt s| * 2 := by
    rw [show r-s = (Real.sqrt r-Real.sqrt s)*(Real.sqrt r+Real.sqrt s) by
      linarith only [Real.sq_sqrt hr.1,Real.sq_sqrt hs.1.le],abs_mul,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  refine hd.trans ?_
  rw [← sub_le_iff_le_add',le_div_iff₀ hδ]
  linarith only [sq_nonneg (|Real.sqrt r - Real.sqrt s| - δ),
    sq_abs (Real.sqrt r-Real.sqrt s),hellinger_scalar hr.1 hs.1]

lemma path_top (hg : Continuous g) (hp : ∀ t, 0 < g t) (he : elapsedTime g V = 1)
    (hx : V ≤ x) : path g x = 1 := by
  have hu : 1 ≤ elapsedTime g x := he.symm.trans_le ((clock_strict hg hp).monotone hx)
  exact le_antisymm (Z_range _).2 (Z_one.symm.trans_le (reference.mono hu))

theorem extended_gap (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t) (hm : Measurable N)
    (hb : 0 < b) (he : elapsedTime (comparisonRate N b) V = 1) :
    let g := comparisonRate N b
    let d := fun x => divergence (path g x) (Real.exp (-N x))
    IntegrableOn d (Ioi 0) ∧
      (∫ x in Ioi 0, d x) = surplus N b V / C₀ := by
  intro g d
  have hg := rate_continuous hN b
  have hp := fun x => hb.trans_le (rate_lower hn b x)
  obtain ⟨hv,hc,hD,hz,hend,hr,hder,_⟩ := path_data hg hb (rate_lower hn b) he
  have h := entropy_identity hN hn hm hv.le hc hD hz hend hr hder
  have hi := divergence_integrable hN hn hm hc V
  have htail := (hN.sub (max_integrable hN hn hm)).mono_set (Ioi_subset_Ioi hv.le)
  have hsame : EqOn d (fun x => N x - (1-Real.exp (-N x))) (Ioi V) := by
    intro x hx
    dsimp only [d,divergence]
    rw [path_top hg hp he (le_of_lt hx),one_div,Real.log_inv,Real.log_exp]
    ring
  have hi' : IntegrableOn d (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hv.le,integrableOn_union]
    exact ⟨hi.mono_set Ioc_subset_Icc_self,htail.congr_fun hsame.symm measurableSet_Ioi⟩
  refine ⟨hi',?_⟩
  rw [split_tail d hi' le_rfl hv.le,setIntegral_congr_fun measurableSet_Ioi hsame,add_comm,
    ← integral_Icc_eq_integral_Ioc]
  exact h

lemma scale_cdf_step (hb : 0 < b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    refCDF b y - refCDF b x ≤ 2/b*(y-x) := by
  let V := coordinate C₀ 1
  let G := (curve fraction_pos fraction_lt).G
  have h' : 1/C₀ ≤ 2 := (div_le_iff₀ fraction_pos).mpr (by
    linarith only [Cert.IID.Scalar.fractionBounds.1])
  have hu : 0 ≤ x/b := div_nonneg hx hb.le
  have hv : x/b ≤ y/b := div_le_div_of_nonneg_right hxy hb.le
  have he : 2/b*(y-x) = 2*(y/b-x/b) := by ring
  rw [he,refCDF,refCDF]
  rcases le_total V (x/b) with h|h
  · rw [at_top fraction_pos fraction_lt h,at_top fraction_pos fraction_lt (h.trans hv),sub_self]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hv)
  have hsub : min V (y/b) ≤ y/b := min_le_right _ _
  have heq : G (y/b) = G (min V (y/b)) := by
    rcases le_total V (y/b) with h1|h1
    · rw [min_eq_left h1]
      exact (at_top fraction_pos fraction_lt h1).trans (curve fraction_pos fraction_lt).top.symm
    rw [min_eq_right h1]
  change G (y/b) - G (x/b) ≤ _
  rw [heq]
  exact (secant_bounds fraction_pos fraction_lt hu (le_min h hv) (min_le_left _ _)).2.trans
    (mul_le_mul h' (sub_le_sub hsub le_rfl) (sub_nonneg.mpr (le_min h hv)) (by norm_num))

end FreeOrder.Upper.Pooling
end
