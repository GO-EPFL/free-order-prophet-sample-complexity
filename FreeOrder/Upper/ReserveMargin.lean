import FreeOrder.Upper.NullGain

/-! A uniform reserve margin on the null space. The estimates use the
positive quadratic form in the three normalized mean shares. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace FreeOrder.Upper.Pooling
local notation "C₀" => Cert.IID.Scalar.fraction
variable {η b s a c r e δ θ m K d p q y : ℝ} {f : ℝ → ℝ}

def terminalCoefficient := (1-C₀)^2/C₀

theorem terminal_positive : 0 < terminalCoefficient :=
  div_pos (sq_pos_of_pos (sub_pos.mpr fraction_lt)) fraction_pos

lemma reserve_algebra (hc : 0 ≤ c) (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hd : 0 < d)
    (hp : 0 < p) (hpq : p ≤ q) (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hm : 0 < m) (hy : 0 ≤ y) (hy' : y ≤ δ*θ)
    (hlo : 1 ≤ c+r+θ) (hhi : c+r+θ ≤ 1+δ*θ)
    (hsmall : e + d*δ ≤ d/4) (hcost : (e+d*δ)*q + 2*K*δ^2 ≤ m/2)
    (hpay : 2*K+1 ≤ d*q/2) :
    min (min (m/2) (d*p/2)) 1 / 3 ≤
      m*θ^2 + (p*c+q*r)*(d*(1-θ)-e) - K*(r+y)^2 := by
  let R := p*c+q*r
  let u := e+d*δ
  have hR : 0 ≤ R := add_nonneg (mul_nonneg hp.le hc) (mul_nonneg (hp.le.trans hpq) hr)
  have hu : 0 ≤ u := add_nonneg he (mul_nonneg hd.le hδ)
  have hR' : R ≤ q*(c+r) := by unfold R; linarith only [mul_le_mul_of_nonneg_right hpq hc]
  have hterm : R*θ ≤ R*(c+r)+q*θ^2 := by
    rcases le_total θ (c+r) with h|h
    · exact (mul_le_mul_of_nonneg_left h hR).trans (le_add_of_nonneg_right
        (mul_nonneg (hp.le.trans hpq) (sq_nonneg _)))
    · exact (mul_le_mul_of_nonneg_right (hR'.trans (mul_le_mul_of_nonneg_left h
        (hp.le.trans hpq))) hθ).trans (by
          rw [mul_assoc,← sq]
          exact le_add_of_nonneg_left (mul_nonneg hR (add_nonneg hc hr)))
  have hmain : d/2*(p*c^2+q*r^2) - u*q*θ^2 ≤ R*(d*(1-θ)-e) := by
    have haux : d*(c+r) - e*(c+r) - u*θ ≤ d*(1-θ)-e := by
      unfold u
      linarith only [mul_le_mul_of_nonneg_left hhi hd.le,
        mul_le_mul_of_nonneg_left hlo he]
    have h₁ : d/2 ≤ d-e-u := by
      unfold u
      linarith only [hsmall,mul_nonneg hd.le hδ]
    have h₂ : p*c^2+q*r^2 ≤ R*(c+r) := by
      unfold R
      linarith only [mul_nonneg (mul_nonneg hp.le hc) hr,
        mul_nonneg (mul_nonneg (hp.le.trans hpq) hr) hc]
    linarith only [mul_le_mul_of_nonneg_left haux hR,
      mul_le_mul_of_nonneg_left hterm hu,
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg hR (add_nonneg hc hr)),
      mul_le_mul_of_nonneg_left h₂ hd.le]
  have hsq : K*(r+y)^2 ≤ 2*K*r^2+2*K*δ^2*θ^2 := by
    have h := pow_le_pow_left₀ hy hy' 2
    rw [mul_pow] at h
    linarith only [mul_le_mul_of_nonneg_left h hK,mul_nonneg hK (sq_nonneg (r-y))]
  let m₀ := min (min (m/2) (d*p/2)) 1
  have hm₀ : 0 ≤ m₀ := by unfold m₀; positivity
  have hsum : 1 ≤ 3*(θ^2+c^2+r^2) := by
    linarith only [pow_le_pow_left₀ zero_le_one hlo 2,sq_nonneg (θ-c),sq_nonneg (θ-r),
      sq_nonneg (c-r)]
  have hlow : m₀/3 ≤ m/2*θ^2 + d*p/2*c^2 + r^2 := by
    have ha : m₀ ≤ m/2 := (min_le_left _ _).trans (min_le_left _ _)
    have hb : m₀ ≤ d*p/2 := (min_le_left _ _).trans (min_le_right _ _)
    have hx : m₀ ≤ 1 := min_le_right _ _
    linarith only [mul_le_mul_of_nonneg_left hsum hm₀,mul_le_mul_of_nonneg_right ha (sq_nonneg θ),
      mul_le_mul_of_nonneg_right hb (sq_nonneg c),mul_le_mul_of_nonneg_right hx (sq_nonneg r)]
  change m₀/3 ≤ m*θ^2 + R*(d*(1-θ)-e) - K*(r+y)^2
  change u*q+2*K*δ^2 ≤ m/2 at hcost
  linarith only [hlow,hmain,hsq,mul_le_mul_of_nonneg_right hcost (sq_nonneg θ),
    mul_le_mul_of_nonneg_right hpay (sq_nonneg r)]

theorem removal_limit (hb : 0 < b) (hη : η ∈ Ioo (0:ℝ) 1) (hs : 0 ≤ s)
    (hshape : ∀ u ∈ Icc η 1, f (referencePath b u) = s*(b/referenceSurvival u-b)) :
    (∫ u in Icc η 1, weightedProfile f b u) ≤
      terminalCoefficient * (s*b*C₀/(1-C₀)) := by
  have he : (∫ u in Icc η 1, weightedProfile f b u) =
      s*b * (∫ u in Icc η 1, 1-referenceSurvival u) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    dsimp only [weightedProfile]
    rw [hshape u hu]
    have hq := (reference_survival_positive u).ne'
    field_simp
  have hi : IntegrableOn (fun u => 1-referenceSurvival u) (Icc (0:ℝ) 1) :=
    (continuous_const.sub reference_survival_continuous).integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) 1)] (fun u => 1-referenceSurvival u) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact sub_nonneg.mpr ((reference_strict.monotoneOn hu
      (right_mem_Icc.mpr zero_le_one) hu.2).trans_eq reference_start)
  have hh := setIntegral_mono_set (s:=Icc η 1) hi hn
    (Filter.Eventually.of_forall fun _ hu => ⟨hη.1.le.trans hu.1,hu.2⟩)
  rw [integral_sub (integrable_const (μ:=volume.restrict (Icc (0:ℝ) 1)) _) reference_survival_continuous.integrableOn_Icc,
    setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left zero_le_one,smul_eq_mul,
    one_mul,reference_duration] at hh
  rw [he]
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hs hb.le)).trans_eq ?_
  have h₁ := fraction_pos.ne'
  have h₂ := (sub_pos.mpr fraction_lt).ne'
  unfold terminalCoefficient
  field_simp

end FreeOrder.Upper.Pooling
end
