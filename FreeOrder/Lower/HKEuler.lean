import FreeOrder.Lower.HKFlow

/-! Uniform Bellman discretization of the second experiment. -/
open Set MeasureTheory Filter FreeOrder.Upper FreeOrder.Upper.Pooling
noncomputable section
namespace FreeOrder.Lower.HillKertz
variable {c a r δ : ℝ} {hc : 0 < c} {h1 : c < 1}

def squareMoment (hc : 0 < c) (h1 : c < 1) := ∫ x in Ioi 0, intensity hc h1 x ^ 2
theorem squareMoment_nn (hc : 0 < c) (h1 : c < 1) : 0 ≤ squareMoment hc h1 :=
  integral_nonneg fun _ => sq_nonneg _

namespace Splice
variable (B : Splice hc h1 a r δ)

theorem square_bound (ha : 0 ≤ a) :
    IntegrableOn (fun x => B.N x ^ 2) (Ioi 0) ∧
    (∫ x in Ioi 0, B.N x ^ 2) ≤ 2*squareMoment hc h1 + 2*coordinate c 1 := by
  let V := coordinate c 1
  have hV : 0 < V := endpoint_pos hc h1
  let S := (Ioc (0:ℝ) V).indicator (fun _ => (1:ℝ))
  have hs : IntegrableOn S (Ioi 0) := by
    have hh : Integrable S volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    exact hh.integrableOn
  have hsi : (∫ x in Ioi 0, S x) = V := by
    rw [show S = (Ioc (0:ℝ) V).indicator (fun _ => (1:ℝ)) from rfl,
      integral_indicator_const _ measurableSet_Ioc,measureReal_restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self,Real.volume_real_Ioc,sub_zero,max_eq_left hV.le,
      smul_eq_mul,mul_one]
  have hN := log_moment hc h1 2 (by norm_num)
  have hu : (fun t => B.N t ^ 2) ≤ᵐ[volume.restrict (Ioi 0)]
      (fun t => 2*intensity hc h1 t ^ 2 + 2*S t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    by_cases hh : x ≤ V
    · have hsx : S x = 1 := indicator_of_mem (show x ∈ Ioc 0 V from ⟨hx,hh⟩) _
      rw [hsx,N]
      have hsb := pow_le_one₀ (B.range x).1 ((B.range x).2.trans (B.small.trans (by norm_num))) (n:=2)
      nlinarith only [hsb,sq_nonneg (intensity hc h1 x - B.s x)]
    · rw [B.N_high ha (not_le.mp hh).le,show S x = 0 from indicator_of_notMem
        (show x ∉ Ioc 0 V from fun h => hh h.2) _]
      nlinarith only [sq_nonneg (intensity hc h1 x)]
  have hj : IntegrableOn (fun t => 2*intensity hc h1 t ^ 2 + 2*S t) (Ioi 0) :=
    (hN.const_mul 2).add (hs.const_mul 2)
  have hi : IntegrableOn (fun x => B.N x ^ 2) (Ioi 0) := by
    apply hj.mono' (B.N_meas.pow_const 2).aestronglyMeasurable
    filter_upwards [hu] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hi,?_⟩
  have h := integral_mono_ae hi hj hu
  rw [integral_add (hN.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul,hsi] at h
  exact h

theorem rate_zero_le (ha : 0 ≤ a) (hr : r ∈ Icc (1:ℝ) 2) :
    B.rate 0 ≤ 2 * generator hc h1 0 := by
  have h := B.rate_le ha hr.1 0
  rw [scaled_rate hc h1 (zero_lt_one.trans_le hr.1) le_rfl,zero_div] at h
  exact h.trans (mul_le_mul_of_nonneg_right hr.2 (generator_positive hc h1 _).le)

theorem true_tail (n : ℕ) [NeZero n] {x : ℝ} (hx : 0 < x) :
    (B.shifted.ordinary n).real (Ioi x) = 1-Real.exp (-(B.N x/n)) := by
  have hp := G_positive hc h1 hx
  have hG : 0 < B.shifted.G x := mul_pos hp (Real.exp_pos _)
  have he : -Real.log (B.shifted.G x) = B.N x := by
    change -Real.log ((curve hc h1).G x * Real.exp (-B.s x)) = _
    rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp,N,intensity]
    ring
  rw [B.shifted.ordinary_tail n hG,he]

variable {B} {v : ℝ → ℝ} (hv : B.Trajectory v)
variable (hroot : (∫ x in Ioo (0 : ℝ) 1, 1/(c⁻¹-1+x*(1-Real.log x))) = 1)

include hv hroot in
theorem Trajectory.euler (ha : 0 ≤ a) (hr : r ∈ Icc (1:ℝ) 2)
    {n m : ℕ} [NeZero n] (hm : m ≤ n) {q H : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
    (hH : 0 < H) (hh : 2*coordinate c 1 ≤ H) (hqH : q*H = r/n) :
    |(bellman (replaceLaw (B.shifted.ordinary n) q H))^[m] 0 - v ((m:ℝ)/n)| ≤
      (squareMoment hc h1 + coordinate c 1 + 2*generator hc h1 0)/n +
      4*coordinate c 1/H := by
  let V := coordinate c 1
  have hV : 0 < V := endpoint_pos hc h1
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hnn : 0 ≤ 2*V := by positivity
  have hi : Integrable (fun x : ℝ => x) (B.shifted.ordinary n) := by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable V
    filter_upwards [B.shifted.supported n] with x hx
    simpa only [id_eq,Real.norm_eq_abs,abs_of_pos hx.1] using hx.2
  have hN := B.N_int ha
  obtain ⟨hs,hb⟩ := B.square_bound ha
  have hvb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : v t ∈ Icc 0 (2*V) :=
    ⟨hv.zero.ge.trans (hv.inc.monotone ht.1), (hv.below hroot ha hr.1 ht).trans
      (mul_le_mul hr.2 (continuation_mem hc h1 t).2 (continuation_mem hc h1 t).1 (by norm_num))⟩
  have hu (x : ℝ) (hx : 0 ≤ x) : B.rate x = r + ∫ t in Ioi x, B.N t := by
    rw [rate,comparisonRate,max_eq_right hx]
  have hg := replacement_euler (Nat.pos_of_ne_zero (NeZero.ne n)) hm hi hN hs
    (fun x _ => B.nn x) (fun _ hx => B.true_tail n hx) hq hqH hnn hh
    ((B.shifted.supported n).mono fun _ hx => hx.2.trans (by unfold V; linarith [endpoint_pos hc h1]))
    hu hv.zero hv.cont.continuousOn hvb (fun _ _ => hv.deriv _)
    (fun _ _ _ _ h => rate_antitone hN B.nn r (hv.inc.monotone h))
    (fun _ _ => (zero_lt_one.trans_le hr.1).le.trans (rate_lower B.nn r _))
  have hp : (n:ℝ)*q*H = r := by rw [mul_assoc,hqH,mul_div_cancel₀ _ hn.ne']
  have hq' : (n:ℝ)*q*(2*V) ≤ 4*V/H := by
    rw [le_div_iff₀ hH]
    linarith only [congrArg (·*(2*V)) hp,mul_le_mul_of_nonneg_right hr.2 hV.le]
  refine hg.trans ?_
  have h1' := div_le_div_of_nonneg_right hb (by positivity : 0 ≤ 2*(n:ℝ))
  have h2' := div_le_div_of_nonneg_right (B.rate_zero_le ha hr) hn.le
  rw [show (2*squareMoment hc h1 + 2*coordinate c 1)/(2*n) =
    (squareMoment hc h1+V)/n by unfold V; ring] at h1'
  change _ ≤ (squareMoment hc h1 + V + 2*generator hc h1 0)/n + 4*V/H
  rw [add_div (squareMoment hc h1+V)]
  linarith only [h1',h2',hq']

end Splice
end FreeOrder.Lower.HillKertz
