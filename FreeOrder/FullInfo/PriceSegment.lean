import FreeOrder.FullInfo.PriceSupport
import FreeOrder.FullInfo.PriceTangent

/-! Bound each part of the marker integral by a sum of two positive
parts of affine functions. Integration of the price slope is exact. -/
open MeasureTheory Set Real Cert Cert.Path Cert.RealBridge
open scoped Topology
noncomputable section
namespace FreeOrder.FullInfo.Direct

variable (p : Profile) {α a A B r x y u w h : ℝ}

def prefixCost (p : Profile) (α x u : ℝ) :=
  p.a * piece (p.hinge α (x/p.a)) u

lemma piece_step (ha : Params α)
    (hw : 0 ≤ u) (huw : u ≤ w) (hw' : w ≤ 1)
    (hl : ∀ s ∈ Icc u w, y ≤ p.a*p.Wbar s) (hpa : a ≤ p.a)
    (hh : (w-u)/((1341/1000-u)*(1341/1000-w)) - 3/8*(w-u) ≤ h) :
    prefixCost p α x w - prefixCost p α x u ≤
      h * max 0 (x-y) + (w-u)*(3/8)*max 0 (x-a*u) := by
  let H := Cert.Large.H (model α)
  let X := max 0 (x-y)
  let Y := max 0 (x-a*u)
  have hp : 0 ≤ X := le_max_left _ _
  have hq : 0 ≤ Y := le_max_left _ _
  have hd (t : ℝ) (ht : t ∈ Icc u w) :
      p.a * p.hinge α (x/p.a) t ≤ φM α t * X + 3/8 * Y := by
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hw.trans ht.1,ht.2.trans hw'⟩
    have ht₁ : a*u ≤ p.a*t := (mul_le_mul_of_nonneg_right hpa hw).trans
      (mul_le_mul_of_nonneg_left ht.1 p.ap.le)
    have hh₁ : x - p.a*p.Wbar t ≤ X := (sub_le_sub_left (hl t ht) _).trans (le_max_right _ _)
    have hh₂ : x - p.a*t ≤ Y := (sub_le_sub_left ht₁ _).trans (le_max_right _ _)
    rw [Profile.hinge,mul_max_of_nonneg _ _ p.ap.le,mul_zero]
    refine max_le (add_nonneg (mul_nonneg (slopePos' ha ht') hp) (by positivity)) ?_
    have hp' := p.ap
    refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left hh₁ (slopePos' ha ht'))
      (mul_le_mul_of_nonneg_left hh₂ (by norm_num : (0:ℝ) ≤ 3/8)))
    field_simp
  let Q := fun t => (H t-3/8*t)*X+t*(3/8)*Y
  let L := prefixCost p α x
  have hr : ContinuousOn H (Icc u w) := fun t ht =>
    (ha.headDeriv (ht.2.trans hw')).continuousAt.continuousWithinAt
  have hi := p.cHinge ha (x/p.a)
  have h₀ := slopeOrder (f:=L) (g:=fun t => Q t - Q u + L u)
    (continuous_const.mul (cpiece hi)).continuousOn
    (((((hr.sub (continuousOn_const.mul continuousOn_id)).mul continuousOn_const).add
      ((continuousOn_id.mul continuousOn_const).mul continuousOn_const)).sub continuousOn_const).add
        continuousOn_const)
    (by simp) huw (by
      intro t ht
      have ht' := Ioo_subset_Icc_self ht
      have he := (((ha.headDeriv (ht'.2.trans hw')).sub
        ((hasDerivAt_id' t).const_mul (3/8))).mul_const X).add
          (((hasDerivAt_id' t).mul_const (3/8)).mul_const Y)
      refine ⟨_,_,(dpiece hi ⟨hw.trans ht'.1,ht'.2.trans hw'⟩).const_mul _,
        (he.sub_const (Q u)).add_const (L u),?_⟩
      have h' := hd t ht'
      simpa only [φM,Cert.Large.slope,pow_two,mul_one,one_mul] using h')
  have hHead : H w - H u - 3/8*(w-u) ≤ h := by
    apply le_trans _ hh
    apply sub_le_sub _ le_rfl
    have hd₁ : 0 < 1341/1000-u := by linarith only [huw,hw']
    have hd₂ : 0 < 1341/1000-w := by linarith only [hw']
    have he₁ : 1341/1000-u ≤ 1+α-u := by linarith only [ha.lo]
    have he₂ : 1341/1000-w ≤ 1+α-w := by linarith only [ha.lo]
    have hu := hd₁.trans_le he₁
    have hv := hd₂.trans_le he₂
    change 1/(1+α-w)-1/(1+α-u) ≤ _
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (sub_nonneg.mpr huw)
      (mul_pos hd₁ hd₂) (mul_le_mul he₁ he₂ hd₂.le hu.le))
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_right hHead hp
  change L w-L u ≤ h * X + _ * Y
  unfold Q at h₀
  linarith only [h₀,hm]

end FreeOrder.FullInfo.Direct
end
