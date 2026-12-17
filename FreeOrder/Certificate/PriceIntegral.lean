import FreeOrder.Certificate.RankPrice
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

open MeasureTheory intervalIntegral

def price (α t : ℝ) := v t*M α t
def tm (α r : ℝ) := ∫ t in Ioi r, price α t
def av (α r : ℝ) := tm α r/v r
def model (α : ℝ) := clk α (av α)

variable {α x y : ℝ}

theorem markModel (α x : ℝ) : mark (model α) x = M α x := rfl
theorem TModel (α : ℝ) : TM (model α) = tm α := by
  ext x
  exact mul_div_cancel₀ _ (vp x).ne'

theorem priceModel (α x : ℝ) : priceF (model α) (F (model α) x) = M α x := by
  change 1/(1+α-F₀ x)-3/8*F₀ x = 1/(α+(1+x)*v x)-3/8*F₀ x
  rw [show 1+α-F₀ x = α+(1+x)*v x by unfold F₀;ring]

theorem priceMeas (α : ℝ) : Measurable (price α) := by
  unfold price M F₀ H₀ v
  fun_prop

theorem vc : Continuous v := continuous_iff_continuousAt.mpr (fun x => (vDeriv x).continuousAt)

theorem Params.pc (h : Params α) (hx : 0 ≤ x) : ContinuousAt (price α) x :=
  (vc.continuousAt.mul (h.mDeriv hx).continuousAt)

theorem vInt (x : ℝ) : Integrable v (volume.restrict (Ioi x)) := integrableOn_exp_neg_Ioi x
theorem vTailInt (x : ℝ) : (∫ t in Ioi x, v t) = v x := integral_exp_neg_Ioi x
theorem vSlice (hl : x ≤ y) : (∫ t in x..y, v t) = v x-v y := by
  rw [← integral_Ioi_sub_Ioi (vInt x) hl,vTailInt,vTailInt]

theorem Params.priceInt (h : Params α) (hx : 0 ≤ x) :
    IntegrableOn (price α) (Ioi x) := by
  apply ((vInt x).mul_const 3).mono' (priceMeas α).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=x))] with t ht
  obtain ⟨hl,hu⟩ := h.budget (hx.trans (mem_Ioi.mp ht).le)
  rw [Real.norm_eq_abs,price,abs_of_nonneg (mul_nonneg (vp t).le hl)]
  exact mul_le_mul_of_nonneg_left hu (vp t).le

theorem Params.avBounds (h : Params α) (hx : 0 ≤ x) : M α x ≤ av α x ∧ av α x ≤ 3 := by
  have hi := h.priceInt hx
  have hh := (vInt x).mul_const (M α x)
  have hl := setIntegral_mono_on hh hi measurableSet_Ioi
    (fun t ht => mul_le_mul_of_nonneg_left (h.mono x t hx (mem_Ioi.mp ht).le) (vp t).le)
  have hu := setIntegral_mono_on hi ((vInt x).mul_const 3) measurableSet_Ioi
    (fun t ht => mul_le_mul_of_nonneg_left (h.budget (hx.trans (mem_Ioi.mp ht).le)).2 (vp t).le)
  rw [MeasureTheory.integral_mul_const,vTailInt] at hl hu
  unfold av tm
  rw [le_div_iff₀ (vp x),div_le_iff₀ (vp x),mul_comm (M α x),mul_comm (3:ℝ)]
  exact ⟨hl,hu⟩

theorem Params.priceSlice (h : Params α) (hx : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (price α) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hxy]
  intro t ht
  exact (h.pc (hx.trans ht.1)).continuousWithinAt

theorem Params.slices (h : Params α) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (v x-v y)*M α x ≤ tm α x-tm α y ∧ tm α x-tm α y ≤ (v x-v y)*M α y := by
  have hi := h.priceSlice hx hxy
  have h₁ := vc.intervalIntegrable x y (μ:=volume)
  unfold tm
  rw [integral_Ioi_sub_Ioi (h.priceInt hx) hxy,← vSlice hxy,
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const]
  exact ⟨intervalIntegral.integral_mono_on hxy (h₁.mul_const _) hi
      (fun t ht => mul_le_mul_of_nonneg_left (h.mono _ _ hx ht.1) (vp t).le),
    intervalIntegral.integral_mono_on hxy hi (h₁.mul_const _)
      (fun t ht => mul_le_mul_of_nonneg_left (h.mono _ _ (hx.trans ht.1) ht.2) (vp t).le)⟩

theorem balance (α x : ℝ) : v x*av α x = tm α x := mul_div_cancel₀ _ (vp x).ne'

theorem Params.avMono (h : Params α) : Increasing (av α) := by
  intro x y hx hxy
  have hs := (h.slices hx hxy).2
  have hm := mul_le_mul_of_nonneg_left (h.avBounds (hx.trans hxy)).1 (sub_nonneg.mpr (vDown hxy))
  apply (mul_le_mul_iff_right₀ (vp x)).mp
  linarith only [hs,hm,balance α x,balance α y]

theorem Params.tmEq (h : Params α) (hx : 0 ≤ x) :
    tm α x = tm α 0-(∫ t in 0..x, price α t) := by
  rw [← integral_Ioi_sub_Ioi (h.priceInt le_rfl) hx]
  unfold tm
  ring

theorem Params.primitive (h : Params α) (hx : 0 ≤ x) :
    HasDerivAt (fun u => tm α 0-∫ t in 0..u, price α t) (-(v x*M α x)) x :=
  (integral_hasDerivAt_right (h.priceSlice le_rfl hx)
    (priceMeas α).stronglyMeasurable.stronglyMeasurableAtFilter (h.pc hx)).const_sub _

theorem Params.tmSec (h : Params α) : Secant (TM (model α))
    (fun x => -((model α).v x*priceF (model α) (F (model α) x))) := by
  rw [TModel]
  have hi := secantFull (fun t ht => h.primitive (x:=t) ht)
  intro x y hx hy
  obtain ⟨z,hl,hu,he⟩ := hi x y hx hy
  exact ⟨z,hl,hu,by simp only [h.tmEq hx,h.tmEq hy,priceModel]; exact he⟩

end Cert.RealBridge
