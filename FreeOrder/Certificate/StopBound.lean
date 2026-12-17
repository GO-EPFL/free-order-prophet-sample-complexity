import FreeOrder.Certificate.StableLag
import FreeOrder.Certificate.Cuts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.Integration

/-! ## LagLimit -/
noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

variable {α r h x : ℝ}

def slopeDelay (α r x : ℝ) := D₀ α (shifted r x)/(1+x)

def smallSlope (α : ℝ) : Prop :=
  ∀ t, 0 ≤ t → v t*(H₀ α t^2-3/8)+2*(t*v t)^2*H₀ α t^3 ≤ 64/100

theorem Params.derivativeCap (ha : Params α) (ok : accepted makeTable = true) :
    smallSlope α := (smallCorrect ok ha.regular).1

theorem shiftedDeriv (r : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (shifted r) (-(1/(1+x))) x := (logDeriv hx).const_sub r

theorem Params.slopeEffect (ha : Params α) (hs : smallSlope α)
    (hx : 0 ≤ x) (hr : 0 ≤ shifted r x) :
    ∃ d, HasDerivAt (slopeDelay α r) d x ∧ -(64/100) ≤ d := by
  have hi := (ha.dDeriv hr).comp x (shiftedDeriv r hx)
  have hh : 0 < 1+x := by positivity
  have hd := hi.div ((hasDerivAt_id' x).const_add 1) hh.ne'
  refine ⟨_,hd,?_⟩
  rw [Function.comp_apply]
  have he : -(1/(1+x))*(1+x) = -1 := by field_simp
  rw [mul_assoc _ (-(1/(1+x))) (1+x),he]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hs _ hr,hx,sq_nonneg x]

theorem Params.delay (ha : Params α) (hs : smallSlope α) (hh : 0 < h)
    (hc : h ≤ r) (hx : 0 ≤ x) (hu : x ≤ h/2) :
    D₀ α r ≤ slopeDelay α r x+(64/100)*x := by
  have h₀ : D₀ α r = slopeDelay α r 0+(64/100)*0 := by simp [slopeDelay,shifted]
  refine h₀.le.trans ?_
  apply intervalRise (f:=fun t => slopeDelay α r t+(64/100)*t) hx
  intro t ht
  have hn := shiftNN hh hc ht.1 ((ht.2.trans hu).trans (shortLength α hh.le))
  obtain ⟨d,hd,hd'⟩ := ha.slopeEffect hs ht.1 hn
  exact ⟨_,hd.add ((hasDerivAt_id' t).const_mul (64/100)),by linarith only [hd']⟩

theorem Params.drop (ha : Params α) (hs : smallSlope α) (hh : 0 < h) (hc : h ≤ r) :
    h*D₀ α r/2-(8/100)*h^2 ≤ M α r-M α (shifted r (len α h)) := by
  let q := fun t => M α r-M α (shifted r t)-t*D₀ α r+(32/100)*t^2
  have h₀ : q 0 = 0 := by simp [q,shifted]
  have h₁ : 0 ≤ q (h/2) := by
    apply h₀.ge.trans
    apply intervalRise (by positivity : 0 ≤ h/2)
    intro t ht
    have hn := shiftNN hh hc ht.1 (ht.2.trans (shortLength α hh.le))
    have hi := hasDerivAt_id' t
    have hd := ((ha.mDeriv hn).comp t (shiftedDeriv r ht.1)).const_sub (M α r)
    refine ⟨_,(hd.sub (hi.mul_const (D₀ α r))).add ((hi.pow 2).const_mul (32/100)),?_⟩
    have he := ha.delay hs hh hc ht.1 ht.2
    rw [slopeDelay,div_eq_mul_one_div] at he
    norm_num at he ⊢
    linarith only [he]
  have hl := shortLength α hh.le
  have hl' := show 0 ≤ len α h from le_trans (by positivity) hl
  have ht := shiftNN hh hc hl' le_rfl
  have h₂ : shifted r (len α h) ≤ shifted r (h/2) :=
    sub_le_sub le_rfl (log_le_log (by positivity) (add_le_add le_rfl hl))
  unfold q at h₁
  linarith only [h₁,ha.mono _ _ ht h₂]

theorem Params.inputs (ha : Params α) (ok : accepted makeTable = true)
    {s : State ℝ} (hs : Reach (model α) s) : SmallInputs (model α) log s := by
  obtain ⟨h₁,h₂⟩ := lengthBounds α (av α) hs.hh.le
  refine ⟨h₁,h₂,?_⟩
  rw [ha.stable hs.hh hs.cap]
  have hd : D (model α) s = D₀ α s.r := by
    unfold D D₀ Large.slope
    change s.r*v s.r*(s.head (model α)*s.head (model α)-3/8) = _
    rw [headEq,pow_two]
    rfl
  rw [hd]
  exact ha.drop (ha.derivativeCap ok) hs.hh hs.cap

end Cert.RealBridge
end

/-! ## Crossing -/
noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

variable {α d b f x y : ℝ}

/-- A family that includes both one-sided integral bounds. -/
def descending (α d b f x : ℝ) := Large.slope (model α) (d+b*x)*f*(1-x)
def tent (α d b f x : ℝ) := min (3/8*x) (descending α d b f x)
def switched (α d b f : ℝ) := sw (model α) (testU (model α) d b f) f

structure Window (d b f : ℝ) : Prop where
  hd : 0 ≤ d
  hb : 0 ≤ b
  hu : d+b ≤ 1
  hf : 0 ≤ f

theorem Window.unit (hw : Window d b f) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ d+b*x ∧ d+b*x ≤ 1 := segmentUnit hw.hd hw.hb hw.hu hx

theorem Params.headDeriv (h : Params α) {u : ℝ} (hu : u ≤ 1) :
    HasDerivAt (H (model α)) (H (model α) u^2) u := by
  have hi := (hasDerivAt_id' u).const_sub (1+α)
  have ha : 0 < 1+α-u := by linarith only [h.lo,hu]
  have hd := (hasDerivAt_const u (1:ℝ)).div hi ha.ne'
  convert hd using 1 <;> try rfl
  change (1/(1+α-u))^2 = _
  field_simp
  ring

theorem Params.costDeriv (h : Params α) {u : ℝ} (hu : u ≤ 1) :
    HasDerivAt (Large.slope (model α)) (2*H (model α) u^3) u := by
  have hi := h.headDeriv hu
  have hd := (hi.mul hi).sub_const (3/8)
  rw [show H (model α) u^2*H (model α) u+H (model α) u*H (model α) u^2 =
      2*H (model α) u^3 by ring] at hd
  exact hd

theorem Params.branchDeriv (ha : Params α) (hw : Window d b f) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (descending α d b f) ((2*H (model α) (d+b*x)^3*b)*f*(1-x) -
    Large.slope (model α) (d+b*x)*f) x := by
  have hi := hasDerivAt_id' x
  have h := (ha.costDeriv (hw.unit hx).2).comp x ((hi.const_mul b).const_add d)
  have hd := (h.mul_const f).mul (hi.const_sub 1)
  convert hd using 1 <;> try rfl
  simp only [Function.comp_apply]
  ring

theorem Params.branchContinuity (ha : Params α) (hw : Window d b f) :
    ContinuousOn (descending α d b f) (Icc 0 1) :=
  fun _ ht => (ha.branchDeriv hw ht).continuousAt.continuousWithinAt

theorem Params.rateDown (ha : Params α) (hw : Window d b f)
    (hx : 0 < x) (hm : x ≤ y) (hy : y ≤ 1) :
    descending α d b f y/y ≤ descending α d b f x/x := by
  apply neg_le_neg_iff.mp
  apply intervalRise (f:=fun t => -(descending α d b f t/t)) hm
  intro t ht
  have hn := hx.trans_le ht.1
  have hh : t ∈ Icc (0:ℝ) 1 := ⟨hn.le,ht.2.trans hy⟩
  have hd := ((ha.branchDeriv hw hh).div (hasDerivAt_id' t) hn.ne').neg
  refine ⟨_,hd,neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg t))⟩
  have hl := switchSign ha.regular hw.hd hw.hb hw.hu hh
  have he : 2*H (model α) (d+b*t)^3*b*t*(1-t) ≤ Large.slope (model α) (d+b*t) := by
    have hden := Hpos ha.regular (hw.unit hh).2
    have h₀ : 0 < 1+(model α).a-(d+b*t) := by linarith only [hden]
    unfold Large.slope H
    field_simp
    linarith only [hl]
  unfold descending
  linarith only [mul_le_mul_of_nonneg_right he hw.hf]

theorem Params.cross (ha : Params α) (hw : Window d b f) :
    ∃ q ∈ Icc (0:ℝ) 1, q = sw (model α) (d+b*q) f ∧
      (∀ t ∈ Icc (0:ℝ) q, tent α d b f t = 3/8*t) ∧
      (∀ t ∈ Icc q (1:ℝ), tent α d b f t = descending α d b f t) := by
  have hs := ha.branchContinuity hw
  have hc : ContinuousOn (fun t => descending α d b f t-3/8*t) (Icc 0 1) :=
    hs.sub (continuousOn_const.mul continuousOn_id)
  have h₀ : 0 ≤ descending α d b f 0 := by
    simp only [descending,mul_zero,add_zero,sub_zero,mul_one]
    exact mul_nonneg (slopePos ha.regular hw.hd (by linarith only [hw.hu,hw.hb])).le hw.hf
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc' zero_le_one hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨by norm_num [descending],by simpa using h₀⟩)
  have eq : descending α d b f q = 3/8*q := sub_eq_zero.mp he
  have hs' := (hw.unit hq)
  have hk := slopePos ha.regular hs'.1 hs'.2
  have hne : 0 < 1+weight (model α) (d+b*q) f :=
    add_pos_of_pos_of_nonneg zero_lt_one (weightNN ha.regular hs'.1 hs'.2 hw.hf)
  refine ⟨q,hq,?_,?_,?_⟩
  · apply (eq_div_iff hne.ne').mpr
    unfold weight
    unfold descending at eq
    linarith only [eq]
  · intro t ht
    apply min_eq_left
    rcases ht.1.eq_or_lt with hz|hz
    · subst t; simpa using h₀
    have hg := ha.rateDown hw hz ht.2 hq.2
    rw [eq,mul_div_cancel_right₀ _ (hz.trans_le ht.2).ne'] at hg
    exact (le_div_iff₀ hz).mp hg
  · intro t ht
    apply min_eq_right
    rcases hq.1.eq_or_lt with hz|hz
    · subst q
      unfold descending at eq
      have hf : f = 0 := by
        have hk₀ : 0 < Large.slope (model α) d := by simpa using hk
        simpa [hk₀.ne'] using eq
      simp only [descending,hf,mul_zero,zero_mul]
      exact mul_nonneg (by norm_num) ht.1
    have hg := ha.rateDown hw hz ht.1 ht.2
    rw [eq,mul_div_cancel_right₀ _ hz.ne'] at hg
    exact (div_le_iff₀ (hz.trans_le ht.1)).mp hg

end Cert.RealBridge
end

/-! ## TentBound -/
noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

open MeasureTheory intervalIntegral

variable {α d b f q : ℝ}

theorem Params.tentCont (ha : Params α) (hw : Window d b f) :
    ContinuousOn (tent α d b f) (Icc 0 1) :=
  (continuousOn_const.mul continuousOn_id).inf (ha.branchContinuity hw)

theorem Params.tentInt (ha : Params α) (hw : Window d b f) {x y : ℝ}
    (hx : 0 ≤ x) (hy : y ≤ 1) (hm : x ≤ y) :
    IntervalIntegrable (tent α d b f) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hm]
  exact (ha.tentCont hw).mono (Icc_subset_Icc hx hy)

def meanT (q : ℝ) := (1+2*q)*(1/3)

def tangent (m c q t : ℝ) := (m+c*(t-meanT q))*(1-t)

theorem tangentInt (m c q : ℝ) :
    (∫ t in q..1, tangent m c q t) = m*(1-q)^2/2 := by
  let z := meanT q
  let w := fun t : ℝ => m*(t-t^2/2)+c*((1+z)*(t^2/2)-t^3/3-z*t)
  have h : ∀ t : ℝ, HasDerivAt w (tangent m c q t) t := by
    intro t
    have hi := hasDerivAt_id' t
    have h₂ := (hi.pow 2).div_const 2
    have h₃ := (hi.pow 3).div_const 3
    have hd := ((hi.sub h₂).const_mul m).add
      ((((h₂.const_mul (1+z)).sub h₃).sub (hi.const_mul z)).const_mul c)
    unfold w
    convert hd using 1 <;> try rfl
    unfold tangent z
    norm_num
    ring
  have ht : Continuous (tangent m c q) := by unfold tangent;fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => h t) (ht.intervalIntegrable q 1)]
  unfold w z meanT
  ring

theorem Params.descendInt (ha : Params α) (hw : Window d b f) (hq : q ∈ Icc (0:ℝ) 1) :
    Large.slope (model α) (d+b*meanT q)*f*(1-q)^2/2 ≤ ∫ t in q..1, descending α d b f t := by
  have hq' : meanT q ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold meanT; linarith only [hq.1],by unfold meanT; linarith only [hq.2]⟩
  let c := 2*H (model α) (d+b*meanT q)^3*b*f
  rw [← tangentInt _ c q]
  have hi : Continuous (tangent (Large.slope (model α) (d+b*meanT q)*f) c q) :=
    by unfold tangent;fun_prop
  have hh : ContinuousOn (descending α d b f) (uIcc q 1) := by
    rw [uIcc_of_le hq.2]
    exact (ha.branchContinuity hw).mono (Icc_subset_Icc hq.1 le_rfl)
  apply intervalIntegral.integral_mono_on hq.2 (hi.intervalIntegrable _ _) hh.intervalIntegrable
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hq.1.trans ht.1,ht.2⟩
  have hk := tangentH ha.regular (hw.unit ht').2 (hw.unit hq').2
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ht.2)
  unfold c
  linarith only [mul_le_mul_of_nonneg_right hk hw.hf]

theorem Params.switchInt (ha : Params α) (hw : Window d b f) :
    ((3/8)/2)*switched α d b f ≤ ∫ t in (0:ℝ)..1, tent α d b f t := by
  obtain ⟨q,hq,he,hl,hu⟩ := ha.cross hw
  rw [← integral_add_adjacent_intervals (ha.tentInt hw le_rfl hq.2 hq.1)
    (ha.tentInt hw hq.1 le_rfl hq.2)]
  have h₁ : (∫ t in (0:ℝ)..q, tent α d b f t) = (3/8)*(q^2/2) := by
    have hd : EqOn (tent α d b f) (fun t => 3/8*t) (uIcc 0 q) := by
      rw [uIcc_of_le hq.1];exact hl
    rw [intervalIntegral.integral_congr hd,intervalIntegral.integral_const_mul,integral_id]
    ring
  have h₂ : (∫ t in q..1, tent α d b f t) = (∫ t in q..1, descending α d b f t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hq.2];exact hu
  rw [h₁,h₂]
  have hi := iterBelow ha.regular hw.hd hw.hb hw.hu hw.hf hq he
  have hU := (argumentUnit ha.regular hw.hd hw.hb hw.hu hw.hf).2
  have hm := segmentUnit hw.hd hw.hb hw.hu (u:=meanT q)
    ⟨by unfold meanT;linarith only [hq.1],by unfold meanT;linarith only [hq.2]⟩
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (slopeRise ha.regular hU.1 hi hm.2) hw.hf)
    (sq_nonneg (1-q))
  have h₄ := switchMinimum (mul_nonneg (slopePos ha.regular hU.1 hU.2).le hw.hf) q
  have h₅ := ha.descendInt hw hq
  unfold switched sw weight
  unfold meanT at h₅
  linarith only [h₃,h₄,h₅]

end Cert.RealBridge
end

/-! ## GapCurve -/
noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

open MeasureTheory intervalIntegral

def lossGap (α d : ℝ) (W : ℝ → ℝ) (u : ℝ) :=
  let p := Large.slope (model α) u
  p*max 0 (d-W u)+3/8*max 0 (d-u) -
    max 0 (p*(d-W u)+3/8*(d-u))

variable {α d u : ℝ} {W : ℝ → ℝ} {g : ℝ → ℝ}

theorem Params.gapNN (ha : Params α) (d : ℝ) (W : ℝ → ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ lossGap α d W u := by
  have hp := (slopePos ha.regular hu.1 hu.2).le
  apply sub_nonneg.mpr
  apply max_le
  · exact add_nonneg (mul_nonneg hp (le_max_left _ _)) (mul_nonneg (by norm_num) (le_max_left _ _))
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

theorem Params.gapCont (ha : Params α) (d : ℝ) (hW : ContinuousOn W (Icc 0 1)) :
    ContinuousOn (lossGap α d W) (Icc 0 1) := by
  have hs : ContinuousOn (Large.slope (model α)) (Icc 0 1) :=
    fun _ ht => (ha.costDeriv ht.2).continuousAt.continuousWithinAt
  have h₁ : ContinuousOn (fun u => d-W u) (Icc 0 1) := continuousOn_const.sub hW
  have h₂ : ContinuousOn (fun u : ℝ => d-u) (Icc 0 1) := continuousOn_const.sub continuousOn_id
  exact ((hs.mul (continuousOn_const.sup h₁)).add
    (continuousOn_const.mul (continuousOn_const.sup h₂))).sub
      (continuousOn_const.sup ((hs.mul h₁).add (continuousOn_const.mul h₂)))

theorem Params.gapPay (ha : Params α) (hu : u ∈ Icc (0:ℝ) 1) {c : ℝ}
    (h : c ≤ Large.slope (model α) u*(d-W u)) (k : c ≤ (3/8)*(u-d)) :
    c ≤ lossGap α d W u := by
  have hp := (slopePos ha.regular hu.1 hu.2).le
  have h₁ := mul_le_mul_of_nonneg_left (le_max_right 0 (d-W u)) hp
  have h₂ := le_max_left 0 (d-u)
  apply le_sub_iff_add_le.mpr
  rw [add_comm,← le_sub_iff_add_le]
  exact max_le (by linarith only [h,h₁,h₂]) (by linarith only [k,h₁,h₂])

theorem Params.gapCollect (ha : Params α) (hu : u ∈ Icc (0:ℝ) 1) {c : ℝ}
    (h : c ≤ Large.slope (model α) u*(W u-d)) (k : c ≤ (3/8)*(d-u)) :
    c ≤ lossGap α d W u := by
  have hp := (slopePos ha.regular hu.1 hu.2).le
  have h₁ := mul_nonneg hp (le_max_left 0 (d-W u))
  have h₂ := le_max_right 0 (d-u)
  apply le_sub_iff_add_le.mpr
  rw [add_comm,← le_sub_iff_add_le]
  exact max_le (by linarith only [k,h₁,h₂]) (by linarith only [h,h₁,h₂])

theorem gapSlice {l r : ℝ} (hs : ContinuousOn g (Icc 0 1)) (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g t)
    (hl : 0 ≤ l) (hm : l ≤ r) (hu : r ≤ 1) :
    (∫ t in l..r, g t) ≤ ∫ t in (0:ℝ)..1, g t := by
  apply integral_mono_interval hl hm hu
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hp t ⟨ht.1.le,ht.2⟩
  · exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])

theorem linearSlice (g : ℝ → ℝ) {l a : ℝ} (ha : a ≠ 0) :
    (∫ t in l..(l+a), g t) = a*(∫ t in (0:ℝ)..1, g (l+a*t)) := by
  rw [integral_comp_add_mul g ha l,smul_eq_mul,mul_zero,add_zero,mul_one,
    mul_inv_cancel_left₀ ha]

theorem reverseSlice (g : ℝ → ℝ) {l a : ℝ} (ha : a ≠ 0) :
    (∫ t in (l-a)..l, g t) = a*(∫ t in (0:ℝ)..1, g (l-a*t)) := by
  have h := linearSlice g (l:=l) (neg_ne_zero.mpr ha)
  simp only [neg_mul,← sub_eq_add_neg] at h
  rw [integral_symm,h,neg_neg]

theorem Params.payWindow (ha : Params α)
    {b f j k : ℝ} (hw : Window d b f) (hk : 0 < k)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, k*tent α d b f t ≤ g t)
    (hc : ContinuousOn g (Icc 0 1))
    (hi : k*(∫ t in (0:ℝ)..1, g t) ≤ ∫ t in (0:ℝ)..1, lossGap α j W t) :
    ((3/8)/2)*(k*k*switched α d b f) ≤ ∫ t in (0:ℝ)..1, lossGap α j W t := by
  have h₀ := intervalIntegral.integral_mono_on zero_le_one
    ((ha.tentInt hw le_rfl le_rfl zero_le_one).const_mul k)
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])) hs
  rw [intervalIntegral.integral_const_mul] at h₀
  have h₁ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (ha.switchInt hw) hk.le).trans h₀) hk.le
  linarith only [h₁,hi]

end Cert.RealBridge
end

/-! ## WindowProof -/
noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

open MeasureTheory intervalIntegral

variable {α d b f j : ℝ} {W : ℝ → ℝ}

theorem Params.leftWindow (ha : Params α) (hw : Window d b f) (hb : 0 < b)
    (hc : ContinuousOn W (Icc 0 1))
    (hs : ∀ u ∈ Icc d (d+b), f*(d+b-u) ≤ d-W u) :
    ((3/8)/2)*(b*b*switched α d b f) ≤ ∫ t in (0:ℝ)..1, lossGap α d W t := by
  have hi := ha.gapCont d hc
  have hm : MapsTo (fun t => d+b*t) (Icc (0:ℝ) 1) (Icc 0 1) := fun _ ht => hw.unit ht
  have ht : ContinuousOn (fun t => lossGap α d W (d+b*t)) (Icc 0 1) :=
    hi.comp (by fun_prop : ContinuousOn (fun t : ℝ => d+b*t) (Icc 0 1)) hm
  apply ha.payWindow hw hb _ ht
  · rw [← linearSlice _ hb.ne']
    exact gapSlice hi (fun _ hu => ha.gapNN d W hu) hw.hd (le_add_of_nonneg_right hb.le) hw.hu
  intro t hh
  apply ha.gapPay (hw.unit hh)
  · have hh' : d+b*t ∈ Icc d (d+b) := ⟨le_add_of_nonneg_right (mul_nonneg hb.le hh.1),
      add_le_add le_rfl (mul_le_of_le_one_right hb.le hh.2)⟩
    have hp := (slopePos ha.regular (hw.unit hh).1 (hw.unit hh).2).le
    have he := mul_le_mul_of_nonneg_left (hs _ hh') hp
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le).trans
    unfold descending
    linarith only [he]
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le).trans
    exact le_of_eq (by ring)

theorem Params.rightWindow (ha : Params α) (hw : Window d 0 f) (hb : 0 < b)
    (hu : d+b ≤ 1) (hj : d+b ≤ j)
    (hc : ContinuousOn W (Icc 0 1))
    (hs : ∀ u ∈ Icc d (d+b), f*(u-d) ≤ W u-j) :
    ((3/8)/2)*(b*b*sw (model α) d f) ≤ ∫ t in (0:ℝ)..1, lossGap α j W t := by
  have hi := ha.gapCont j hc
  have h₁ : MapsTo (fun t => (d+b)-b*t) (Icc (0:ℝ) 1) (Icc d (d+b)) := by
    intro t ht
    exact ⟨by linarith only [mul_le_of_le_one_right hb.le ht.2],
      sub_le_self _ (mul_nonneg hb.le ht.1)⟩
  have hm : MapsTo (fun t => (d+b)-b*t) (Icc (0:ℝ) 1) (Icc 0 1) :=
    fun _ ht => Icc_subset_Icc hw.hd hu (h₁ ht)
  have ht : ContinuousOn (fun t => lossGap α j W ((d+b)-b*t)) (Icc 0 1) :=
    hi.comp (by fun_prop : ContinuousOn (fun t : ℝ => (d+b)-b*t) (Icc 0 1)) hm
  rw [show sw (model α) d f = switched α d 0 f by simp [switched,testU]]
  apply ha.payWindow hw hb _ ht
  · rw [← reverseSlice _ hb.ne',add_sub_cancel_right]
    exact gapSlice hi (fun _ ht' => ha.gapNN j W ht') hw.hd (le_add_of_nonneg_right hb.le) hu
  intro t hh
  apply ha.gapCollect (hm hh)
  · have hh' := h₁ hh
    have hu' := hm hh
    have hp := (slopePos ha.regular hw.hd (by linarith only [hu,hb])).le
    have he := mul_le_mul_of_nonneg_left (hs _ hh') hp
    have hw' := mul_nonneg hw.hf (sub_nonneg.mpr hh'.1)
    have hg := hw'.trans (hs _ hh')
    have hi' := mul_le_mul_of_nonneg_right (slopeRise ha.regular hw.hd hh'.1 hu'.2) hg
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le).trans
    simp only [descending,zero_mul,add_zero]
    linarith only [he,hi']
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le).trans
    linarith only [hj]

end Cert.RealBridge
end

/-! ## Savings -/
noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

open MeasureTheory intervalIntegral

def actualGap (α d : ℝ) (W : ℝ → ℝ) := ∫ t in (0:ℝ)..1, lossGap α d W t

def lowSlope (p : Clock ℝ) (s : State ℝ) := s.d p*(1/(s.R*(1-s.z p)))
def highSlope (p : Clock ℝ) (s : State ℝ) := s.w p*(1/((1+s.r)*p.v s.r))

/-- At the chosen state, W is the normalised area as a function of u=F(r). -/
structure SideBounds (p : Clock ℝ) (s : State ℝ) (W : ℝ → ℝ) : Prop where
  cont : ContinuousOn W (Icc 0 1)
  left : s.d p < F p s.R → ∀ u ∈ Icc (s.d p) (F p s.R),
    lowSlope p s*(F p s.R-u) ≤ s.d p-W u
  right : F p s.r < min 1 (s.d p) → ∀ u ∈ Icc (F p s.r) (min 1 (s.d p)),
    highSlope p s*(u-F p s.r) ≤ W u-s.d p

variable {α : ℝ} {s : State ℝ} {W : ℝ → ℝ}

theorem Params.gapPos (ha : Params α) (d : ℝ) (W : ℝ → ℝ) : 0 ≤ actualGap α d W :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ ht => ha.gapNN d W ht)

theorem Params.gapSaving (ha : Params α) (hs : Reach (model α) s)
    (hc : SideBounds (model α) s W) :
    Saving (model α) s (actualGap α (s.d (model α)) W) := by
  let p := model α
  have hp := ha.smooth
  have hr := hs.rank hp
  have hrn : 0 ≤ s.R := sub_nonneg.mpr hs.cap
  refine ⟨ha.gapPos _ _,?_,?_⟩
  · intro h
    have h₀ : 0 ≤ lowSlope p s := mul_nonneg hs.dn (div_nonneg zero_le_one
      (mul_nonneg hrn (sub_nonneg.mpr (vLe ha.regular hrn))))
    have h₁ : Window (s.d p) (F p s.R-s.d p) (lowSlope p s) :=
      ⟨hs.dn,sub_nonneg.mpr h.le,by rw [add_sub_cancel];exact (F_unit hp hrn).2,h₀⟩
    apply ha.leftWindow h₁ (sub_pos.mpr h) hc.cont
    rw [add_sub_cancel]
    exact hc.left h
  · intro h
    have h₀ : 0 ≤ highSlope p s := mul_nonneg hr.wp.le (div_nonneg zero_le_one
      (mul_nonneg (add_nonneg zero_le_one hs.rp.le) hr.vp.le))
    obtain ⟨hl,hu⟩ := F_unit hp hs.rp.le
    have h₁ : Window (F p s.r) 0 (highSlope p s) := ⟨hl,le_rfl,by rwa [add_zero],h₀⟩
    have he : shrink (rightWeight (model α) s) = sw p (F p s.r) (highSlope p s) := by
      unfold sw weight rightWeight highSlope p
      rw [mul_assoc (Large.slope _ _) (s.w _) _]
    rw [rightSaving,he]
    apply ha.rightWindow h₁ (sub_pos.mpr h) _ _ hc.cont
    · rw [add_sub_cancel];exact hc.right h
    · rw [add_sub_cancel];exact min_le_left _ _
    · rw [add_sub_cancel];exact min_le_right _ _

end Cert.RealBridge
end

/-! ## PathRules -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

variable {f : ℝ → ℝ} {a b c : ℝ}

theorem rise (hc : ContinuousOn f (Icc a b)) (hab : a ≤ b)
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  rcases hab.eq_or_lt with h|h
  · exact (congrArg f h).le
  have hd' : DifferentiableOn ℝ f (Ioo a b) := by
    intro x hx
    obtain ⟨_,h₁,_⟩ := hd x hx
    exact h₁.differentiableAt.differentiableWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope f h hc hd'
  obtain ⟨d,h₁,h₂⟩ := hd x hx
  rw [h₁.deriv] at he
  have hm := (le_div_iff₀ (sub_pos.mpr h)).mp (h₂.trans_eq he)
  linarith only [hm]

theorem exceptRise (k : List ℝ) (hc : ContinuousOn f (Icc a b)) (hab : a ≤ b)
    (hd : ∀ x ∈ Ioo a b, x ∉ k → ∃ d, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b := by
  induction k generalizing a b with
  | nil => exact rise hc hab (fun x hx => hd x hx (by simp))
  | cons t k ih =>
    by_cases h : t ∈ Ioo a b
    · apply le_trans (b:=f t)
      · exact ih (hc.mono (Icc_subset_Icc le_rfl h.2.le)) h.1.le
          (fun x hx hk => hd x ⟨hx.1,hx.2.trans h.2⟩ (by simp [hx.2.ne,hk]))
      · exact ih (hc.mono (Icc_subset_Icc h.1.le le_rfl)) h.2.le
          (fun x hx hk => hd x ⟨h.1.trans hx.1,hx.2⟩ (by simp [hx.1.ne',hk]))
    · refine ih hc hab ?_
      intro x hx hk
      have ht : x ≠ t := fun he => h (he ▸ hx)
      exact hd x hx (by simp [ht,hk])

theorem nonneg (hc : ContinuousOn f (Ici 0)) (h₀ : 0 ≤ f 0)
    (hd : ∀ x, 0 < x → ∃ d, HasDerivAt f d x ∧ 0 ≤ d) (hx : 0 ≤ a) : 0 ≤ f a :=
  h₀.trans (rise (hc.mono (fun _ h => h.1)) hx (fun _ ht => hd _ ht.1))

theorem strictIncrease (hc : ContinuousOn f (Ici 0))
    (hd : ∀ x, 0 < x → ∃ d, HasDerivAt f d x ∧ 0 < d) :
    StrictMonoOn f (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) hc
  rw [interior_Ici]
  intro x hx
  obtain ⟨d,h₁,h₂⟩ := hd x hx
  rwa [h₁.deriv]

theorem capLimit (hf : Increasing f) (hl : Tendsto f atTop (𝓝 b))
    (ha : 0 ≤ a) : f a ≤ b :=
  ge_of_tendsto hl (eventually_atTop.2 ⟨a,fun y hy => hf a y ha hy⟩)

theorem capStrict (hf : StrictMonoOn f (Ici 0)) (hl : Tendsto f atTop (𝓝 b))
    (ha : 0 ≤ a) : f a < b := by
  have ho : a < a+1 := by linarith
  have he : 0 ≤ a+1 := ha.trans ho.le
  exact (hf ha he ho).trans_le (capLimit
    (fun _ _ hx hxy => hf.monotoneOn hx (hx.trans hxy) hxy) hl he)

theorem wholePrimitive (h : Continuous f) (a : ℝ) :
    HasDerivAt (fun u => ∫ t in (0:ℝ)..u, f t) (f a) a :=
  integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem vDerivOf {d : ℝ} (h : HasDerivAt f d a) :
    HasDerivAt (fun t => v (f t)) (-v (f a)*d) a := (vDeriv _).comp _ h

theorem vLimit : Tendsto v atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero

theorem rvLimit : Tendsto (fun t => t*v t) atTop (𝓝 0) := by
  simpa only [v,pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1

theorem vSquare (x : ℝ) : v (2*x) = v x^2 := by rw [two_mul,vpAdd,pow_two]

theorem v₂deriv (x : ℝ) : HasDerivAt (fun t => v t^2) (-2*v x^2) x := by
  have h := (vDeriv x).pow 2
  convert h using 1 <;> try rfl
  norm_num
  ring

end Cert.Path
end

/-! ## Profile -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

/-- A smooth single-offer rank profile. Values at negative arguments are
    arbitrary smooth extensions and do not enter the bound. -/
structure Profile where
  h : ℝ → ℝ
  l : ℝ → ℝ
  start : h 0 = 0
  dh : ∀ t, HasDerivAt h (l t) t
  cl : Continuous l
  lp : ∀ t, 0 ≤ t → 0 < l t
  lu : ∀ t, 0 ≤ t → l t < 1
  toTop : Tendsto h atTop atTop
  otherTop : Tendsto (fun t => t-h t) atTop atTop

namespace Profile

variable (p : Profile) {r s t : ℝ}

def R (p : Profile) (t : ℝ) := t-p.h t
def z (p : Profile) (t : ℝ) := v (p.R t)
def prob (p : Profile) (t : ℝ) := 1-v (p.h t)

theorem dR (t : ℝ) : HasDerivAt p.R (1-p.l t) t :=
  (hasDerivAt_id' t).sub (p.dh t)

def other (p : Profile) : Profile where
  h := p.R
  l t := 1-p.l t
  start := by simp [R,p.start]
  dh := p.dR
  cl := continuous_const.sub p.cl
  lp t ht := sub_pos.mpr (p.lu t ht)
  lu t ht := sub_lt_self _ (p.lp t ht)
  toTop := p.otherTop
  otherTop := by simpa only [R,sub_sub_cancel] using p.toTop

theorem ch : Continuous p.h := continuous_iff_continuousAt.mpr (fun t => (p.dh t).continuousAt)
theorem cR : Continuous p.R := p.other.ch
theorem cz : Continuous p.z := vc.comp p.cR
theorem cp : Continuous p.prob := continuous_const.sub (vc.comp p.ch)

theorem dz (t : ℝ) : HasDerivAt p.z (-p.z t*(1-p.l t)) t := vDerivOf (p.dR t)
theorem dp (t : ℝ) : HasDerivAt p.prob (v (p.h t)*p.l t) t := by
  unfold prob
  simpa only [neg_mul,neg_neg] using (vDerivOf (p.dh t)).const_sub 1

theorem hStrict : StrictMonoOn p.h (Ici 0) :=
  strictIncrease p.ch.continuousOn fun x hx => ⟨_,p.dh x,p.lp x hx.le⟩
theorem RStrict : StrictMonoOn p.R (Ici 0) := p.other.hStrict
theorem h0 (hr : 0 ≤ r) : 0 ≤ p.h r :=
  p.start.ge.trans (p.hStrict.monotoneOn self_mem_Ici hr hr)
theorem hp (hr : 0 < r) : 0 < p.h r :=
  p.start.ge.trans_lt (p.hStrict self_mem_Ici hr.le hr)
theorem R0 (hr : 0 ≤ r) : 0 ≤ p.R r := p.other.h0 hr
theorem Rp (hr : 0 < r) : 0 < p.R r := p.other.hp hr
theorem cap (hr : 0 ≤ r) : p.h r ≤ r := sub_nonneg.mp (p.R0 hr)
theorem rcap (hr : 0 ≤ r) : p.R r ≤ r := sub_le_self _ (p.h0 hr)
theorem z0 : p.z 0 = 1 := by rw [z,R,p.start,sub_zero,v0]
theorem zp (r : ℝ) : 0 < p.z r := vp _
theorem ze (hr : 0 ≤ r) : p.z r ≤ 1 := (vDown (p.R0 hr)).trans_eq v0
theorem zlt (hr : 0 < r) : p.z r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (p.Rp hr))
theorem pp (hr : 0 < r) : 0 < p.prob r :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (p.hp hr)))
theorem p0 (hr : 0 ≤ r) : 0 ≤ p.prob r := sub_nonneg.mpr ((vDown (p.h0 hr)).trans_eq v0)

theorem identity (t : ℝ) : p.z t*v (p.h t) = v t := by
  rw [z,← vpAdd,R,sub_add_cancel]

theorem zv (hr : 0 ≤ r) : v r ≤ p.z r := vDown (p.rcap hr)
theorem zGreater (hr : 0 < r) : v r < p.z r :=
  exp_lt_exp.mpr (neg_lt_neg (sub_lt_self r (p.hp hr)))

theorem zLimit : Tendsto p.z atTop (𝓝 0) := vLimit.comp p.otherTop
theorem vHlimit : Tendsto (fun t => v (p.h t)) atTop (𝓝 0) := vLimit.comp p.toTop
theorem probLimit : Tendsto p.prob atTop (𝓝 1) := by
  unfold prob
  simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub p.vHlimit

theorem vhLimit : Tendsto (fun t => v t*p.h t) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rvLimit
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact mul_nonneg (vp _).le (p.h0 ht)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (mul_le_mul_of_nonneg_left (p.cap ht) (vp t).le).trans_eq (mul_comm _ _)

end Profile

end Cert.Path
end

/-! ## MomentsDef -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def m (p : Profile) (r : ℝ) := ∫ t in 0..r, v t*p.l t
def m₂ (p : Profile) (r : ℝ) := ∫ t in 0..r, 2*v t^2*p.l t
def μ (p : Profile) := ∫ t in Ioi 0, v t*p.l t
def a (p : Profile) := ∫ t in Ioi 0, 2*v t^2*p.l t
def G (p : Profile) (r : ℝ) := p.m r - v r*p.h r
def b (p : Profile) (r : ℝ) := p.m r + v r-p.z r

theorem cm' : Continuous (fun t => v t*p.l t) := vc.mul p.cl
theorem cm₂' : Continuous (fun t => 2*v t^2*p.l t) :=
  (continuous_const.mul (vc.pow 2)).mul p.cl

theorem dm (r : ℝ) : HasDerivAt p.m (v r*p.l r) r := wholePrimitive p.cm' r
theorem dm₂ (r : ℝ) : HasDerivAt p.m₂ (2*v r^2*p.l r) r := wholePrimitive p.cm₂' r
theorem cm : Continuous p.m := continuous_iff_continuousAt.mpr fun t => (p.dm t).continuousAt
theorem cm₂ : Continuous p.m₂ := continuous_iff_continuousAt.mpr fun t => (p.dm₂ t).continuousAt
theorem cG : Continuous p.G := p.cm.sub (vc.mul p.ch)
theorem cb : Continuous p.b := (p.cm.add vc).sub p.cz

theorem m0 : p.m 0 = 0 := by simp [m]
theorem m₂0 : p.m₂ 0 = 0 := by simp [m₂]
theorem G0 : p.G 0 = 0 := by simp [G,p.m0,p.start]
theorem b0 : p.b 0 = 0 := by simp [b,p.m0,v0,p.z0]

theorem mLimit : Tendsto p.m atTop (𝓝 p.μ) := by
  apply intervalIntegral_tendsto_integral_Ioi 0 _ tendsto_id
  apply (vInt 0).mono' p.cm'.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have hv := vp t
  have hl := p.lp t (mem_Ioi.mp ht).le
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos hv hl)]
  exact mul_le_of_le_one_right hv.le (p.lu t (mem_Ioi.mp ht).le).le

theorem aLimit : Tendsto p.m₂ atTop (𝓝 p.a) := by
  apply intervalIntegral_tendsto_integral_Ioi 0 _ tendsto_id
  apply ((vInt 0).const_mul 2).mono' p.cm₂'.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have hv := vp t
  have ht₀ := (mem_Ioi.mp ht).le
  have hl := p.lp t ht₀
  rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (p.lu t ht₀).le).trans
    (mul_le_mul_of_nonneg_left (by rw [sq];exact mul_le_of_le_one_right hv.le ((vDown ht₀).trans_eq v0)) (by norm_num))

theorem Gderiv (r : ℝ) : HasDerivAt p.G (v r*p.h r) r := by
  convert (p.dm r).sub ((vDeriv r).mul (p.dh r)) using 1 <;> try rfl
  ring

theorem bderiv (r : ℝ) : HasDerivAt p.b ((p.z r-v r)*(1-p.l r)) r := by
  convert ((p.dm r).add (vDeriv r)).sub (p.dz r) using 1 <;> try rfl
  ring

theorem GLimit : Tendsto p.G atTop (𝓝 p.μ) := by
  simpa only [sub_zero] using! p.mLimit.sub p.vhLimit
theorem bLimit : Tendsto p.b atTop (𝓝 p.μ) := by
  simpa only [add_zero,sub_zero] using! (p.mLimit.add vLimit).sub p.zLimit

theorem mStrict : StrictMonoOn p.m (Ici 0) :=
  strictIncrease p.cm.continuousOn fun t ht => ⟨_,p.dm t,mul_pos (vp _) (p.lp _ ht.le)⟩
theorem m₂Strict : StrictMonoOn p.m₂ (Ici 0) :=
  strictIncrease p.cm₂.continuousOn fun t ht => ⟨_,p.dm₂ t,
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (vp _))) (p.lp _ ht.le)⟩
theorem GStrict : StrictMonoOn p.G (Ici 0) :=
  strictIncrease p.cG.continuousOn fun t ht => ⟨_,p.Gderiv t,mul_pos (vp _) (p.hp ht)⟩
theorem bStrict : StrictMonoOn p.b (Ici 0) :=
  strictIncrease p.cb.continuousOn fun t ht => ⟨_,p.bderiv t,
    mul_pos (sub_pos.mpr (p.zGreater ht)) (sub_pos.mpr (p.lu t ht.le))⟩

theorem mn (hr : 0 ≤ r) : 0 ≤ p.m r :=
  p.m0.ge.trans (p.mStrict.monotoneOn self_mem_Ici hr hr)
theorem m₂n (hr : 0 ≤ r) : 0 ≤ p.m₂ r :=
  p.m₂0.ge.trans (p.m₂Strict.monotoneOn self_mem_Ici hr hr)
theorem gn (hr : 0 ≤ r) : 0 ≤ p.G r :=
  p.G0.ge.trans (p.GStrict.monotoneOn self_mem_Ici hr hr)
theorem bn (hr : 0 ≤ r) : 0 ≤ p.b r :=
  p.b0.ge.trans (p.bStrict.monotoneOn self_mem_Ici hr hr)
theorem gp (hr : 0 < r) : 0 < p.G r := p.G0.ge.trans_lt (p.GStrict self_mem_Ici hr.le hr)
theorem bp (hr : 0 < r) : 0 < p.b r := p.b0.ge.trans_lt (p.bStrict self_mem_Ici hr.le hr)
theorem ap : 0 < p.a := p.m₂0.ge.trans_lt (capStrict p.m₂Strict p.aLimit le_rfl)
theorem μp : 0 < p.μ := p.m0.ge.trans_lt (capStrict p.mStrict p.mLimit le_rfl)
theorem m₂u (hr : 0 ≤ r) : p.m₂ r ≤ p.a := (capStrict p.m₂Strict p.aLimit hr).le
theorem mu (hr : 0 ≤ r) : p.m r ≤ p.μ := (capStrict p.mStrict p.mLimit hr).le
theorem gu (hr : 0 ≤ r) : p.G r < p.μ := capStrict p.GStrict p.GLimit hr
theorem bu (hr : 0 ≤ r) : p.b r < p.μ := capStrict p.bStrict p.bLimit hr

end Profile

end Cert.Path
end

/-! ## FirstBounds -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


variable {f g : ℝ → ℝ} {x y : ℝ}

theorem slopeOrder (h₁ : ContinuousOn f (Icc x y)) (h₂ : ContinuousOn g (Icc x y))
    (hstart : f x ≤ g x) (hle : x ≤ y)
    (hd : ∀ t ∈ Ioo x y, ∃ d e, HasDerivAt f d t ∧ HasDerivAt g e t ∧ d ≤ e) :
    f y ≤ g y := by
  apply sub_nonneg.mp
  refine (sub_nonneg.mpr hstart).trans (rise (f:=fun t => g t-f t) (h₂.sub h₁) hle ?_)
  intro t ht
  obtain ⟨d,e,h₃,h₄,h₅⟩ := hd t ht
  exact ⟨_,h₄.sub h₃,sub_nonneg.mpr h₅⟩

theorem slopeEqual (h₁ : ContinuousOn f (Icc x y)) (h₂ : ContinuousOn g (Icc x y))
    (hstart : f x = g x) (hle : x ≤ y)
    (hd : ∀ t ∈ Ioo x y, ∃ d e, HasDerivAt f d t ∧ HasDerivAt g e t ∧ d = e) :
    f y = g y := by
  apply le_antisymm
  · refine slopeOrder h₁ h₂ hstart.le hle ?_
    intro t ht
    obtain ⟨d,e,h₃,h₄,h₅⟩ := hd t ht
    exact ⟨d,e,h₃,h₄,h₅.le⟩
  · refine slopeOrder h₂ h₁ hstart.ge hle ?_
    intro t ht
    obtain ⟨d,e,h₃,h₄,h₅⟩ := hd t ht
    exact ⟨e,d,h₄,h₃,h₅.ge⟩

namespace Profile

variable (p : Profile) {r s t α : ℝ}

theorem o1 (hr : 0 ≤ r) : p.other.m r = 1-v r-p.m r := by
  apply slopeEqual p.other.cm.continuousOn
    ((continuous_const.sub vc).sub p.cm).continuousOn _ hr
  · intro t _
    refine ⟨_,_,p.other.dm t,((vDeriv t).const_sub 1).sub (p.dm t),?_⟩
    change v t*(1-p.l t) = _
    ring
  · simp [p.other.m0,p.m0,v0]

theorem o2 (hr : 0 ≤ r) : p.other.m₂ r = 1-v r^2-p.m₂ r := by
  apply slopeEqual p.other.cm₂.continuousOn
    ((continuous_const.sub (vc.pow 2)).sub p.cm₂).continuousOn _ hr
  · intro t _
    refine ⟨_,_,p.other.dm₂ t,((v₂deriv t).const_sub 1).sub (p.dm₂ t),?_⟩
    change 2*v t^2*(1-p.l t) = _
    ring
  · simp [p.other.m₂0,p.m₂0,v0]

theorem oa : p.other.a = 1-p.a := by
  apply tendsto_nhds_unique p.other.aLimit
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub (vLimit.pow 2)).sub p.aLimit
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] at h
  exact h.congr' (eventually_atTop.2 ⟨0,fun _ ht => (p.o2 ht).symm⟩)

theorem oμ : p.other.μ = 1-p.μ := by
  apply tendsto_nhds_unique p.other.mLimit
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub vLimit).sub p.mLimit
  rw [sub_zero] at h
  exact h.congr' (eventually_atTop.2 ⟨0,fun _ ht => (p.o1 ht).symm⟩)

theorem au : p.a < 1 := sub_pos.mp (p.oa ▸ p.other.ap)
theorem μu : p.μ < 1 := sub_pos.mp (p.oμ ▸ p.other.μp)

theorem vhov (hr : 0 ≤ r) : v r ≤ v (p.h r) := vDown (p.cap hr)
theorem mUpper (hr : 0 ≤ r) : p.m r ≤ p.prob r := by
  refine slopeOrder p.cm.continuousOn p.cp.continuousOn ?_ hr ?_
  · simp [p.m0,prob,p.start,v0]
  intro t ht
  exact ⟨_,_,p.dm t,p.dp t,mul_le_mul_of_nonneg_right (p.vhov ht.1.le) (p.lp _ ht.1.le).le⟩

theorem ph (_hr : 0 ≤ r) : p.prob r ≤ p.h r := by
  unfold prob
  linarith only [vLower (p.h r)]

theorem mLower (hr : 0 ≤ r) : p.z r*p.prob r ≤ p.m r := by
  have hb := p.bn hr
  unfold b at hb
  rw [prob,mul_sub,p.identity,mul_one]
  linarith only [hb]

theorem m₂Upper (hr : 0 ≤ r) : p.m₂ r ≤ 1-v (p.h r)^2 := by
  refine slopeOrder p.cm₂.continuousOn
    (continuous_const.sub ((vc.comp p.ch).pow 2)).continuousOn ?_ hr ?_
  · simp [p.m₂0,p.start,v0]
  intro t ht
  refine ⟨_,_,p.dm₂ t,((v₂deriv _).comp t (p.dh t)).const_sub 1,?_⟩
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vp _).le (p.vhov ht.1.le) 2)
    (p.lp _ ht.1.le).le
  linarith only [hv]

theorem leftI (hr : 0 ≤ r) : v (p.h r)^2 ≤ 1-p.a+v r^2 := by
  have h := p.other.m₂u hr
  rw [p.oa,p.o2 hr] at h
  linarith only [h,p.m₂Upper hr]

theorem rightI (hr : 0 ≤ r) : p.z r^2 ≤ p.a+v r^2 := by
  have h := p.other.leftI hr
  rw [p.oa] at h
  change v (p.other.h r)^2 ≤ _
  linarith only [h]

end Profile

end Cert.Path
end

/-! ## MomentEstimate -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def ratio (p : Profile) (r : ℝ) := p.m r^2*(1+v (p.h r))/p.prob r

theorem ratio0 : p.ratio 0 = 0 := by simp [ratio,p.m0]

theorem ratioCont : ContinuousOn p.ratio (Ici 0) := by
  intro r hr
  rcases (mem_Ici.mp hr).eq_or_lt with he|he
  · subst r
    unfold ContinuousWithinAt
    rw [p.ratio0]
    have hi : Tendsto (fun t => p.m t*(1+v (p.h t))) (𝓝[≥] 0) (𝓝 0) := by
      have hh : Continuous (fun t => p.m t*(1+v (p.h t))) :=
        p.cm.mul (continuous_const.add (vc.comp p.ch))
      have hv := hh.tendsto 0
      rw [p.m0,zero_mul] at hv
      exact tendsto_nhdsWithin_of_tendsto_nhds hv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_nonneg (mul_nonneg (sq_nonneg _) (add_pos zero_lt_one (vp _)).le) (p.p0 ht)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rcases (mem_Ici.mp ht).eq_or_lt with e|e
      · simp [← e,p.ratio0,p.m0]
      apply (div_le_iff₀ (p.pp e)).mpr
      rw [sq,mul_assoc,mul_assoc,mul_comm (1+v _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (p.mUpper ht) (add_pos zero_lt_one (vp _)).le) (p.mn ht)
  · exact (((p.cm.pow 2).continuousAt.mul
      (continuous_const.add (vc.comp p.ch)).continuousAt).div p.cp.continuousAt
      (p.pp he).ne').continuousWithinAt

theorem slopeCauchy (ht : 0 < t) :
    ∃ d, HasDerivAt p.ratio d t ∧ d ≤ 2*v t^2*p.l t := by
  have hu := vp (p.h t)
  have hz := p.pp ht
  have hl := p.lp t ht.le
  have h₁ := (((p.dm t).pow 2).mul ((vDerivOf (p.dh t)).const_add 1)).div (p.dp t) hz.ne'
  refine ⟨_,h₁,?_⟩
  have h₂ : v t*p.prob t ≤ p.m t :=
    (mul_le_mul_of_nonneg_right (p.zv ht.le) hz.le).trans (p.mLower ht.le)
  have h₃ : v t*p.prob t ≤ p.m t*v (p.h t) := by
    have h := mul_le_mul_of_nonneg_right (p.mLower ht.le) hu.le
    rw [mul_right_comm,p.identity] at h
    exact h
  have h₄ := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hl.le)
    (mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃))
  rw [div_le_iff₀ (sq_pos_of_pos hz)]
  simp only [Pi.mul_apply,prob] at h₄ ⊢
  norm_num
  linarith only [h₄]

theorem moment (hr : 0 ≤ r) :
    p.m r^2*(1+v (p.h r)) ≤ p.m₂ r*p.prob r := by
  rcases hr.eq_or_lt with e|e
  · simp [← e,p.m0,p.m₂0]
  apply (div_le_iff₀ (p.pp e)).mp
  refine slopeOrder (p.ratioCont.mono (fun _ h => h.1)) p.cm₂.continuousOn
    (p.ratio0.trans p.m₂0.symm).le hr ?_
  intro t ht
  obtain ⟨d,h₁,h₂⟩ := p.slopeCauchy ht.1
  exact ⟨d,_,h₁,p.dm₂ t,h₂⟩

theorem momentμ : p.μ^2 ≤ p.a := by
  have hi := le_of_tendsto_of_tendsto
    ((p.mLimit.pow 2).mul ((tendsto_const_nhds (x:=(1:ℝ))).add p.vHlimit))
    (p.aLimit.mul p.probLimit) (eventually_atTop.2 ⟨0,fun _ ht => p.moment ht⟩)
  simpa only [add_zero,mul_one] using hi

end Profile

end Cert.Path
end

/-! ## StatePath -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def W (p : Profile) (r : ℝ) := p.G r/p.a
def w (p : Profile) (r : ℝ) := v r*p.h r/p.a
def d (p : Profile) (r : ℝ) := p.b r/p.a
def Y (p : Profile) (r : ℝ) := min (p.W r) 1
def st (p : Profile) (r : ℝ) : State ℝ := ⟨r,p.a,p.h r/p.a,p.W r⟩

theorem cW : Continuous p.W := p.cG.div_const _
theorem cw : Continuous p.w := (vc.mul p.ch).div_const _
theorem cd : Continuous p.d := p.cb.div_const _
theorem cY : Continuous p.Y := p.cW.min continuous_const
theorem dW (r : ℝ) : HasDerivAt p.W (p.w r) r := (p.Gderiv r).div_const _
theorem dw (r : ℝ) : HasDerivAt p.w ((-v r*p.h r+v r*p.l r)/p.a) r :=
  ((vDeriv r).mul (p.dh r)).div_const _
theorem dd (r : ℝ) : HasDerivAt p.d ((p.z r-v r)*(1-p.l r)/p.a) r :=
  (p.bderiv r).div_const _
theorem Wn (hr : 0 ≤ r) : 0 ≤ p.W r := div_nonneg (p.gn hr) p.ap.le
theorem wn (hr : 0 ≤ r) : 0 ≤ p.w r := div_nonneg (mul_nonneg (vp _).le (p.h0 hr)) p.ap.le
theorem wp (hr : 0 < r) : 0 < p.w r := div_pos (mul_pos (vp _) (p.hp hr)) p.ap
theorem dn (hr : 0 ≤ r) : 0 ≤ p.d r := div_nonneg (p.bn hr) p.ap.le
theorem Yn (hr : 0 ≤ r) : 0 ≤ p.Y r := le_min (p.Wn hr) zero_le_one
theorem Yu (r : ℝ) : p.Y r ≤ 1 := min_le_right _ _
theorem W0 : p.W 0 = 0 := by simp [W,p.G0]
theorem Y0 : p.Y 0 = 0 := by simp [Y,p.W0]
theorem w0 : p.w 0 = 0 := by simp [w,p.start]
theorem d0 : p.d 0 = 0 := by simp [d,p.b0]
theorem sum (r : ℝ) : p.W r+p.w r = p.m r/p.a := by
  rw [W,w,← add_div,G,sub_add_cancel]
theorem aW (r : ℝ) : p.a*p.W r = p.G r := mul_div_cancel₀ _ p.ap.ne'
theorem aw (r : ℝ) : p.a*p.w r = v r*p.h r := mul_div_cancel₀ _ p.ap.ne'
theorem ad (r : ℝ) : p.a*p.d r = p.b r := mul_div_cancel₀ _ p.ap.ne'
theorem WStrict : StrictMonoOn p.W (Ici 0) :=
  strictIncrease p.cW.continuousOn fun x hx => ⟨_,p.dW x,p.wp hx⟩
theorem WLimit : Tendsto p.W atTop (𝓝 (p.μ/p.a)) := p.GLimit.div_const _
theorem wLimit : Tendsto p.w atTop (𝓝 0) := by
  simpa only [zero_div] using! p.vhLimit.div_const p.a

theorem sRk (r : ℝ) : (p.st r).r = r := rfl
theorem sa (r : ℝ) : (p.st r).a = p.a := rfl
theorem sW (r : ℝ) : (p.st r).W = p.W r := rfl
theorem sk (r : ℝ) : (p.st r).k = p.h r/p.a := rfl
theorem sh (r : ℝ) : (p.st r).h = p.h r := mul_div_cancel₀ _ p.ap.ne'
theorem sR (r : ℝ) : (p.st r).R = p.R r := by rw [State.R,p.sh];rfl
theorem sz (α r : ℝ) : (p.st r).z (model α) = p.z r := by rw [State.z,p.sR];rfl
theorem sw (α r : ℝ) : (p.st r).w (model α) = p.w r := by
  change v r*(p.h r/p.a) = v r*p.h r/p.a
  rw [mul_div_assoc]

theorem sY {j : Kind} (hc : Cap j (p.st r)) : (p.st r).Y j = p.Y r := by
  unfold State.Y Y
  rw [p.sW]
  cases hb : j.pre
  · simp only [Bool.false_eq_true,if_false,min_eq_right (show 1 ≤ p.W r from hc.post hb)]
  · simp only [if_true,min_eq_left (show p.W r ≤ 1 from hc.pre hb)]

theorem sprob (α r : ℝ) : (p.st r).prob (model α) = p.prob r := by
  rw [State.prob,p.sh]
  rfl

theorem ellEq (α : ℝ) (hr : 0 < r) :
    p.w r*ell (model α) (p.h r) = (p.z r-v r-v r*p.h r)/p.a := by
  have hh := p.hp hr
  have he : expP (model α) (p.h r) = p.z r/v r := by
    change 1/v (p.h r) = _
    rw [div_eq_div_iff (vp _).ne' (vp _).ne',p.identity,one_mul]
  rw [ell,φ,if_neg hh.ne',he,w]
  have ha := p.ap
  have hv := vp r
  field_simp

theorem sd (α : ℝ) (hr : 0 < r) : (p.st r).d (model α) = p.d r := by
  rw [State.d,p.sw,p.sh,p.ellEq α hr,p.sW,W,← sub_div,d,G,b]
  ring

end Profile

end Cert.Path
end

/-! ## StateReach -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

theorem mq (hr : 0 ≤ r) :
    p.m r^2*(1+v (p.h r)) ≤ p.a*p.prob r :=
  (p.moment hr).trans (mul_le_mul_of_nonneg_right (p.m₂u hr) (p.p0 hr))

theorem compI (hr : 0 ≤ r) :
    (1-p.z r-p.a*p.d r)^2*(1+p.z r) ≤ (1-p.a)*(1-p.z r) := by
  have h := p.other.mq hr
  rw [p.oa,p.o1 hr] at h
  rw [p.ad,b,show 1-p.z r-(p.m r+v r-p.z r) = 1-v r-p.m r by ring]
  exact h

theorem sizeI (hr : 0 ≤ r) : p.a*p.W r^2 ≤ 1 := by
  apply (mul_le_mul_iff_right₀ p.ap).mp
  rw [mul_one,← mul_assoc,← sq,← mul_pow,p.aW]
  exact (pow_le_pow_left₀ (p.gn hr) (p.gu hr).le 2).trans p.momentμ

theorem firstI (α : ℝ) (hr : 0 < r) :
    p.W r ≤ p.h r/p.a*(Large.sinc (model α) (p.h r)-v r) := by
  have hh := p.hp hr
  rw [Large.sinc,if_neg hh.ne']
  change p.W r ≤ p.h r/p.a*(p.prob r/p.h r-v r)
  rw [W,G]
  have ha := p.ap
  field_simp
  linarith only [p.mUpper hr.le]

theorem secondI (α : ℝ) (hr : 0 < r) :
    (p.W r+p.w r)^2 ≤ p.h r/p.a*th (model α) (p.h r) := by
  have hh := p.hp hr
  have hu := add_pos zero_lt_one (vp (p.h r))
  rw [p.sum,th,Large.sinc,if_neg hh.ne']
  change (p.m r/p.a)^2 ≤ p.h r/p.a*(p.prob r/p.h r/(1+v (p.h r)))
  have ha := p.ap
  field_simp
  linarith only [p.mq hr.le]

theorem reach (α : ℝ) (hr : 0 < r) : Reach (model α) (p.st r) := by
  refine ⟨p.ap,p.au.le,div_pos (p.hp hr) p.ap,?_,p.Wn hr.le,p.sizeI hr.le,?_,?_,?_,?_,?_,?_⟩
  · rw [p.sh];exact p.cap hr.le
  · rw [p.sd α hr];exact p.dn hr.le
  · rw [p.sh];exact p.firstI α hr
  · rw [p.sh,p.sw];exact p.secondI α hr
  · rw [p.sh];exact p.leftI hr.le
  · rw [p.sz];exact p.rightI hr.le
  · rw [p.sd α hr,p.sz];exact p.compI hr.le

end Profile

end Cert.Path
end

/-! ## RankInverse -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


/-- Increasing parametrisation by a half-open mass interval. -/
structure Span (f : ℝ → ℝ) (L : ℝ) : Prop where
  zero : f 0 = 0
  inc : StrictMonoOn f (Ici 0)
  cont : ContinuousOn f (Ici 0)
  ending : Tendsto f atTop (𝓝 L)

def back (f : ℝ → ℝ) (u : ℝ) : ℝ := by
  classical
  exact if h : ∃ t, 0 ≤ t ∧ f t = u then h.choose else 0

namespace Span

variable {f : ℝ → ℝ} {L x u : ℝ} (hf : Span f L)
include hf

theorem mem (hx : 0 ≤ x) : f x ∈ Ico 0 L :=
  ⟨hf.zero.ge.trans (hf.inc.monotoneOn self_mem_Ici hx hx),capStrict hf.inc hf.ending hx⟩

theorem pos : 0 < L := hf.zero.ge.trans_lt (hf.mem le_rfl).2

theorem inv (hu : u ∈ Ico 0 L) : 0 ≤ back f u ∧ f (back f u) = u := by
  obtain ⟨b,h₁,h₂⟩ := ((eventually_ge_atTop (0:ℝ)).and (hf.ending.eventually
    (lt_mem_nhds hu.2))).exists
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc h₁ (hf.cont.mono (fun _ h => h.1))
    (show u ∈ Icc (f 0) (f b) from ⟨hf.zero.le.trans hu.1,(show u < f b from h₂).le⟩)
  have ex : ∃ t, 0 ≤ t ∧ f t = u := ⟨t,ht.1,he⟩
  rw [back,dif_pos ex]
  exact ex.choose_spec

theorem bk (hx : 0 ≤ x) : back f (f x) = x :=
  hf.inc.injOn (hf.inv (hf.mem hx)).1 hx (hf.inv (hf.mem hx)).2

theorem backPos (h₁ : 0 < u) (h₂ : u < L) : 0 < back f u := by
  obtain ⟨hn,he⟩ := hf.inv ⟨h₁.le,h₂⟩
  exact (hf.inc.lt_iff_lt self_mem_Ici hn).mp (hf.zero.trans_lt (h₁.trans_eq he.symm))

theorem backCont : ContinuousOn (back f) (Ico 0 L) := by
  intro u hu
  obtain ⟨hn,he⟩ := hf.inv hu
  apply tendsto_order.mpr
  constructor
  · intro t ht
    rcases lt_or_ge t 0 with h|h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact h.trans_le (hf.inv hy).1
    have h₀ := (hf.inc h hn ht).trans_eq he
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h₀)] with y hy hy'
    exact (hf.inc.lt_iff_lt h (hf.inv hy).1).mp
      ((show f t < y from hy').trans_eq (hf.inv hy).2.symm)
  · intro t ht
    have h := hn.trans ht.le
    have h₀ := he.symm.trans_lt (hf.inc hn h ht)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h₀)] with y hy hy'
    exact (hf.inc.lt_iff_lt (hf.inv hy).1 h).mp ((hf.inv hy).2.trans_lt hy')

theorem backLimit : Tendsto (back f) (𝓝[Ico 0 L] L) atTop := by
  apply tendsto_atTop.mpr
  intro a
  have h := (hf.mem (le_max_left 0 a)).2
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with y hy hy'
  exact (le_max_right 0 a).trans ((hf.inc.lt_iff_lt (le_max_left 0 a) (hf.inv hy).1).mp
    ((show f (max 0 a) < y from hy').trans_eq (hf.inv hy).2.symm)).le

theorem invDeriv {d : ℝ} (h₁ : 0 < u) (h₂ : u < L)
    (hd : HasDerivAt f d (back f u)) (hp : 0 < d) : HasDerivAt (back f) d⁻¹ u := by
  refine HasDerivAt.of_local_left_inverse
    (hf.backCont.continuousAt (Ico_mem_nhds h₁ h₂)) hd hp.ne' ?_
  filter_upwards [Ico_mem_nhds h₁ h₂] with y hy
  exact (hf.inv hy).2

end Span

theorem fc : Continuous F₀ := continuous_iff_continuousAt.mpr fun t => (Fderiv t).continuousAt
theorem f0 : F₀ 0 = 0 := by simp [F₀,v0]
theorem Fs : Span F₀ 1 := by
  refine ⟨f0,strictIncrease fc.continuousOn (fun x hx => ⟨_,Fderiv x,mul_pos hx (vp _)⟩),
    fc.continuousOn,?_⟩
  unfold F₀
  simpa only [add_mul,one_mul,add_zero,sub_zero] using
    (tendsto_const_nhds (x:=(1:ℝ))).sub (vLimit.add rvLimit)

end Cert.Path
end

/-! ## CrossRank -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

theorem Gspan : Span p.G p.μ := ⟨p.G0,p.GStrict,p.cG.continuousOn,p.GLimit⟩
theorem bspan : Span p.b p.μ := ⟨p.b0,p.bStrict,p.cb.continuousOn,p.bLimit⟩

def Wbar (p : Profile) (u : ℝ) := if u < 1 then p.W (back F₀ u) else p.μ/p.a
def cross (p : Profile) (r : ℝ) := back p.G (p.b r)

theorem barValue (hr : 0 ≤ r) : p.Wbar (F₀ r) = p.W r := by
  rw [Wbar,if_pos (Fs.mem hr).2,Fs.bk hr]
theorem barOne : p.Wbar 1 = p.μ/p.a := if_neg (lt_irrefl _)
theorem barCont : ContinuousOn p.Wbar (Icc 0 1) := by
  intro u hu
  rcases hu.2.eq_or_lt with h|h
  · subst u
    rw [← Ico_insert_right zero_le_one,continuousWithinAt_insert_self]
    unfold ContinuousWithinAt
    rw [p.barOne]
    refine (p.WLimit.comp Fs.backLimit).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (if_pos hx.2).symm
  · have he : Tendsto id (𝓝[Icc (0:ℝ) 1] u) (𝓝[Ico 0 1] u) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with x hx hx'
      exact ⟨hx.1,hx'⟩
    have hi : ContinuousWithinAt (back F₀) (Icc 0 1) u :=
      (Fs.backCont u ⟨hu.1,h⟩).tendsto.comp he
    refine (p.cW.continuousAt.comp_continuousWithinAt hi).congr_of_eventuallyEq_of_mem ?_ hu
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with x hx
    exact if_pos hx

theorem cross0 : p.cross 0 = 0 := by rw [cross,p.b0,← p.G0,p.Gspan.bk le_rfl,p.G0]
theorem crossN (hr : 0 ≤ r) : 0 ≤ p.cross r := (p.Gspan.inv (p.bspan.mem hr)).1
theorem Gcross (hr : 0 ≤ r) : p.G (p.cross r) = p.b r := (p.Gspan.inv (p.bspan.mem hr)).2
theorem Wcross (hr : 0 ≤ r) : p.W (p.cross r) = p.d r := by rw [W,d,p.Gcross hr]
theorem crossP (hr : 0 < r) : 0 < p.cross r := p.Gspan.backPos (p.bp hr) (p.bu hr.le)
theorem crossCont : ContinuousOn p.cross (Ici 0) :=
  p.Gspan.backCont.comp p.cb.continuousOn (fun _ hx => p.bspan.mem hx)
theorem crossLimit : Tendsto p.cross atTop atTop := by
  have ht : Tendsto p.b atTop (𝓝[Ico 0 p.μ] p.μ) :=
    tendsto_nhdsWithin_iff.mpr ⟨p.bLimit,eventually_atTop.2 ⟨0,fun _ hx => p.bspan.mem hx⟩⟩
  exact p.Gspan.backLimit.comp ht

theorem crossDeriv (hr : 0 < r) :
    HasDerivAt p.cross ((p.z r-v r)*(1-p.l r)/(v (p.cross r)*p.h (p.cross r))) r := by
  rw [div_eq_mul_inv,mul_comm]
  exact (p.Gspan.invDeriv (p.bp hr) (p.bu hr.le) (p.Gderiv _)
    (mul_pos (vp _) (p.hp (p.crossP hr)))).comp _ (p.bderiv r)

end Profile

end Cert.Path
end

/-! ## RankBounds -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

theorem bG (_hr : 0 ≤ r) : p.b r ≤ p.G r := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (p.h r)) (vp r).le
  rw [show v r*exp (p.h r) = p.z r by
    calc
      _ = p.z r*v (p.h r)*exp (p.h r) := by rw [p.identity]
      _ = _ := by rw [mul_assoc,vrel,mul_one]] at he
  unfold b G
  linarith only [he]

theorem crossU (hr : 0 ≤ r) : p.cross r ≤ r :=
  (p.GStrict.le_iff_le (p.crossN hr) hr).mp ((p.Gcross hr).trans_le (p.bG hr))

theorem bLower (hs : 0 ≤ s) (hsr : s ≤ r) :
    p.m s-p.z r*p.h s ≤ p.b r := by
  have h : p.m s+p.z r*v (p.h s) ≤ p.m r+p.z r*v (p.h r) := by
    have hc : Continuous (fun t => p.m t+p.z r*v (p.h t)) := p.cm.add (continuous_const.mul (vc.comp p.ch))
    refine slopeOrder (f:=fun _ => p.m s+p.z r*v (p.h s))
      (g:=fun t => p.m t+p.z r*v (p.h t)) continuous_const.continuousOn hc.continuousOn le_rfl hsr ?_
    intro t ht
    have ht₀ := hs.trans ht.1.le
    have hz : p.z r ≤ p.z t := vDown
      (p.RStrict.monotoneOn ht₀ (ht₀.trans ht.2.le) ht.2.le)
    have hi := mul_le_mul_of_nonneg_right hz (vp (p.h t)).le
    rw [p.identity] at hi
    refine ⟨_,_,hasDerivAt_const _ _,(p.dm t).add ((vDerivOf (p.dh t)).const_mul _),?_⟩
    linarith only [mul_le_mul_of_nonneg_right hi (p.lp t ht₀).le]
  rw [p.identity] at h
  have he := mul_le_mul_of_nonneg_left (vLower (p.h s)) (p.zp r).le
  unfold b
  linarith only [h,he]

theorem crossL (hr : 0 ≤ r) : p.R r ≤ p.cross r := by
  apply (p.GStrict.le_iff_le (p.R0 hr) (p.crossN hr)).mp
  rw [p.Gcross hr]
  exact p.bLower (p.R0 hr) (p.rcap hr)

theorem bFactor (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ p.R r) :
    p.G s*(1-p.z r) ≤ p.b r*(1-v s) := by
  have he := p.bLower hs (hsr.trans (p.rcap hr))
  have h₀ := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr ((vDown hs).trans_eq v0))
  have h₁ := mul_nonneg (sub_nonneg.mpr ((p.mUpper hs).trans (p.ph hs)))
    (sub_nonneg.mpr (vDown hsr))
  unfold G
  unfold z at *
  linarith only [h₀,h₁]

theorem Gdiff (hs : 0 ≤ s) (hsr : s ≤ r) :
    p.h s*(v s-v r) ≤ p.G r-p.G s ∧ p.G r-p.G s ≤ p.h r*(v s-v r) := by
  have hr := hs.trans hsr
  constructor
  · suffices p.G s+p.h s*(v s-v r) ≤ p.G r by linarith only [this]
    refine slopeOrder (f:=fun t => p.G s+p.h s*(v s-v t))
      (continuous_const.add (continuous_const.mul (continuous_const.sub vc))).continuousOn
      p.cG.continuousOn (by simp) hsr ?_
    intro t ht
    refine ⟨_,_,(((vDeriv t).const_sub (v s)).const_mul (p.h s)).const_add _,
      p.Gderiv t,?_⟩
    linarith only [mul_le_mul_of_nonneg_left
      (p.hStrict.monotoneOn hs (hs.trans ht.1.le) ht.1.le) (vp t).le]
  · suffices p.G r ≤ p.G s+p.h r*(v s-v r) by linarith only [this]
    refine slopeOrder (g:=fun t => p.G s+p.h r*(v s-v t))
      p.cG.continuousOn
      (continuous_const.add (continuous_const.mul (continuous_const.sub vc))).continuousOn
      (by simp) hsr ?_
    intro t ht
    refine ⟨_,_,p.Gderiv t,(((vDeriv t).const_sub (v s)).const_mul (p.h r)).const_add _,?_⟩
    linarith only [mul_le_mul_of_nonneg_left
      (p.hStrict.monotoneOn (hs.trans ht.1.le) hr ht.2.le) (vp t).le]

theorem Gtail (hr : 0 ≤ r) : p.h r*v r ≤ p.μ-p.G r := by
  have h := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x:=p.h r)).mul ((tendsto_const_nhds (x:=v r)).sub vLimit))
    (p.GLimit.sub_const (p.G r)) (eventually_atTop.2 ⟨r,fun _ ht => (p.Gdiff hr ht).1⟩)
  rwa [sub_zero] at h

end Profile

end Cert.Path
end

/-! ## SideProof -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


theorem Fdiff {s r : ℝ} (hsr : s ≤ r) : F₀ r-F₀ s ≤ r*(v s-v r) := by
  suffices F₀ r ≤ F₀ s+r*(v s-v r) by linarith only [this]
  refine slopeOrder (g:=fun t => F₀ s+r*(v s-v t)) fc.continuousOn
    (continuous_const.add (continuous_const.mul (continuous_const.sub vc))).continuousOn
    (by simp) hsr ?_
  intro t ht
  refine ⟨_,_,Fderiv t,(((vDeriv t).const_sub (v s)).const_mul r).const_add _,?_⟩
  linarith only [mul_le_mul_of_nonneg_right ht.2.le (vp t).le]

namespace Profile

variable (p : Profile) {r s t α : ℝ}

theorem sideL (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ p.R r) :
    p.d r*(1/(p.R r*(1-p.z r)))*(F₀ (p.R r)-F₀ s) ≤ p.d r-p.W s := by
  have he : F₀ (p.R r)-F₀ s ≤ p.R r*(v s-p.z r) := Fdiff hsr
  have hz := sub_pos.mpr (p.zlt hr)
  have hR := p.Rp hr
  have h := p.bFactor hr.le hs hsr
  have hb := p.bn hr.le
  have ha := p.ap
  unfold d W
  apply le_trans
    (mul_le_mul_of_nonneg_left he (show 0 ≤ p.b r/p.a*(1/(p.R r*(1-p.z r))) by positivity))
  field_simp
  linarith only [h]

theorem sideRaux (hr : 0 < r) {y u S : ℝ} (_h₀ : 0 ≤ y)
    (hf : u-F₀ r ≤ (1+r)*(v r-y)) (hg : p.h r*(v r-y) ≤ S-p.G r) :
    p.w r*(1/((1+r)*v r))*(u-F₀ r) ≤ S/p.a-p.d r := by
  have hv := vp r
  have ha := p.ap
  have hh := p.hp hr
  have ht := add_pos zero_lt_one hr
  unfold w d
  apply le_trans
    (mul_le_mul_of_nonneg_left hf
      (show 0 ≤ v r*p.h r/p.a*(1/((1+r)*v r)) by positivity))
  field_simp
  linarith only [hg,p.bG hr.le]

theorem sideR (hr : 0 < r) (hrs : r ≤ s) :
    p.w r*(1/((1+r)*v r))*(F₀ s-F₀ r) ≤ p.W s-p.d r := by
  apply p.sideRaux hr (vp s).le _ (p.Gdiff hr.le hrs).1
  unfold F₀
  linarith only [mul_le_mul_of_nonneg_right hrs (vp s).le]

theorem sideEnd (hr : 0 < r) :
    p.w r*(1/((1+r)*v r))*(1-F₀ r) ≤ p.Wbar 1-p.d r := by
  rw [p.barOne]
  apply p.sideRaux hr (le_refl 0)
  · simp [F₀]
  · rw [sub_zero];exact p.Gtail hr.le

theorem sides (α : ℝ) (hr : 0 < r) : SideBounds (model α) (p.st r) p.Wbar := by
  refine ⟨p.barCont,?_,?_⟩
  · intro _ u hu
    rw [p.sd α hr,p.sR] at hu
    have hu₀ := (p.dn hr.le).trans hu.1
    have hu₁ : u ≤ F₀ (p.R r) := hu.2
    obtain ⟨hn,he⟩ := Fs.inv ⟨hu₀,hu₁.trans_lt (Fs.mem (p.R0 hr.le)).2⟩
    have hsr := (Fs.inc.le_iff_le hn (p.R0 hr.le)).mp (he.trans_le hu₁)
    rw [lowSlope,p.sd α hr,p.sR,p.sz,← he,p.barValue hn]
    exact p.sideL hr hn hsr
  · intro _ u hu
    rw [highSlope,p.sw,p.sd α hr,p.sRk]
    have hu₀ : F₀ r ≤ u := hu.1
    rcases (hu.2.trans (min_le_left _ _)).eq_or_lt with he|he
    · rw [he];exact p.sideEnd hr
    obtain ⟨hn,eq⟩ := Fs.inv ⟨(Fu hr.le).1.trans hu₀,he⟩
    have hsr := (Fs.inc.le_iff_le hr.le hn).mp (hu₀.trans_eq eq.symm)
    rw [← eq,p.barValue hn]
    exact p.sideR hr hsr

def J (p : Profile) (α r : ℝ) := actualGap α (p.d r) p.Wbar

theorem Js (h : Params α) (hr : 0 < r) : Saving (model α) (p.st r) (p.J α r) := by
  have hi := h.gapSaving (p.reach _ hr) (p.sides α hr)
  rw [p.sd α hr] at hi
  exact hi

end Profile

end Cert.Path
end

/-! ## Primitives -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


def prim (f : ℝ → ℝ) (r : ℝ) := ∫ t in 0..r, f (max t 0)

variable {f : ℝ → ℝ} {x α : ℝ}

theorem extCont (hf : ContinuousOn f (Ici 0)) : Continuous (fun t => f (max t 0)) :=
  hf.comp_continuous (continuous_id.max continuous_const) (fun t => mem_Ici.mpr (le_max_right t 0))

theorem primCont (hf : ContinuousOn f (Ici 0)) : Continuous (prim f) :=
  continuous_iff_continuousAt.mpr fun t => (wholePrimitive (extCont hf) t).continuousAt

theorem primDeriv (hf : ContinuousOn f (Ici 0)) (hx : 0 ≤ x) :
    HasDerivAt (prim f) (f x) x := by
  have h := wholePrimitive (extCont hf) x
  rw [max_eq_left hx] at h
  exact h

theorem primZero (f : ℝ → ℝ) : prim f 0 = 0 := by simp [prim]
theorem primEq (f : ℝ → ℝ) (hx : 0 ≤ x) : prim f x = ∫ t in 0..x, f t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx]
  intro t ht
  exact congrArg f (max_eq_left ht.1)

theorem Mcont (ha : Params α) : ContinuousOn (M α) (Ici 0) :=
  fun _ ht => (ha.mDeriv ht).continuousAt.continuousWithinAt
theorem Dcont (ha : Params α) : ContinuousOn (D₀ α) (Ici 0) :=
  fun _ ht => (ha.dDeriv ht).continuousAt.continuousWithinAt
theorem tmCont (ha : Params α) : ContinuousOn (tm α) (Ici 0) := by
  have hi : ContinuousOn (RealBridge.price α) (Ici 0) := vc.continuousOn.mul (Mcont ha)
  refine ((continuous_const (y:=tm α 0)).sub (primCont hi)).continuousOn.congr ?_
  intro t ht
  rw [Pi.sub_apply,primEq _ ht,ha.tmEq ht]
theorem tmDeriv (ha : Params α) (hx : 0 < x) : HasDerivAt (tm α) (-(v x*M α x)) x := by
  refine (ha.primitive hx.le).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  exact ha.tmEq (show 0 < t from ht).le

theorem tmBounds (ha : Params α) (hx : 0 ≤ x) : 0 ≤ tm α x ∧ tm α x ≤ 3*v x := by
  have h := (ha.budget hx).1.trans (ha.avBounds hx).1
  rw [← balance]
  exact ⟨mul_nonneg (vp _).le h,(mul_le_mul_of_nonneg_left (ha.avBounds hx).2
    (vp _).le).trans_eq (mul_comm _ _)⟩

theorem tmLimit (ha : Params α) : Tendsto (tm α) atTop (𝓝 0) := by
  have hi := vLimit.const_mul (3:ℝ)
  rw [mul_zero] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    (eventually_atTop.2 ⟨0,fun _ ht => (tmBounds ha ht).1⟩)
    (eventually_atTop.2 ⟨0,fun _ ht => (tmBounds ha ht).2⟩)

def Area (x : ℝ) := ∫ t in 0..x, min t 1
theorem AreaD (x : ℝ) : HasDerivAt Area (min x 1) x :=
  wholePrimitive (continuous_id.min continuous_const) x
theorem AreaC : Continuous Area :=
  continuous_iff_continuousAt.mpr fun x => (AreaD x).continuousAt
theorem Area0 : Area 0 = 0 := by simp [Area]
theorem AreaL (hx : 0 ≤ x) (hu : x ≤ 1) : Area x = (1/2)*x*x := by
  refine slopeEqual (g:=fun t => (1/2)*t*t) AreaC.continuousOn
    ((continuous_const.mul continuous_id).mul continuous_id).continuousOn
      (by simp [Area0]) hx ?_
  intro t ht
  refine ⟨_,_,AreaD t,((hasDerivAt_id' t).const_mul (1/2)).mul (hasDerivAt_id' t),?_⟩
  rw [min_eq_left (ht.2.le.trans hu)]
  ring
theorem AreaR (hx : 1 ≤ x) : Area x = x-1/2 := by
  refine slopeEqual (g:=fun t => t-1/2) AreaC.continuousOn
    (continuous_id.sub continuous_const).continuousOn
      (by rw [AreaL zero_le_one le_rfl];norm_num) hx ?_
  intro t ht
  exact ⟨_,_,AreaD t,(hasDerivAt_id' t).sub_const _,min_eq_right ht.1.le⟩

/-- Mean constraint imposed by the Hill--Kertz root. -/
def Mean (α : ℝ) := tm α 0 = 1-(1/4)*(3/8)

end Cert.Path
end

/-! ## Tariff -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def kind (p : Profile) (r : ℝ) : Kind :=
  if p.W r ≤ 1 then (if p.h r/p.a ≤ 1 then .small else .long) else .post

theorem Wk (hr : 0 ≤ r) : p.W r ≤ p.h r/p.a := by
  have hm := (p.mUpper hr).trans (p.ph hr)
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ (mul_nonneg (vp r).le (p.h0 hr))).trans hm) p.ap.le

theorem mode (hr : 0 ≤ r) : Mode (p.kind r) (p.st r) := by
  unfold kind
  split
  · rename_i hw
    split
    · rename_i hk
      exact ⟨fun _ => hk,fun h => False.elim (h rfl),fun _ => hw,fun h => by cases h⟩
    · rename_i hk
      exact ⟨(fun h => by cases h),fun _ => (le_of_not_ge hk),fun _ => hw,fun h => by cases h⟩
  · rename_i he
    have hw := le_of_not_ge he
    exact ⟨(fun h => by cases h),fun _ => hw.trans (p.Wk hr),(fun h => by cases h),fun _ => hw⟩

def P (p : Profile) (α r : ℝ) := M α r+3/8*p.Y r
def κ (p : Profile) (α : ℝ) := prim (fun t => p.P α t*(v t*p.h t))
def σ (p : Profile) (α r : ℝ) := v (p.κ α r)
def B (p : Profile) (α r : ℝ) := p.σ α r*p.P α r

theorem sP (α : ℝ) {j : Kind} (hc : Cap j (p.st r)) :
    (p.st r).tariff (model α) j = p.P α r := by
  rw [State.tariff,p.sY hc,headEq,p.sRk]
  change H₀ α r+3/8*(p.Y r-F₀ r) = _
  unfold P RealBridge.M
  ring

theorem sAr {j : Kind} (hr : 0 ≤ r) (hc : Cap j (p.st r)) :
    area j (p.st r) = Area (p.W r) := by
  rw [area,p.sW]
  cases h : j.pre
  · exact (AreaR (show 1 ≤ p.W r from hc.post h)).symm
  · exact (AreaL (p.Wn hr) (show p.W r ≤ 1 from hc.pre h)).symm

theorem incY : Increasing p.Y := by
  intro x y hx hy
  exact min_le_min (p.WStrict.monotoneOn hx (hx.trans hy) hy) le_rfl

theorem incP (ha : Params α) : Increasing (p.P α) :=
  fun x y hx hxy => add_le_add (ha.mono x y hx hxy)
    (mul_le_mul_of_nonneg_left (p.incY x y hx hxy) (by norm_num))
theorem cP (ha : Params α) : ContinuousOn (p.P α) (Ici 0) :=
  (Mcont ha).add (continuousOn_const.mul p.cY.continuousOn)

theorem PB (ha : Params α) (hr : 0 ≤ r) : 0 ≤ p.P α r ∧ p.P α r ≤ 3 := by
  rcases hr.eq_or_lt with e|e
  · rw [← e,P,p.Y0,mul_zero,add_zero];exact ha.budget le_rfl
  obtain ⟨h₁,h₂,_⟩ := (p.reach α e).prices (p.mode hr).cap ha.smooth
  rw [← p.sP α (p.mode hr).cap]
  exact ⟨h₁,h₂⟩

theorem ck (ha : Params α) : Continuous (p.κ α) :=
  primCont ((p.cP ha).mul (vc.mul p.ch).continuousOn)
theorem dk (ha : Params α) (hr : 0 ≤ r) : HasDerivAt (p.κ α) (p.P α r*(v r*p.h r)) r :=
  primDeriv ((p.cP ha).mul (vc.mul p.ch).continuousOn) hr
theorem cs (ha : Params α) : Continuous (p.σ α) := vc.comp (p.ck ha)
theorem ds (ha : Params α) (hr : 0 ≤ r) :
    HasDerivAt (p.σ α) (-p.σ α r*(p.P α r*(v r*p.h r))) r :=
  vDerivOf (p.dk ha hr)
theorem cB (ha : Params α) : ContinuousOn (p.B α) (Ici 0) :=
  (p.cs ha).continuousOn.mul (p.cP ha)

theorem k0 (α : ℝ) : p.κ α 0 = 0 := primZero _
theorem σ0 (α : ℝ) : p.σ α 0 = 1 := by rw [σ,p.k0,v0]
theorem incK (ha : Params α) : Increasing (p.κ α) := by
  intro s r hs hsr
  refine rise (p.ck ha).continuousOn hsr ?_
  intro t ht
  have h := hs.trans ht.1.le
  exact ⟨_,p.dk ha h,mul_nonneg (p.PB ha h).1 (mul_nonneg (vp _).le (p.h0 h))⟩
theorem kn (ha : Params α) (hr : 0 ≤ r) : 0 ≤ p.κ α r :=
  (p.k0 α).ge.trans (p.incK ha 0 r le_rfl hr)
theorem decS (ha : Params α) : Decreasing (p.σ α) :=
  fun x y hx hxy => vDown (p.incK ha x y hx hxy)
theorem sp (α r : ℝ) : 0 < p.σ α r := vp _
theorem su (ha : Params α) (hr : 0 ≤ r) : p.σ α r ≤ 1 :=
  (p.decS ha 0 r le_rfl hr).trans_eq (p.σ0 _)
theorem Bn (ha : Params α) (hr : 0 ≤ r) : 0 ≤ p.B α r :=
  mul_nonneg (p.sp _ _).le (p.PB ha hr).1
theorem Bu (ha : Params α) (hr : 0 ≤ r) : p.B α r ≤ 3 :=
  (mul_le_of_le_one_left (p.PB ha hr).1 (p.su ha hr)).trans (p.PB ha hr).2

end Profile

end Cert.Path
end

/-! ## PastAverage -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


def avg (α t : ℝ) := (tm α 0-tm α t)/(1-v t)
def γ (α : ℝ) := 1/(1+α)
variable {α r : ℝ}

theorem vlt (hr : 0 < r) : v r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
theorem M0 (α : ℝ) : M α 0 = γ α := by
  simp [RealBridge.M,H₀,f0,v0,γ,add_comm]

theorem avgRange (ha : Params α) (hr : 0 < r) : γ α ≤ avg α r ∧ avg α r ≤ M α r := by
  obtain ⟨a,b⟩ := ha.slices le_rfl hr.le
  rw [M0,v0,mul_comm] at a
  rw [v0] at b
  have hv := sub_pos.mpr (vlt hr)
  exact ⟨(le_div_iff₀ hv).mpr a,(div_le_iff₀ hv).mpr (b.trans_eq (mul_comm _ _))⟩

theorem avgBounds (ha : Params α) (hr : 0 ≤ r) : 0 ≤ avg α r ∧ avg α r ≤ 3 := by
  rcases hr.eq_or_lt with e|e
  · simp [← e,avg]
  have h := avgRange ha e
  exact ⟨(show 0 ≤ γ α by rw [← M0];exact (ha.budget le_rfl).1).trans h.1,
    h.2.trans (ha.budget hr).2⟩

theorem avgD (ha : Params α) (hr : 0 < r) :
    HasDerivAt (avg α) ((M α r-avg α r)*v r/(1-v r)) r := by
  have hv := sub_pos.mpr (vlt hr)
  have hd := ((tmDeriv ha hr).const_sub (tm α 0)).div ((vDeriv r).const_sub 1) hv.ne'
  unfold avg
  convert hd using 1 <;> try rfl
  field_simp

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def k₁ (p : Profile) (α t : ℝ) := p.κ α t-3/8*p.a*Area (p.W t)
def prev (p : Profile) (α t : ℝ) := avg α t*p.G t

theorem ck₁ (ha : Params α) : Continuous (p.k₁ α) :=
  (p.ck ha).sub (continuous_const.mul (AreaC.comp p.cW))
theorem k₁0 (α : ℝ) : p.k₁ α 0 = 0 := by simp [k₁,p.k0,p.W0,Area0]
theorem dk₁ (ha : Params α) (hr : 0 ≤ r) :
    HasDerivAt (p.k₁ α) (M α r*(v r*p.h r)) r := by
  have hd := (p.dk ha hr).sub (((AreaD _).comp r (p.dW r)).const_mul (3/8*p.a))
  convert hd using 1 <;> try rfl
  unfold P Y
  linarith only [congrArg (fun x => min (p.W r) 1*x) (p.aw r)]

theorem prev0 (α : ℝ) : p.prev α 0 = 0 := by simp [prev,p.G0]
theorem cprev (ha : Params α) : ContinuousOn (p.prev α) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with h|h
  · subst t
    unfold ContinuousWithinAt
    rw [p.prev0]
    have hhi : Tendsto (fun x => 3*p.G x) (𝓝[≥] 0) (𝓝 0) := by
      have he := (p.cG.tendsto 0).const_mul (3:ℝ)
      rw [p.G0,mul_zero] at he
      exact tendsto_nhdsWithin_of_tendsto_nhds he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_nonneg (avgBounds ha hx).1 (p.gn hx)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_le_mul_of_nonneg_right (avgBounds ha hx).2 (p.gn hx)
  exact ((avgD ha h).continuousAt.mul p.cG.continuousAt).continuousWithinAt

theorem Gweight (hr : 0 ≤ r) : p.G r ≤ p.h r*(1-v r) := by
  unfold G
  linarith only [(p.mUpper hr).trans (p.ph hr)]

theorem aboveAvg (ha : Params α) (hr : 0 ≤ r) : avg α r*p.G r ≤ p.k₁ α r := by
  refine slopeOrder ((p.cprev ha).mono (fun _ h => h.1)) (p.ck₁ ha).continuousOn
    ((p.prev0 α).trans (p.k₁0 α).symm).le hr ?_
  intro t ht
  refine ⟨_,_,(avgD ha ht.1).mul (p.Gderiv t),p.dk₁ ha ht.1.le,?_⟩
  have hv := sub_pos.mpr (vlt ht.1)
  have h := mul_le_mul_of_nonneg_left (p.Gweight ht.1.le)
    (mul_nonneg (sub_nonneg.mpr (avgRange ha ht.1).2) (vp t).le)
  field_simp
  linarith only [h]

theorem belowM (ha : Params α) (hr : 0 ≤ r) : p.k₁ α r ≤ M α r*p.G r := by
  refine slopeOrder (g:=fun t => M α r*p.G t) (p.ck₁ ha).continuousOn
    (continuous_const.mul p.cG).continuousOn (by simp [p.k₁0,p.G0]) hr ?_
  intro t ht
  exact ⟨_,_,p.dk₁ ha ht.1.le,(p.Gderiv t).const_mul _,
    mul_le_mul_of_nonneg_right (ha.mono _ _ ht.1.le ht.2.le)
      (mul_nonneg (vp _).le (p.h0 ht.1.le))⟩

theorem belowP (ha : Params α) (hr : 0 ≤ r) : p.κ α r ≤ p.P α r*p.G r := by
  refine slopeOrder (g:=fun t => p.P α r*p.G t) (p.ck ha).continuousOn
    (continuous_const.mul p.cG).continuousOn (by simp [p.k0,p.G0]) hr ?_
  intro t ht
  exact ⟨_,_,p.dk ha ht.1.le,(p.Gderiv t).const_mul _,
    mul_le_mul_of_nonneg_right (p.incP ha _ _ ht.1.le ht.2.le)
      (mul_nonneg (vp _).le (p.h0 ht.1.le))⟩

end Profile

end Cert.Path
end

/-! ## SurvPath -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

theorem vm (α t : ℝ) : (model α).v t = v t := rfl

theorem prevEq (h : Mean α) (t : ℝ) : past (model α) (p.st t) = avg α t := by
  change (1-1/4*(3/8)-v t*av α t)/(1-v t) = _
  rw [balance,avg,h]

theorem alive (ha : Params α) (h : Mean α) {j : Kind} (hc : Cap j (p.st r)) (hr : 0 < r) :
    Alive (model α) j (p.st r) (p.σ α r) := by
  constructor
  · rw [p.prevEq h];exact (avgRange ha hr).1
  · rw [p.sa,p.sRk,p.sW,p.sAr hr.le hc,priceModel]
    apply vDown
    have he := p.belowM ha hr.le
    rw [k₁,← p.aW] at he
    linarith only [he]
  · rw [p.sa,p.sW,p.sAr hr.le hc,p.prevEq h]
    apply vDown
    have he := p.aboveAvg ha hr.le
    rw [k₁,← p.aW] at he
    linarith only [he]

theorem gapRank (α : ℝ) (hr : 0 < r) :
    p.G r-p.b r = v r*p.h r*len α (p.h r) := by
  have h := congrArg (fun x => p.a*x) (p.ellEq α hr)
  rw [mul_div_cancel₀ _ p.ap.ne',← mul_assoc,p.aw] at h
  unfold G b len
  linarith only [h]

theorem posLen (α : ℝ) (hr : 0 < r) : 0 < len α (p.h r) :=
  (half_pos (p.hp hr)).trans_le (shortLength α (p.h0 hr.le))

theorem crossShift (α : ℝ) (hr : 0 < r) :
    p.cross r ≤ shifted r (len α (p.h r)) := by
  have h := (p.Gdiff (p.crossN hr.le) (p.crossU hr.le)).2
  rw [p.Gcross hr.le,p.gapRank α hr] at h
  have hv : v (shifted r (len α (p.h r))) ≤ v (p.cross r) := by
    rw [shiftV _ (p.posLen α hr).le]
    apply (mul_le_mul_iff_right₀ (p.hp hr)).mp
    linarith only [h]
  exact neg_le_neg_iff.mp (exp_le_exp.mp hv)

theorem Wlag (α : ℝ) (hr : 0 < r) :
    p.W r-p.W (p.cross r) = p.w r*ell (model α) (p.h r) := by
  rw [W,W,← sub_div,p.Gcross hr.le,p.gapRank α hr,w,div_mul_eq_mul_div]
  rfl

theorem Plag (ha : Params α) {j : Kind} (hc : Cap j (p.st r)) (hr : 0 < r) :
    p.h r*signedLag (model α) log (p.st r) j ≤
      p.P α r-p.P α (p.cross r)-p.P α r^2*(p.G r-p.G (p.cross r)) := by
  have h₁ := ha.mono _ _ (p.crossN hr.le) (p.crossShift α hr)
  have h₂ := ha.stable (s:=p.st r) (p.reach α hr).hh (p.reach α hr).cap
  rw [p.sh,p.sRk] at h₂
  have h₃ := p.incY _ _ (p.crossN hr.le) (p.crossU hr.le)
  have h₄ : p.h r*signedLag (model α) log (p.st r) j =
      dropM (model α) log (p.st r) +
        (if j.pre then 3/8*p.w r*len α (p.h r) else 0) -
        p.P α r^2*(p.G r-p.G (p.cross r)) := by
    rw [p.Gcross hr.le,p.gapRank α hr]
    unfold signedLag dropM
    simp only [p.sP α hc,p.sh,p.sw,p.sRk,len,ell,vm]
    split <;> ring
  rw [h₄,h₂,sub_le_sub_iff_right,P,P]
  split
  · rename_i h
    have hw : p.W r ≤ 1 := hc.pre h
    have hw' := (p.WStrict.monotoneOn (p.crossN hr.le) hr.le (p.crossU hr.le)).trans hw
    rw [Y,Y,min_eq_left hw,min_eq_left hw',mul_assoc (3/8),len,← p.Wlag α hr]
    unfold len at h₁
    linarith only [h₁]
  · linarith only [h₁,h₃]

end Profile

end Cert.Path
end

/-! ## UnitPrimitive -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


/-- Primitives on a unit interval, extended for endpoint differentiation. -/
def piece (f : ℝ → ℝ) := prim (fun t => f (min t 1))

variable {f g : ℝ → ℝ} {x y d α : ℝ}

theorem pieceZero (f : ℝ → ℝ) : piece f 0 = 0 := primZero _
theorem cpieceIn (h : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (fun t => f (min t 1)) (Ici 0) :=
  h.comp ((continuous_id.min continuous_const).continuousOn)
    (fun _ hx => ⟨le_min hx zero_le_one,min_le_right _ _⟩)
theorem cpiece (h : ContinuousOn f (Icc 0 1)) : Continuous (piece f) := primCont (cpieceIn h)
theorem dpiece (h : ContinuousOn f (Icc 0 1)) (hx : x ∈ Icc 0 1) :
    HasDerivAt (piece f) (f x) x := by
  have hi := primDeriv (cpieceIn h) hx.1
  rw [min_eq_left hx.2] at hi
  exact hi

theorem pieceInt (f : ℝ → ℝ) (hx : x ∈ Icc 0 1) :
    piece f x = ∫ u in 0..x, f u := by
  rw [piece,primEq _ hx.1]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1]
  intro u hu
  exact congrArg f (min_eq_left (hu.2.trans hx.2))

theorem intSub (h : ContinuousOn f (Icc 0 1)) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    IntervalIntegrable f volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hxy]
  exact h.mono (Icc_subset_Icc hx hy)

theorem unitInt (h : ContinuousOn f (Icc 0 1)) : IntervalIntegrable f volume 0 1 :=
  intSub h le_rfl zero_le_one le_rfl

theorem trimInt (hf : ContinuousOn f (Icc 0 1)) (hx : x ∈ Icc 0 1)
    (h₁ : ∀ u ∈ Icc 0 x, f u = g u) (h₂ : x < 1 → ∀ u ∈ Icc x 1, f u = 0) :
    (∫ u in (0:ℝ)..1, f u) = ∫ u in 0..x, g u := by
  rw [← integral_add_adjacent_intervals (intSub hf le_rfl hx.1 hx.2)
    (intSub hf hx.1 hx.2 le_rfl)]
  have h : (∫ u in x..1, f u) = 0 := by
    rcases hx.2.eq_or_lt with e|e
    · rw [e,integral_same]
    · have hh : EqOn f (fun _ => 0) (uIcc x 1) := by
        rw [uIcc_of_le hx.2];exact h₂ e
      rw [intervalIntegral.integral_congr hh]
      simp
  rw [h,add_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1]
  exact h₁

theorem weightedFront (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hx : x ∈ Icc 0 1) (h₁ : ∀ u ∈ Icc 0 x, g u ≤ d) (h₂ : x < 1 → ∀ u ∈ Icc x 1, d ≤ g u) :
    (∫ u in (0:ℝ)..1, f u*max 0 (d-g u)) = piece f x*d-piece (fun u => f u*g u) x := by
  have he : ContinuousOn (fun u => f u*max 0 (d-g u)) (Icc 0 1) :=
    hf.mul (continuousOn_const.sup (continuousOn_const.sub hg))
  rw [trimInt (g:=fun u => f u*d-f u*g u) he hx, pieceInt _ hx, pieceInt _ hx,
    ← intervalIntegral.integral_mul_const,intervalIntegral.integral_sub (g:=fun u => f u*g u)
      ((intSub hf le_rfl hx.1 hx.2).mul_const d) (intSub (hf.mul hg) le_rfl hx.1 hx.2)]
  · intro u hu
    rw [max_eq_right (sub_nonneg.mpr (h₁ _ hu)),mul_sub]
  · intro h u hu
    rw [max_eq_left (sub_nonpos.mpr (h₂ h _ hu)),mul_zero]

theorem intArea (hd : 0 ≤ d) : (∫ u in (0:ℝ)..1, max 0 (d-u)) = Area d := by
  have hi : ContinuousOn (fun u => max 0 (d-u)) (Icc 0 1) :=
    continuousOn_const.sup (continuousOn_const.sub continuousOn_id)
  have hx : min d 1 ∈ Icc 0 1 := ⟨le_min hd zero_le_one,min_le_right _ _⟩
  rw [trimInt (g:=fun u => d-u) hi hx]
  · have hf : ∀ t, HasDerivAt (fun u => d*u-u^2/2) (d-t) t := by
      intro t
      convert ((hasDerivAt_id' t).const_mul d).sub
        (((hasDerivAt_id' t).pow 2).div_const 2) using 1 <;> try rfl
      norm_num
    rw [integral_eq_sub_of_hasDerivAt (f':=fun u => d-u) (fun t _ => hf t)
        ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    rcases le_total d 1 with h|h
    · rw [min_eq_left h,AreaL hd h];ring
    · rw [min_eq_right h,AreaR h];ring
  · intro u hu
    exact max_eq_right (sub_nonneg.mpr (hu.2.trans (min_le_left _ _)))
  · intro h u hu
    have he : d < 1 := by simpa using h
    rw [min_eq_left he.le] at hu
    exact max_eq_left (sub_nonpos.mpr hu.1)

end Cert.Path
end

/-! ## MarkerInt -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


def φM (α : ℝ) := Large.slope (model α)

variable {α t : ℝ}

theorem slopeC (ha : Params α) : ContinuousOn (φM α) (Icc 0 1) :=
  fun _ ht => (ha.costDeriv ht.2).continuousAt.continuousWithinAt
theorem slopeD (α t : ℝ) : φM α (F₀ t)*(t*v t) = D₀ α t := by
  change (1/(1+α-F₀ t)*(1/(1+α-F₀ t))-3/8)*(t*v t) = _
  rw [← hForm,D₀,pow_two,mul_comm]

theorem slopeIntD (ha : Params α) (ht : 0 ≤ t) :
    HasDerivAt (fun x => piece (φM α) (F₀ x)) (D₀ α t) t := by
  rw [← slopeD]
  exact (dpiece (slopeC ha) (Fu ht)).comp _ (Fderiv t)

theorem slopeInt (ha : Params α) (ht : 0 ≤ t) :
    piece (φM α) (F₀ t) = M α t-γ α := by
  refine slopeEqual (f:=fun x => piece (φM α) (F₀ x)) (g:=fun x => M α x-γ α)
    ((cpiece (slopeC ha)).comp fc).continuousOn
    (((Mcont ha).mono (fun _ h => h.1)).sub continuousOn_const)
    (by simp [f0,pieceZero,M0]) ht ?_
  intro x hx
  exact ⟨_,_,slopeIntD ha hx.1.le,(ha.mDeriv hx.1.le).sub_const _,rfl⟩

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def Wprice (p : Profile) (α t : ℝ) := piece (fun u => φM α u*p.Wbar u) (F₀ t)

theorem Wprice0 (α : ℝ) : p.Wprice α 0 = 0 := by rw [Wprice,f0,pieceZero]
theorem WpriceC (ha : Params α) : Continuous (p.Wprice α) :=
  (cpiece ((slopeC ha).mul p.barCont)).comp fc
theorem WpriceD (ha : Params α) (ht : 0 ≤ t) :
    HasDerivAt (p.Wprice α) (D₀ α t*p.W t) t := by
  have h := (dpiece (f:=fun u => φM α u*p.Wbar u) ((slopeC ha).mul p.barCont)
    (Fu ht)).comp _ (Fderiv t)
  rw [p.barValue ht,mul_right_comm,slopeD] at h
  exact h

theorem pricePart (ha : Params α) (hr : 0 ≤ r) :
    p.k₁ α r = M α r*p.G r-p.a*p.Wprice α r := by
  refine slopeEqual (g:=fun t => M α t*p.G t-p.a*p.Wprice α t)
    (p.ck₁ ha).continuousOn
    ((((Mcont ha).mono (fun _ h => h.1)).mul p.cG.continuousOn).sub
      (continuousOn_const.mul (p.WpriceC ha).continuousOn))
    (by simp [p.k₁0,p.G0,p.Wprice0]) hr ?_
  intro t ht
  refine ⟨_,_,p.dk₁ ha ht.1.le,((ha.mDeriv ht.1.le).mul (p.Gderiv t)).sub
    ((p.WpriceD ha ht.1.le).const_mul _),?_⟩
  rw [← p.aW t]
  ring

theorem barLow (hr : 0 ≤ r) {u : ℝ} (hu : u ∈ Icc 0 (F₀ r)) : p.Wbar u ≤ p.W r := by
  obtain ⟨hn,he⟩ := Fs.inv ⟨hu.1,hu.2.trans_lt (Fs.mem hr).2⟩
  rw [← he,p.barValue hn]
  exact p.WStrict.monotoneOn hn hr ((Fs.inc.le_iff_le hn hr).mp (he.trans_le hu.2))
theorem barHigh (hr : 0 ≤ r) {u : ℝ} (hu : u ∈ Icc (F₀ r) 1) : p.W r ≤ p.Wbar u := by
  rcases hu.2.eq_or_lt with h|h
  · rw [h,p.barOne]
    exact div_le_div_of_nonneg_right (p.gu hr).le p.ap.le
  obtain ⟨hn,he⟩ := Fs.inv ⟨(Fu hr).1.trans hu.1,h⟩
  rw [← he,p.barValue hn]
  exact p.WStrict.monotoneOn hr hn ((Fs.inc.le_iff_le hr hn).mp (hu.1.trans_eq he.symm))

theorem integralPart (ha : Params α) (hr : 0 ≤ r) :
    γ α*p.G r + p.a*(∫ u in (0:ℝ)..1, φM α u*max 0 (p.W r-p.Wbar u)) = p.k₁ α r := by
  rw [weightedFront (slopeC ha) p.barCont (Fu hr) (fun _ ht => p.barLow hr ht)
    (fun _ _ ht => p.barHigh hr ht),slopeInt ha hr,p.pricePart ha hr,Wprice,← p.aW r]
  ring

end Profile

end Cert.Path
end

/-! ## MarkedCost -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


theorem γpos {α : ℝ} (ha : Params α) : 0 < γ α :=
  one_div_pos.mpr (add_pos zero_lt_one ha.pos)

theorem slopePos' {α u : ℝ} (ha : Params α) (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ φM α u := (slopePos ha.regular hu.1 hu.2).le

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def hinge (p : Profile) (α d u : ℝ) :=
  max 0 (φM α u*(d-p.Wbar u)+3/8*(d-u))

/-- Cost in the mass coordinate x. The integrand rewrites the blended marker
    after the substitution u=F(t). -/
def K (p : Profile) (α x : ℝ) :=
  γ α*x+p.a*(∫ u in (0:ℝ)..1, p.hinge α (x/p.a) u)

theorem cHinge (ha : Params α) (d : ℝ) : ContinuousOn (p.hinge α d) (Icc 0 1) :=
  continuousOn_const.sup (((slopeC ha).mul (continuousOn_const.sub p.barCont)).add
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))

theorem hingeInt (ha : Params α) (d : ℝ) :
    (∫ u in (0:ℝ)..1, p.hinge α d u) =
      (∫ u in (0:ℝ)..1, φM α u*max 0 (d-p.Wbar u))+
      3/8*(∫ u in (0:ℝ)..1, max 0 (d-u)) - actualGap α d p.Wbar := by
  let f := fun u => φM α u*max 0 (d-p.Wbar u)
  let g := fun u => 3/8*max 0 (d-u)
  have hf : IntervalIntegrable f volume 0 1 := unitInt
    ((slopeC ha).mul (continuousOn_const.sup (continuousOn_const.sub p.barCont)))
  have hg : IntervalIntegrable g volume 0 1 := unitInt
    (continuousOn_const.mul (continuousOn_const.sup (continuousOn_const.sub continuousOn_id)))
  have he : actualGap α d p.Wbar =
      (∫ u in (0:ℝ)..1, f u+g u-p.hinge α d u) := rfl
  rw [he,intervalIntegral.integral_sub (f:=fun u => f u+g u) (hf.add hg)
    (unitInt (p.cHinge ha d)),intervalIntegral.integral_add hf hg]
  unfold g f
  rw [intervalIntegral.integral_const_mul]
  ring

theorem KFormula (ha : Params α) (hr : 0 ≤ r) :
    p.K α (p.G r) = p.κ α r-p.a*actualGap α (p.W r) p.Wbar := by
  rw [K,← show p.W r = p.G r/p.a from rfl,p.hingeInt ha,intArea (p.Wn hr)]
  have h := p.integralPart ha hr
  unfold k₁ at h
  linarith only [h]

theorem KAt (ha : Params α) (hr : 0 ≤ r) :
    p.K α (p.b r) = p.κ α (p.cross r)-p.a*p.J α r := by
  have h := p.KFormula ha (p.crossN hr)
  rw [p.Gcross hr,p.Wcross hr] at h
  exact h

theorem KLow (ha : Params α) (hr : 0 ≤ r) : 0 ≤ p.K α r := by
  exact add_nonneg (mul_nonneg (γpos ha).le hr)
    (mul_nonneg p.ap.le (intervalIntegral.integral_nonneg zero_le_one
      (fun _ _ => le_max_left _ _)))

theorem Kupper (ha : Params α) (hr : 0 ≤ r) : p.K α (p.b r) ≤ p.κ α (p.cross r) := by
  rw [p.KAt ha hr]
  exact sub_le_self _ (mul_nonneg p.ap.le (ha.gapPos _ _))

theorem kCrossCap (ha : Params α) (hr : 0 ≤ r) :
    p.κ α (p.cross r) ≤ p.b r*p.P α r := by
  have h := p.belowP ha (p.crossN hr)
  rw [p.Gcross hr,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (p.incP ha _ _ (p.crossN hr) (p.crossU hr)) (p.bn hr))

theorem expGap (ha : Params α) (hr : 0 ≤ r) :
    p.a*p.J α r*v (p.b r*p.P α r) ≤ v (p.K α (p.b r))-p.σ α (p.cross r) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (p.a*p.J α r)) (p.sp α (p.cross r)).le
  have hy := mul_le_mul_of_nonneg_left (vDown (p.kCrossCap ha hr))
    (mul_nonneg p.ap.le (show 0 ≤ p.J α r from ha.gapPos _ _))
  rw [p.KAt ha hr]
  unfold σ v at *
  rw [neg_sub,sub_eq_add_neg (p.a*p.J α r),exp_add]
  linarith only [h,hy]

end Profile

end Cert.Path
end

/-! ## CostSlope -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


variable {α r : ℝ}
theorem mLimit (ha : Params α) : Tendsto (M α) atTop (𝓝 (1/α-3/8)) := by
  have h := ha.pos
  have hi := (tendsto_const_nhds (x:=(1:ℝ))).div
    ((tendsto_const_nhds (x:=1+α)).sub Fs.ending) (by linarith : (1+α)-1 ≠ 0)
  have hh : Tendsto (H₀ α) atTop (𝓝 (1/α)) := by
    rw [show 1+α-1 = α by ring] at hi
    exact hi.congr' (Eventually.of_forall (fun t => (hForm _ _).symm))
  simpa only [mul_one] using! hh.sub (Fs.ending.const_mul (3/8:ℝ))

theorem slopeEnd (ha : Params α) : piece (φM α) 1 = 1/α-3/8-γ α := by
  apply tendsto_nhds_unique (((cpiece (slopeC ha)).tendsto 1).comp Fs.ending)
  exact ((mLimit ha).sub_const _).congr' (eventually_atTop.2 ⟨0,fun _ ht => (slopeInt ha ht).symm⟩)

theorem fullSlope (ha : Params α) :
    (∫ u in (0:ℝ)..1, φM α u+3/8) = 1/α-γ α := by
  have hs := slopeEnd ha
  rw [pieceInt _ (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)] at hs
  rw [intervalIntegral.integral_add (unitInt (slopeC ha)) intervalIntegrable_const,
    hs,intervalIntegral.integral_const,smul_eq_mul]
  ring

namespace Profile

variable (p : Profile) {r s t α : ℝ}

theorem hingeSlope (ha : Params α) {u : ℝ} (hu : u ∈ Icc 0 1) (h : r ≤ s) :
    p.hinge α r u ≤ p.hinge α s u ∧
      p.hinge α s u-p.hinge α r u ≤ (φM α u+3/8)*(s-r) := by
  have hi := mul_nonneg (slopePos' ha hu) (sub_nonneg.mpr h)
  unfold hinge
  constructor
  · exact max_le_max le_rfl (by linarith only [hi,h])
  rw [sub_le_iff_le_add]
  exact max_le (add_nonneg (by linarith only [hi,h]) (le_max_left _ _))
    (by linarith only [le_max_right 0 (φM α u*(r-p.Wbar u)+3/8*(r-u))])

theorem Kinc (ha : Params α) (h : r ≤ s) : p.K α r ≤ p.K α s := by
  refine add_le_add (mul_le_mul_of_nonneg_left h (γpos ha).le)
    (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
      (unitInt (p.cHinge ha _)) (unitInt (p.cHinge ha _)) ?_) p.ap.le)
  exact fun _ hu => (p.hingeSlope ha hu (div_le_div_of_nonneg_right h p.ap.le)).1

theorem Kslope (ha : Params α) (h : r ≤ s) : p.K α s-p.K α r ≤ 1/α*(s-r) := by
  have hc : ContinuousOn (fun u => φM α u+3/8) (Icc 0 1) := (slopeC ha).add continuousOn_const
  have hh : (∫ u in (0:ℝ)..1, p.hinge α (s/p.a) u-p.hinge α (r/p.a) u) ≤
      ∫ u in (0:ℝ)..1, (φM α u+3/8)*(s/p.a-r/p.a) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((unitInt (p.cHinge ha _)).sub (unitInt (p.cHinge ha _))) ((unitInt hc).mul_const _) ?_
    exact fun _ hu => (p.hingeSlope ha hu (div_le_div_of_nonneg_right h p.ap.le)).2
  rw [intervalIntegral.integral_sub (unitInt (p.cHinge ha _)) (unitInt (p.cHinge ha _)),
    intervalIntegral.integral_mul_const,fullSlope ha] at hh
  have h₁ := mul_le_mul_of_nonneg_left hh p.ap.le
  rw [← sub_div,mul_left_comm p.a (1/α-γ α),mul_div_cancel₀ _ p.ap.ne'] at h₁
  unfold K
  linarith only [h₁]

theorem Kcont (ha : Params α) : Continuous (p.K α) := by
  have hp := one_div_pos.mpr ha.pos
  apply LipschitzWith.continuous (K:=⟨1/α,hp.le⟩)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr (p.Kinc ha h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact p.Kslope ha h
  · rw [abs_of_nonneg (sub_nonneg.mpr (p.Kinc ha h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact p.Kslope ha h

theorem Kzero (ha : Params α) : p.K α 0 = 0 := by
  have h := p.Kupper ha le_rfl
  rw [p.b0,p.cross0,p.k0] at h
  exact le_antisymm h (p.KLow ha le_rfl)

end Profile

end Cert.Path
end

/-! ## SplitPoint -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


theorem back_eq {f : ℝ → ℝ} (h : StrictMonoOn f (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    back f (f x) = x := by
  have ex : ∃ t, 0 ≤ t ∧ f t = f x := ⟨x,hx,rfl⟩
  rw [back,dif_pos ex]
  exact h.injOn ex.choose_spec.1 hx ex.choose_spec.2

theorem slopeExcept {f g : ℝ → ℝ} {x y : ℝ} (ks : List ℝ)
    (h₁ : ContinuousOn f (Icc x y)) (h₂ : ContinuousOn g (Icc x y))
    (hstart : f x ≤ g x) (hle : x ≤ y)
    (hd : ∀ t ∈ Ioo x y, t ∉ ks → ∃ d e, HasDerivAt f d t ∧ HasDerivAt g e t ∧ d ≤ e) :
    f y ≤ g y := by
  apply sub_nonneg.mp
  refine (sub_nonneg.mpr hstart).trans (exceptRise (f:=fun t => g t-f t) ks (h₂.sub h₁) hle ?_)
  intro t ht hk
  obtain ⟨d,e,h₃,h₄,h₅⟩ := hd t ht hk
  exact ⟨_,h₄.sub h₃,sub_nonneg.mpr h₅⟩

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def off (p : Profile) (r : ℝ) := 0 < r ∧ p.W r ≠ 1
def switch (p : Profile) := back p.W 1

theorem offSwitch (hr : 0 < r) (hk : r ∉ [p.switch]) : p.off r := by
  refine ⟨hr,fun h => hk ?_⟩
  simp only [List.mem_singleton,switch,← h,back_eq p.WStrict hr.le]

theorem pre (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) (hj : j.pre = true) :
    p.W r < 1 := lt_of_le_of_ne (hc.pre hj) h.2
theorem post (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) (hj : j.pre = false) :
    1 < p.W r := lt_of_le_of_ne (hc.post hj) h.2.symm

theorem dY (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) :
    HasDerivAt p.Y (preFactor j*p.w r) r := by
  unfold preFactor
  cases hj : j.pre
  · simp only [Bool.false_eq_true,if_false,zero_mul]
    refine (hasDerivAt_const r (1:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(p.cW.tendsto r).eventually (lt_mem_nhds (p.post h hc hj))] with x hx
    exact min_eq_right (show 1 < p.W x from hx).le
  · simp only [if_true,one_mul]
    refine (p.dW r).congr_of_eventuallyEq ?_
    filter_upwards [(p.cW.tendsto r).eventually (gt_mem_nhds (p.pre h hc hj))] with x hx
    exact min_eq_left (show p.W x < 1 from hx).le

def slopeP (p : Profile) (α r : ℝ) (j : Kind) := D₀ α r+3/8*(preFactor j*p.w r)
def Q (p : Profile) (α r : ℝ) (j : Kind) :=
  max 0 (p.slopeP α r j - p.P α r^2*(v r*p.h r))

theorem dP (ha : Params α) (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) :
    HasDerivAt (p.P α) (p.slopeP α r j) r :=
  (ha.mDeriv h.1.le).add ((p.dY h hc).const_mul _)

theorem slopeN (ha : Params α) (hr : 0 ≤ r) (j : Kind) : 0 ≤ p.slopeP α r j := by
  have hn : (0:ℝ) ≤ preFactor j := by unfold preFactor; split <;> norm_num
  exact add_nonneg (ha.dpos hr) (mul_nonneg (by norm_num) (mul_nonneg hn (p.wn hr)))

theorem dB (ha : Params α) (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) :
    HasDerivAt (p.B α)
      (p.σ α r*(p.slopeP α r j-p.P α r^2*(v r*p.h r))) r := by
  convert (p.ds ha h.1.le).mul (p.dP ha h hc) using 1 <;> try rfl
  ring

def seam (p : Profile) (f g : ℝ → ℝ) (r : ℝ) :=
  if p.W r ≤ 1 then f r else g r + (f p.switch-g p.switch)

theorem seamC {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ContinuousOn (p.seam f g) (Ici 0) := by
  have hq : Continuous (fun x => if p.W (max x 0) ≤ 1 then f (max x 0)
      else g (max x 0)+(f p.switch-g p.switch)) := by
    have hx : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
    apply Continuous.if_le (hf.comp hx) ((hg.comp hx).add continuous_const) (p.cW.comp hx)
      continuous_const
    intro t ht
    have he : p.switch = max t 0 := by
      unfold switch
      change p.W (max t 0) = 1 at ht
      rw [← ht,back_eq p.WStrict (le_max_right t 0)]
    simp [he]
  exact hq.continuousOn.congr fun t ht => by dsimp only;rw [max_eq_left (mem_Ici.mp ht)];rfl

theorem seamD {f g : ℝ → ℝ} {d e : ℝ} (h : p.off r)
    (hf : HasDerivAt f d r) (hg : HasDerivAt g e r) :
    HasDerivAt (p.seam f g) (if p.W r ≤ 1 then d else e) r := by
  split
  · rename_i hc
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [(p.cW.tendsto r).eventually
      (gt_mem_nhds (lt_of_le_of_ne hc h.2))] with x hx
    exact if_pos (show p.W x < 1 from hx).le
  · rename_i hc
    refine (hg.add_const (f p.switch-g p.switch)).congr_of_eventuallyEq ?_
    filter_upwards [(p.cW.tendsto r).eventually (lt_mem_nhds (lt_of_not_ge hc))] with x hx
    exact if_neg (not_le_of_gt hx)

end Profile

end Cert.Path
end

/-! ## Variation -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def nRate (p : Profile) (α : ℝ) (j : Kind) (r : ℝ) :=
  p.σ α r*max 0 (p.P α r^2*(v r*p.h r)-p.slopeP α r j)
def N (p : Profile) (α : ℝ) := p.seam (prim (p.nRate α .small)) (prim (p.nRate α .post))
def plus (p : Profile) (α t : ℝ) := p.B α t+p.N α t

theorem nC (ha : Params α) (j : Kind) : ContinuousOn (p.nRate α j) (Ici 0) :=
  (p.cs ha).continuousOn.mul (continuousOn_const.sup
    ((((p.cP ha).pow 2).mul (vc.mul p.ch).continuousOn).sub
      ((Dcont ha).add (continuousOn_const.mul (continuousOn_const.mul p.cw.continuousOn)))))

theorem nN (α r : ℝ) (j : Kind) : 0 ≤ p.nRate α j r :=
  mul_nonneg (p.sp _ _).le (le_max_left _ _)

theorem nU (ha : Params α) (hr : 0 ≤ r) (j : Kind) :
    p.nRate α j r ≤ 9*(v r*p.h r) := by
  refine (mul_le_of_le_one_left (le_max_left _ _) (p.su ha hr)).trans ?_
  have h := mul_nonneg (vp r).le (p.h0 hr)
  apply max_le (by positivity)
  apply (sub_le_self _ (p.slopeN ha hr j)).trans
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (p.PB ha hr).1 (p.PB ha hr).2 2).trans_eq (by norm_num)) h

theorem cN (ha : Params α) : ContinuousOn (p.N α) (Ici 0) :=
  p.seamC (primCont (p.nC ha _)) (primCont (p.nC ha _))
theorem cplus (ha : Params α) : ContinuousOn (p.plus α) (Ici 0) :=
  (p.cB ha).add (p.cN ha)
theorem N0 (α : ℝ) : p.N α 0 = 0 := by
  rw [N,seam,p.W0,if_pos zero_le_one,primZero]

theorem dN (ha : Params α) (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) :
    HasDerivAt (p.N α) (p.nRate α j r) r := by
  have hi := p.seamD h (primDeriv (p.nC ha .small) h.1.le) (primDeriv (p.nC ha .post) h.1.le)
  cases hj : j.pre
  · rw [if_neg (not_le_of_gt (p.post h hc hj))] at hi
    convert hi using 1 <;> try rfl
    rw [nRate,nRate,slopeP,slopeP,preFactor,hj]
    rfl
  · rw [if_pos (p.pre h hc hj).le] at hi
    convert hi using 1 <;> try rfl
    rw [nRate,nRate,slopeP,slopeP,preFactor,hj]
    rfl

theorem dplus (ha : Params α) (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) :
    HasDerivAt (p.plus α) (p.σ α r*p.Q α r j) r := by
  convert (p.dB ha h hc).add (p.dN ha h hc) using 1 <;> try rfl
  unfold Q nRate
  rcases le_total (p.slopeP α r j) (p.P α r^2*(v r*p.h r)) with e|e
  · rw [max_eq_left (sub_nonpos.mpr e),max_eq_right (sub_nonneg.mpr e)]
    ring
  · rw [max_eq_right (sub_nonneg.mpr e),max_eq_left (sub_nonpos.mpr e)]
    ring

theorem incN (ha : Params α) : Increasing (p.N α) := by
  intro s r hs hsr
  refine exceptRise [p.switch] ((p.cN ha).mono (fun _ h => hs.trans h.1)) hsr ?_
  intro t ht hk
  have h := p.offSwitch (hs.trans_lt ht.1) hk
  exact ⟨_,p.dN ha h (p.mode h.1.le).cap,p.nN _ _ _⟩
theorem incPlus (ha : Params α) : Increasing (p.plus α) := by
  intro s r hs hsr
  refine exceptRise [p.switch] ((p.cplus ha).mono (fun _ h => hs.trans h.1)) hsr ?_
  intro t ht hk
  have h := p.offSwitch (hs.trans_lt ht.1) hk
  exact ⟨_,p.dplus ha h (p.mode h.1.le).cap,mul_nonneg (p.sp _ _).le (le_max_left _ _)⟩

theorem Nn (ha : Params α) (hr : 0 ≤ r) : 0 ≤ p.N α r :=
  (p.N0 α).ge.trans (p.incN ha 0 r le_rfl hr)
theorem Nu (ha : Params α) (hr : 0 ≤ r) : p.N α r ≤ 9 := by
  apply le_trans (b:=9*p.G r) _ (mul_le_of_le_one_right (by norm_num)
    ((p.gu hr).trans p.μu).le)
  refine slopeExcept (g:=fun t => 9*p.G t) [p.switch]
    ((p.cN ha).mono (fun _ h => h.1)) (continuous_const.mul p.cG).continuousOn
    (by simp [p.N0,p.G0]) hr ?_
  intro t ht hk
  exact ⟨_,_,p.dN ha (p.offSwitch ht.1 hk) (p.mode ht.1.le).cap,
    (p.Gderiv t).const_mul _,p.nU ha ht.1.le _⟩

theorem plusN (ha : Params α) (hr : 0 ≤ r) : 0 ≤ p.plus α r :=
  add_nonneg (p.Bn ha hr) (p.Nn ha hr)
theorem plusU (ha : Params α) (hr : 0 ≤ r) : p.plus α r ≤ 12 := by
  unfold plus
  linarith only [p.Bu ha hr,p.Nu ha hr]

end Profile

end Cert.Path
end

/-! ## LagCredit -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

theorem lagLocal (ha : Params α) (ht : 0 ≤ t) (htr : t ≤ r) (j : Kind) :
    p.σ α r*(p.slopeP α t j-p.P α r^2*(v t*p.h t)) ≤ p.σ α t*p.Q α t j := by
  have h₁ := pow_le_pow_left₀ (p.PB ha ht).1 (p.incP ha t r ht htr) 2
  apply le_trans _ (mul_le_mul_of_nonneg_right (p.decS ha t r ht htr) (le_max_left _ _))
  exact mul_le_mul_of_nonneg_left (le_max_of_le_right
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h₁ (mul_nonneg (vp _).le (p.h0 ht)))))
    (p.sp α r).le

theorem lagComparison (ha : Params α) (hs : 0 ≤ s) (hsr : s ≤ r) :
    p.σ α r*(p.P α r-p.P α s-p.P α r^2*(p.G r-p.G s)) ≤ p.plus α r-p.plus α s := by
  rw [le_sub_iff_add_le]
  refine slopeExcept (f:=fun t => p.σ α r*(p.P α t-p.P α s-p.P α r^2*(p.G t-p.G s))+
    p.plus α s) [p.switch] ?_ ((p.cplus ha).mono (fun _ h => hs.trans h.1))
    (by simp) hsr ?_
  · exact (continuousOn_const.mul ((((p.cP ha).mono (fun _ h => hs.trans h.1)).sub
      continuousOn_const).sub (continuousOn_const.mul (p.cG.continuousOn.sub continuousOn_const)))).add
      continuousOn_const
  intro t ht hk
  have h := p.offSwitch (hs.trans_lt ht.1) hk
  have hc := (p.mode h.1.le).cap
  exact ⟨_,_,((((p.dP ha h hc).sub_const _).sub (((p.Gderiv t).sub_const _).const_mul
    (p.P α r^2))).const_mul (p.σ α r)).add_const _,p.dplus ha h hc,
    p.lagLocal ha h.1.le ht.2.le _⟩

def Δ (p : Profile) (α r : ℝ) (j : Kind) := max 0 (signedLag (model α) log (p.st r) j)

theorem lag (ha : Params α) {j : Kind} (hc : Cap j (p.st r)) (hr : 0 < r) :
    p.h r*p.σ α r*p.Δ α r j ≤ p.plus α r-p.plus α (p.cross r) := by
  rw [Δ,mul_max_of_nonneg _ _ (mul_pos (p.hp hr) (p.sp _ _)).le,mul_zero]
  refine max_le (sub_nonneg.mpr (p.incPlus ha _ _ (p.crossN hr.le) (p.crossU hr.le))) ?_
  apply le_trans _ (p.lagComparison ha (p.crossN hr.le) (p.crossU hr.le))
  rw [mul_comm (p.h r),mul_assoc]
  exact mul_le_mul_of_nonneg_left (p.Plag ha hc hr) (p.sp _ _).le

theorem compareFlux (ha : Params α) {j : Kind} (hc : Cap j (p.st r)) (hr : 0 < r) :
    p.z r*(1-p.l r)*p.B α (p.cross r) ≤
      (p.z r-v r)*(1-p.l r)*p.plus α (p.cross r)+v r*(1-p.l r)*p.plus α r-
        p.z r*(1-p.l r)*p.N α (p.R r)-v r*p.h r*(1-p.l r)*p.σ α r*p.Δ α r j := by
  have hl := sub_pos.mpr (p.lu r hr.le)
  have h₁ := mul_le_mul_of_nonneg_left
    (p.incN ha _ _ (p.R0 hr.le) (p.crossL hr.le)) (mul_pos (p.zp r) hl).le
  have h₂ := mul_le_mul_of_nonneg_left (p.lag ha hc hr) (mul_pos (vp r) hl).le
  unfold plus at *
  linarith only [h₁,h₂]

end Profile

end Cert.Path
end

/-! ## SquareCorner -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


theorem dposSq (x : ℝ) :
    HasDerivAt (fun t => (max 0 t)^2) (2*max 0 x) x := by
  rcases lt_trichotomy x 0 with e|e|e
  · rw [max_eq_left e.le,mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds e] with t ht
    simp [max_eq_left (show t < 0 from ht).le]
  · subst x
    rw [max_self,mul_zero]
    apply hasDerivWithinAt_univ.mp
    rw [← Iic_union_Ici (a:=(0:ℝ))]
    apply HasDerivWithinAt.union
    · refine (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr ?_ (by norm_num)
      intro t ht
      simp [max_eq_left (mem_Iic.mp ht)]
    · have hi : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
        simpa using! (hasDerivAt_id' (0:ℝ)).pow 2
      refine hi.hasDerivWithinAt.congr ?_ (by norm_num)
      intro t ht
      rw [max_eq_right (mem_Ici.mp ht)]
  · rw [max_eq_right e.le]
    have hi : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      simpa using! (hasDerivAt_id' x).pow 2
    refine hi.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds e] with t ht
    rw [max_eq_right (show 0 < t from ht).le]

theorem futureForm {w : ℝ} (y : ℝ) (hw : 0 < w) :
    future y w = y+w/2-(max 0 (y+w-1))^2/(2*w) := by
  rcases le_total (y+w) 1 with h|h
  · rw [futureSmall hw h,max_eq_left (sub_nonpos.mpr h)]
    field_simp
    ring
  · rw [futureLarge hw h,max_eq_right (sub_nonneg.mpr h)]
    field_simp
    ring

theorem drate {y w g c u : ℝ} (hw : 0 < w) (hu : 0 ≤ u)
    (hc : (1-c)*(w-g) = 0) :
    y+w/2-g^2/(2*w)-y ≤ c*w+(u-w)/2-
      (2*g*(c*w+(u-w))*(2*w)-g^2*(2*(u-w)))/(2*w)^2 := by
  field_simp
  linarith only [congrArg (fun x => w^2*x) hc,mul_nonneg hu (sq_nonneg (w-g))]

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def g (p : Profile) (t : ℝ) := max 0 (p.Y t+p.w t-1)
def futureY (p : Profile) (t : ℝ) := future (p.Y t) (p.w t)
def incoming (p : Profile) (t : ℝ) := v t*p.l t/p.a
def reserve (p : Profile) (α t : ℝ) := tm α t+3/8*(v t*p.futureY t)

theorem sg {j : Kind} (hc : Cap j (p.st r)) :
    (p.st r).g (model α) j = p.g r := by rw [State.g,p.sY hc,p.sw];rfl
theorem cg : Continuous p.g :=
  continuous_const.max ((p.cY.add p.cw).sub continuous_const)
theorem incomingN (hr : 0 ≤ r) : 0 ≤ p.incoming r :=
  div_nonneg (mul_nonneg (vp _).le (p.lp _ hr).le) p.ap.le

theorem dwIn (r : ℝ) : HasDerivAt p.w (p.incoming r-p.w r) r := by
  unfold incoming
  convert p.dw r using 1
  unfold w
  ring

theorem dg (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) :
    HasDerivAt (fun t => p.g t^2)
      (2*p.g r*(preFactor j*p.w r+(p.incoming r-p.w r))) r :=
  (dposSq _).comp r (((p.dY h hc).add (p.dwIn r)).sub_const 1)

theorem gw {j : Kind} (hc : Cap j (p.st r)) (hr : 0 ≤ r) :
    (1-(preFactor j:ℝ))*(p.w r-p.g r) = 0 := by
  unfold preFactor
  split
  · ring
  · rename_i hn
    have hw : 1 ≤ p.W r := hc.post (by simpa using hn)
    rw [g,Y,min_eq_right hw,add_comm,add_sub_cancel_right,max_eq_right (p.wn hr)]
    ring
end Profile

end Cert.Path
end

/-! ## FuturePath -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

theorem cfut : ContinuousOn p.futureY (Ioi 0) := by
  unfold futureY future
  have hi : Continuous (fun t => min (p.w t) (1-p.Y t)) :=
    p.cw.min (continuous_const.sub p.cY)
  exact (p.cY.add hi).continuousOn.sub (((hi.pow 2).continuousOn).div
    (continuous_const.mul p.cw).continuousOn fun _ ht => (mul_pos (by norm_num) (p.wp ht)).ne')

theorem fBounds (hr : 0 < r) : 0 ≤ p.futureY r ∧ p.futureY r ≤ 1 := by
  have h := futureBounds (p.wp hr) (p.Yu r)
  have hc := le_min (p.wp hr).le (sub_nonneg.mpr (p.Yu r))
  exact ⟨(add_nonneg (p.Yn hr.le) (mul_nonneg (by norm_num) hc)).trans h.1,h.2.1⟩

theorem dfut (h : p.off r) :
    ∃ d, HasDerivAt p.futureY d r ∧ p.futureY r-p.Y r ≤ d := by
  have hc := (p.mode h.1.le).cap
  have hp := p.wp h.1
  have hi := ((p.dY h hc).add ((p.dwIn r).div_const 2)).sub
    ((p.dg h hc).div ((p.dwIn r).const_mul 2) (mul_pos (by norm_num) hp).ne')
  refine ⟨_,hi.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds h.1] with t ht
    exact futureForm _ (p.wp ht)
  rw [futureY,futureForm _ hp]
  exact drate hp (p.incomingN h.1.le) (p.gw hc h.1.le)

theorem sT {j : Kind} (hc : Cap j (p.st r)) : T (model α) (p.st r) j = p.reserve α r := by
  rw [T,TModel,p.sRk,p.sY hc,p.sw]
  rfl

theorem cReserve (ha : Params α) : ContinuousOn (p.reserve α) (Ioi 0) :=
  ((tmCont ha).mono Ioi_subset_Ici_self).add
    (continuousOn_const.mul (vc.continuousOn.mul p.cfut))

theorem reserveB (ha : Params α) (hr : 0 < r) :
    0 ≤ p.reserve α r ∧ p.reserve α r ≤ 4*v r := by
  obtain ⟨h₀,h₁⟩ := tmBounds ha hr.le
  obtain ⟨a,b⟩ := p.fBounds hr
  have hv := vp r
  rw [reserve]
  refine ⟨by positivity,?_⟩
  linarith only [h₁,mul_le_of_le_one_right hv.le b,hv]

theorem dReserve (ha : Params α) (h : p.off r) :
    ∃ d, HasDerivAt (p.reserve α) d r ∧ -(v r*p.P α r) ≤ d := by
  obtain ⟨d,hd,hi⟩ := p.dfut h
  refine ⟨_,(tmDeriv ha h.1).add (((vDeriv r).mul hd).const_mul (3/8)),?_⟩
  unfold P
  linarith only [mul_le_mul_of_nonneg_left hi (vp r).le]

def leftOver (p : Profile) (α r : ℝ) := (1-p.σ α r)*p.reserve α r

theorem leftC (ha : Params α) : ContinuousOn (p.leftOver α) (Ioi 0) :=
  (continuous_const.sub (p.cs ha)).continuousOn.mul (p.cReserve ha)

theorem leftB (ha : Params α) (hr : 0 < r) :
    0 ≤ p.leftOver α r ∧ p.leftOver α r ≤ 4*v r ∧ p.leftOver α r ≤ 4*(1-p.σ α r) := by
  have hi := p.reserveB ha hr
  have hn := sub_nonneg.mpr (p.su ha hr.le)
  exact ⟨mul_nonneg hn hi.1,(mul_le_of_le_one_left hi.1
    (sub_le_self _ (p.sp _ _).le)).trans hi.2,(mul_le_mul_of_nonneg_left
      (hi.2.trans (mul_le_of_le_one_right (by norm_num) (vlt hr).le)) hn).trans_eq (mul_comm _ _)⟩

theorem dLeft (ha : Params α) (h : p.off r) :
    ∃ d, HasDerivAt (p.leftOver α) d r ∧
    v r*p.B α r ≤ v r*p.P α r-p.σ α r*p.P α r*(v r*p.h r)*p.reserve α r+d := by
  obtain ⟨d,hd,hi⟩ := p.dReserve ha h
  refine ⟨_,((p.ds ha h.1.le).const_sub 1).mul hd,?_⟩
  unfold B
  linarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (p.su ha h.1.le))]

theorem leftLimit (ha : Params α) : Tendsto (p.leftOver α) atTop (𝓝 0) := by
  have h := vLimit.const_mul (4:ℝ)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (eventually_gt_atTop 0 |>.mono fun _ ht => (p.leftB ha ht).1)
    (eventually_gt_atTop 0 |>.mono fun _ ht => (p.leftB ha ht).2.1)

theorem leftStart (ha : Params α) : Tendsto (p.leftOver α) (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub ((p.cs ha).tendsto 0)).const_mul (4:ℝ)
  rw [p.σ0,sub_self,mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds h)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (p.leftB ha ht).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (p.leftB ha ht).2.2

end Profile

end Cert.Path
end

/-! ## Transport -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def acct (p : Profile) (α : ℝ) := prim (fun t => v t*p.h t*p.plus α t)
def pay (p : Profile) (α : ℝ) := prim (fun t => v t*p.N α t)
def shift (p : Profile) (α r : ℝ) :=
  p.acct α (p.cross r)-p.acct α r+(p.pay α r-p.pay α (p.R r))-v r*p.h r*p.plus α r

theorem acctC (ha : Params α) : Continuous (p.acct α) :=
  primCont ((vc.mul p.ch).continuousOn.mul (p.cplus ha))
theorem acctD (ha : Params α) (hr : 0 ≤ r) :
    HasDerivAt (p.acct α) (v r*p.h r*p.plus α r) r :=
  primDeriv ((vc.mul p.ch).continuousOn.mul (p.cplus ha)) hr
theorem payC (ha : Params α) : Continuous (p.pay α) :=
  primCont (vc.continuousOn.mul (p.cN ha))
theorem payD (ha : Params α) (hr : 0 ≤ r) :
    HasDerivAt (p.pay α) (v r*p.N α r) r := primDeriv (vc.continuousOn.mul (p.cN ha)) hr

theorem shiftC (ha : Params α) : ContinuousOn (p.shift α) (Ici 0) :=
  ((((p.acctC ha).comp_continuousOn p.crossCont).sub (p.acctC ha).continuousOn).add
    ((p.payC ha).sub ((p.payC ha).comp p.cR)).continuousOn).sub
    ((vc.mul p.ch).continuousOn.mul (p.cplus ha))

theorem Rzero : p.R 0 = 0 := by rw [R,p.start,sub_zero]
theorem shift0 (α : ℝ) : p.shift α 0 = 0 := by simp [shift,p.cross0,p.Rzero,p.start]

theorem shiftU (ha : Params α) (hr : 0 ≤ r) : p.shift α r ≤ 9*p.z r := by
  have hA : p.acct α (p.cross r) ≤ p.acct α r := by
    refine rise (p.acctC ha).continuousOn (p.crossU hr) ?_
    intro t ht
    have h := (p.crossN hr).trans ht.1.le
    exact ⟨_,p.acctD ha h,mul_nonneg (mul_nonneg (vp _).le (p.h0 h)) (p.plusN ha h)⟩
  have hP : p.pay α r ≤ p.pay α (p.R r)+9*(p.z r-v r) := by
    refine slopeOrder (g:=fun t => p.pay α (p.R r)+9*(p.z r-v t))
      (p.payC ha).continuousOn
      (continuous_const.add (continuous_const.mul (continuous_const.sub vc))).continuousOn
      (by simp [z]) (p.rcap hr) ?_
    intro t ht
    have h := (p.R0 hr).trans ht.1.le
    refine ⟨_,_,p.payD ha h,(((vDeriv t).const_sub (p.z r)).const_mul 9).const_add _,?_⟩
    linarith only [mul_le_mul_of_nonneg_left (p.Nu ha h) (vp t).le]
  unfold shift
  linarith only [hA,hP,vp r,mul_nonneg (mul_nonneg (vp r).le (p.h0 hr)) (p.plusN ha hr)]

theorem acctCross (ha : Params α) (hr : 0 < r) :
    HasDerivAt (fun x => p.acct α (p.cross x))
      ((p.z r-v r)*(1-p.l r)*p.plus α (p.cross r)) r := by
  convert (p.acctD ha (p.crossN hr.le)).comp r (p.crossDeriv hr) using 1 <;> try rfl
  have h := p.hp (p.crossP hr)
  have hv := vp (p.cross r)
  field_simp

theorem shiftD (ha : Params α) (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) :
    ∃ d, HasDerivAt (p.shift α) d r ∧
    p.z r*(1-p.l r)*p.B α (p.cross r) ≤ d+v r*p.B α r+
      v r*p.h r*p.σ α r*(p.Q α r j-(1-p.l r)*p.Δ α r j) := by
  have hd := (((p.acctCross ha h.1).sub (p.acctD ha h.1.le)).add
    ((p.payD ha h.1.le).sub ((p.payD ha (p.R0 h.1.le)).comp r (p.dR r)))).sub
      (((vDeriv r).mul (p.dh r)).mul (p.dplus ha h hc))
  refine ⟨_,hd,?_⟩
  have he := p.compareFlux ha hc h.1
  simp only [Pi.mul_apply,z,plus] at he ⊢
  linarith only [he]

end Profile

end Cert.Path
end

/-! ## NativeLoad -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

/-- Density of the non-atomic part of the native load. -/
def rate (p : Profile) (α r : ℝ) :=
  v (p.h r)*p.l r/(p.prob r)^2*(1-v (p.K α (p.b r)))
def X (p : Profile) (α r : ℝ) := (1-p.σ α (p.cross r))/p.prob r
def terminal (p : Profile) (α : ℝ) := 1-v (p.K α p.μ)
def gain (p : Profile) (α r : ℝ) := v (p.h r+p.b r*p.P α r)*p.J α r/(p.w r*(p.prob r)^2)

theorem rateC (ha : Params α) : ContinuousOn (p.rate α) (Ioi 0) :=
  (((vc.comp p.ch).mul p.cl).continuousOn.div (p.cp.pow 2).continuousOn
    (fun _ ht => (sq_pos_of_pos (p.pp ht)).ne')).mul
    (continuous_const.sub (vc.comp ((p.Kcont ha).comp p.cb))).continuousOn
theorem rateN (ha : Params α) (hr : 0 < r) : 0 ≤ p.rate α r :=
  mul_nonneg (div_nonneg (mul_nonneg (vp _).le (p.lp r hr.le).le) (sq_nonneg _))
    (sub_nonneg.mpr ((vDown (p.KLow ha (p.bn hr.le))).trans_eq v0))

theorem XC (ha : Params α) : ContinuousOn (p.X α) (Ioi 0) :=
  (continuousOn_const.sub ((p.cs ha).comp_continuousOn
    (p.crossCont.mono Ioi_subset_Ici_self))).div p.cp.continuousOn (fun _ ht => (p.pp ht).ne')

theorem Xbound (ha : Params α) (hr : 0 < r) :
    0 ≤ p.X α r ∧ p.X α r ≤ 3*r*(1+p.h r) := by
  have hp := p.pp hr
  have hh := p.hp hr
  have hu : p.h r ≤ p.prob r*(1+p.h r) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (p.h r)) (vp (p.h r)).le
    rw [vrel] at h
    unfold prob
    linarith only [h]
  have hv : 1-v r ≤ r := by linarith only [vLower r]
  have hb := p.kCrossCap ha hr.le
  have hd := mul_le_mul_of_nonneg_left (p.PB ha hr.le).2 (p.bn hr.le)
  have he := (p.bG hr.le).trans (p.Gweight hr.le)
  have hg := mul_le_mul_of_nonneg_left hv hh.le
  have ht := mul_le_mul_of_nonneg_left hu hr.le
  exact ⟨div_nonneg (sub_nonneg.mpr (p.su ha (p.crossN hr.le))) hp.le,
    (div_le_iff₀ hp).mpr (by unfold σ;linarith only [vLower (p.κ α (p.cross r)),hb,hd,he,hg,ht])⟩

theorem Xstart (ha : Params α) : Tendsto (p.X α) (𝓝[>] 0) (𝓝 0) := by
  have h := ((continuous_id.tendsto (0:ℝ)).const_mul (3:ℝ)).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).add (p.ch.tendsto 0))
  simp only [id_eq,mul_zero,zero_mul] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds h)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (p.Xbound ha ht).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (p.Xbound ha ht).2

theorem terminalB (ha : Params α) (hr : 0 < r) : 1-v (p.K α (p.b r)) ≤ p.X α r := by
  have h := vDown (p.Kupper ha hr.le)
  have h₀ := (vDown (p.KLow ha (p.bn hr.le))).trans_eq v0
  have hp : p.prob r ≤ 1 := sub_le_self _ (vp _).le
  rw [X,le_div_iff₀ (p.pp hr)]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr h₀) hp).trans (sub_le_sub le_rfl h)

theorem terminalLimit (ha : Params α) :
    Tendsto (fun t => 1-v (p.K α (p.b t))) atTop (𝓝 (p.terminal α)) :=
  tendsto_const_nhds.sub ((vc.tendsto _).comp (((p.Kcont ha).tendsto _).comp p.bLimit))

theorem Scomp (ha : Params α) (hr : 0 < r) :
    HasDerivAt (fun x => p.σ α (p.cross x))
      (-(p.B α (p.cross r)*((p.z r-v r)*(1-p.l r)))) r := by
  convert (p.ds ha (p.crossN hr.le)).comp _ (p.crossDeriv hr) using 1 <;> try rfl
  have h := p.hp (p.crossP hr)
  have hv := vp (p.cross r)
  unfold B
  field_simp

theorem XD (ha : Params α) (hr : 0 < r) :
    HasDerivAt (p.X α)
      (p.z r*(1-p.l r)*p.B α (p.cross r)-
        v (p.h r)*p.l r/(p.prob r)^2*(1-p.σ α (p.cross r))) r := by
  convert ((p.Scomp ha hr).const_sub 1).div (p.dp r) (p.pp hr).ne' using 1 <;> try rfl
  have he : p.z r-v r = p.z r*p.prob r := by rw [prob,mul_sub,mul_one,p.identity]
  rw [he]
  have hp := p.pp hr
  field_simp

theorem rateD (ha : Params α) (hr : 0 < r) :
    ∃ d, HasDerivAt (p.X α) d r ∧ p.rate α r+d ≤
      p.z r*(1-p.l r)*p.B α (p.cross r)-v r*p.h r*p.l r*p.gain α r := by
  refine ⟨_,p.XD ha hr,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (p.expGap ha hr.le)
    (div_nonneg (mul_pos (vp (p.h r)) (p.lp _ hr.le)).le (sq_nonneg (p.prob r)))
  have h₂ : v r*p.h r*p.l r*p.gain α r =
      v (p.h r)*p.l r/(p.prob r)^2*(p.a*p.J α r*v (p.b r*p.P α r)) := by
    have hw := p.wp hr
    have hp := p.pp hr
    rw [gain,← p.aw r,vpAdd]
    field_simp
  rw [h₂,rate]
  linarith only [h₁]

end Profile

end Cert.Path
end

/-! ## BaseCost -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def mass (p : Profile) (r : ℝ) := (p.m₂ r-2*v r^2*p.h r)/(4*p.a)
def base (p : Profile) (α r : ℝ) := -tm α r-3/8*(v r*p.Y r)+3/8*p.mass r
def raw (p : Profile) (α r : ℝ) (j : Kind) :=
  flow (model α) log (p.st r) j (p.σ α r) (p.J α r) (p.l r)
def bulk (p : Profile) (α r : ℝ) :=
  p.shift α r+p.base α r+p.leftOver α r-p.X α r

theorem cMass : Continuous p.mass :=
  (p.cm₂.sub ((continuous_const.mul (vc.pow 2)).mul p.ch)).div_const _
theorem mass0 : p.mass 0 = 0 := by simp [mass,p.m₂0,p.start]
theorem massD (r : ℝ) : HasDerivAt p.mass (v r*p.w r) r := by
  convert ((p.dm₂ r).sub (((v₂deriv r).const_mul 2).mul (p.dh r))).div_const
    (4*p.a) using 1 <;> try rfl
  unfold w
  ring

theorem massLimit : Tendsto p.mass atTop (𝓝 (1/4)) := by
  have hi := (p.aLimit.sub ((vLimit.mul p.vhLimit).const_mul 2)).div_const (4*p.a)
  rw [zero_mul,mul_zero,sub_zero,show p.a/(4*p.a) = 1/4 by have h := p.ap;field_simp] at hi
  refine hi.congr' (Eventually.of_forall ?_)
  intro t
  unfold mass
  ring

theorem baseC (ha : Params α) : ContinuousOn (p.base α) (Ici 0) :=
  ((tmCont ha).neg.sub (continuous_const.mul (vc.mul p.cY)).continuousOn).add
    (continuous_const.mul p.cMass).continuousOn
theorem base0 (α : ℝ) : p.base α 0 = -tm α 0 := by simp [base,p.Y0,p.mass0]

theorem baseD (ha : Params α) (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) :
    HasDerivAt (p.base α)
      (v r*p.P α r+p.a*p.w r*loss (model α) (p.st r) j) r := by
  have hi := ((tmDeriv ha h.1).neg.sub (((vDeriv r).mul (p.dY h hc)).const_mul (3/8))).add
    ((p.massD r).const_mul (3/8))
  convert hi using 1 <;> try rfl
  rw [loss,preFactor,P,p.sa,p.sRk,vm]
  have hp := p.ap
  split <;> field_simp <;> ring

theorem baseLim (ha : Params α) : Tendsto (p.base α) atTop (𝓝 (3/8*(1/4))) := by
  have hY := p.WLimit.min (tendsto_const_nhds (x:=(1:ℝ)))
  have hh := ((tmLimit ha).neg.sub ((vLimit.mul hY).const_mul (3/8))).add
    (p.massLimit.const_mul (3/8))
  simpa only [neg_zero,zero_mul,mul_zero,sub_zero,zero_add] using! hh

theorem sgain (hr : 0 < r) {j : Kind} (hc : Cap j (p.st r)) :
    savingRate (model α) (p.st r) j (p.J α r) = p.gain α r := by
  rw [savingRate,p.sh,p.sd α hr,p.sP α hc,p.sa,p.ad,p.sw,p.sprob,vm]
  rfl

theorem snet {j : Kind} (hc : Cap j (p.st r)) :
    netFlow (model α) (p.st r) j = p.Q α r j-p.P α r*p.reserve α r := by
  have h : (p.st r).head (model α) = H₀ α r := headEq _ _
  have hi := p.sT (α:=α) hc
  unfold T at hi
  unfold netFlow
  dsimp only
  rw [hi,p.sP α hc,h,p.sRk,p.sw,p.sh,vm,Q,slopeP,D₀,preFactor]
  split <;> ring_nf

theorem rawEq (hr : 0 < r) {j : Kind} (hc : Cap j (p.st r)) :
    p.a*p.raw α r j = v r*p.h r*p.σ α r*(p.Q α r j-(1-p.l r)*p.Δ α r j)
      -p.σ α r*p.P α r*(v r*p.h r)*p.reserve α r-v r*p.h r*p.l r*p.gain α r-
        p.a*p.w r*loss (model α) (p.st r) j := by
  rw [raw,flow,firstRate,secondRate,p.sgain hr hc,p.snet hc,p.sw,← mul_assoc,p.aw,← p.aw r]
  unfold Δ
  ring

theorem bulkC (ha : Params α) : ContinuousOn (p.bulk α) (Ioi 0) :=
  ((((p.shiftC ha).add (p.baseC ha)).mono Ioi_subset_Ici_self).add (p.leftC ha)).sub
    (p.XC ha)

theorem bulkD (ha : Params α) (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) :
    ∃ d, HasDerivAt (p.bulk α) d r ∧ p.rate α r ≤ d+p.a*p.raw α r j := by
  obtain ⟨_,h₁,b₁⟩ := p.shiftD ha h hc
  obtain ⟨_,h₂,b₂⟩ := p.dLeft ha h
  obtain ⟨_,h₃,b₃⟩ := p.rateD ha h.1
  refine ⟨_,((h₁.add (p.baseD ha h hc)).add h₂).sub h₃,?_⟩
  rw [p.rawEq h.1 hc]
  linarith only [b₁,b₂,b₃]

end Profile

end Cert.Path
end

/-! ## Integrated -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


variable {f g : ℝ → ℝ} {a b : ℝ}

theorem slopeIntegral (k : List ℝ) (hf : ContinuousOn f (Ioi 0))
    (hg : ContinuousOn g (Ioi 0))
    (hd : ∀ r, 0 < r → r ∉ k → ∃ d, HasDerivAt g d r ∧ f r ≤ d)
    (ha : 0 < a) (hab : a ≤ b) : (∫ r in Ioc a b, f r) ≤ g b-g a := by
  have h₁ : ContinuousOn f (Icc a b) := hf.mono fun _ h => ha.trans_le h.1
  have h₂ : ContinuousOn (fun x => ∫ r in a..x, f r) (Icc a b) := by
    rw [← uIcc_of_le hab]
    apply continuousOn_primitive_interval
    rw [uIcc_of_le hab]
    exact h₁.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab]
  refine slopeExcept (g:=fun x => g x-g a) k h₂
    ((hg.mono (fun _ h => ha.trans_le h.1)).sub continuousOn_const) (by simp) hab ?_
  intro t ht hk
  have ht₀ := ha.trans ht.1
  obtain ⟨d,hi,he⟩ := hd t ht₀ hk
  refine ⟨f t,d,integral_hasDerivAt_right ?_ (hf.stronglyMeasurableAtFilter isOpen_Ioi _ ht₀)
    (hf.continuousAt (Ioi_mem_nhds ht₀)),hi.sub_const _,he⟩
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht.1.le]
  exact h₁.mono (Icc_subset_Icc le_rfl ht.2.le)

def lo (n : ℕ) : ℝ := 1/(n+1)
def hi (n : ℕ) : ℝ := n+1
def wd (n : ℕ) := Ioc (lo n) (hi n)
theorem lop (n : ℕ) : 0 < lo n := by unfold lo;positivity
theorem leHi (n : ℕ) : lo n ≤ hi n := by
  have h : 1 ≤ hi n := by unfold hi;exact le_add_of_nonneg_left (by positivity)
  exact (one_div_le_one_div_of_le zero_lt_one h).trans (by rwa [div_one])
theorem loLim : Tendsto lo atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall lop⟩
theorem hiLim : Tendsto hi atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem windows : AECover (volume.restrict (Ioi (0:ℝ))) atTop wd := by
  refine ⟨?_,fun _ => measurableSet_Ioc⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h := tendsto_nhdsWithin_iff.mp loLim
  exact (h.1.eventually (gt_mem_nhds (mem_Ioi.mp hr))).and
    (hiLim.eventually (eventually_ge_atTop r))

theorem restrictW (n : ℕ) : (volume.restrict (Ioi (0:ℝ))).restrict (wd n) =
    volume.restrict (wd n) := by
  rw [Measure.restrict_restrict (show MeasurableSet (wd n) from measurableSet_Ioc),
    inter_eq_self_of_subset_left (show wd n ⊆ Ioi 0 from fun _ h => (lop n).trans h.1)]

theorem integrate (k : List ℝ) (hf : ContinuousOn f (Ioi 0))
    (hn : ∀ r, 0 < r → 0 ≤ f r) (hg : ContinuousOn g (Ioi 0))
    (hd : ∀ r, 0 < r → r ∉ k → ∃ d, HasDerivAt g d r ∧ f r ≤ d)
    (h₀ : Tendsto g (𝓝[>] 0) (𝓝 a)) {u : ℝ → ℝ}
    (hgu : ∀ᶠ r in atTop, g r ≤ u r) (hU : Tendsto u atTop (𝓝 b)) :
    IntegrableOn f (Ioi 0) ∧ (∫ r in Ioi 0, f r) ≤ b-a := by
  have hh := (hU.comp hiLim).sub (h₀.comp loLim)
  have he : ∀ᶠ n in atTop,
      (∫ r in wd n, f r ∂volume.restrict (Ioi 0)) ≤ u (hi n)-g (lo n) := by
    filter_upwards [hiLim.eventually hgu] with n h
    rw [restrictW]
    exact (slopeIntegral k hf hg hd (lop n) (leHi n)).trans (sub_le_sub h le_rfl)
  have hi' : Integrable f (volume.restrict (Ioi 0)) := by
    obtain ⟨c,hc⟩ := hh.isBoundedUnder_le
    refine windows.integrable_of_integral_norm_bounded c ?_ ?_
    · intro n
      rw [IntegrableOn,restrictW]
      have hc : ContinuousOn f (Icc (lo n) (hi n)) := hf.mono
        (fun _ h => (lop n).trans_le h.1)
      exact (hc.integrableOn_Icc (μ:=volume)).mono_set Ioc_subset_Icc_self
    · filter_upwards [he,hc] with n h₁ h₂
      refine le_trans (le_of_eq ?_) (h₁.trans h₂)
      apply setIntegral_congr_fun (show MeasurableSet (wd n) from measurableSet_Ioc)
      intro r hr
      exact (Real.norm_eq_abs _).trans (abs_of_nonneg (hn r ((lop n).trans hr.1)))
  exact ⟨hi',le_of_tendsto_of_tendsto (windows.integral_tendsto_of_countably_generated hi') hh he⟩

end Cert.Path
end

/-! ## LoadProof -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

/-- The non-atomic integral plus the terminal atom of unit mass. -/
def Load (p : Profile) (α : ℝ) := (∫ r in Ioi 0, p.rate α r)+p.terminal α

theorem startLimit (ha : Params α) : Tendsto (p.bulk α) (𝓝[>] 0) (𝓝 (-tm α 0)) := by
  have h := ((p.shiftC ha).add (p.baseC ha)) 0 self_mem_Ici
  have h₁ := ((h.mono Ioi_subset_Ici_self).tendsto.add (p.leftStart ha)).sub (p.Xstart ha)
  simpa only [Pi.add_apply,p.shift0,p.base0,zero_add,add_zero,sub_zero] using! h₁

def upper (p : Profile) (α r : ℝ) :=
  9*p.z r+p.base α r+p.leftOver α r-(1-v (p.K α (p.b r)))

theorem bulkU (ha : Params α) (hr : 0 < r) : p.bulk α r ≤ p.upper α r :=
  sub_le_sub (add_le_add (add_le_add (p.shiftU ha hr.le) le_rfl) le_rfl) (p.terminalB ha hr)
theorem upperLim (ha : Params α) :
    Tendsto (p.upper α) atTop (𝓝 (3/8*(1/4)-p.terminal α)) := by
  simpa only [mul_zero,zero_add,add_zero] using!
    ((((p.zLimit.const_mul 9).add (p.baseLim ha)).add (p.leftLimit ha)).sub (p.terminalLimit ha))

/-- An integrated upper bound for the residual, normalised by the individual weight. -/
structure Control (p : Profile) (α : ℝ) (e : ℝ → ℝ) (k : List ℝ) : Prop where
  cont : ContinuousOn e (Ioi 0)
  start : Tendsto e (𝓝[>] 0) (𝓝 0)
  deriv : ∀ r, p.off r → r ∉ k →
    ∃ d, HasDerivAt e d r ∧ p.raw α r (p.kind r) ≤ d
  finish : ∃ (u : ℝ → ℝ) (b : ℝ), (∀ᶠ r in atTop, e r ≤ u r) ∧
    Tendsto u atTop (𝓝 b) ∧ b ≤ -(1/2000)

theorem controlled (ha : Params α) (h : Mean α) {e : ℝ → ℝ} {k : List ℝ}
    (he : Control p α e k) :
    IntegrableOn (p.rate α) (Ioi 0) ∧ p.Load α ≤ 1-p.a/2000 := by
  let g : ℝ → ℝ := fun t => p.bulk α t+p.a*e t
  obtain ⟨u,b,h₁,h₂,h₃⟩ := he.finish
  have hc : ContinuousOn g (Ioi 0) := (p.bulkC ha).add (continuousOn_const.mul he.cont)
  have hd : ∀ r, 0 < r → r ∉ p.switch::k →
      ∃ d, HasDerivAt g d r ∧ p.rate α r ≤ d := by
    intro r hr hk
    have ho := p.offSwitch hr (by simpa using (show r ≠ p.switch from
      fun e => hk (List.mem_cons.mpr (Or.inl e))))
    obtain ⟨d,hd,hl⟩ := he.deriv r ho (fun hh => hk (List.mem_cons_of_mem _ hh))
    obtain ⟨d₀,hi,hb⟩ := p.bulkD ha ho (p.mode hr.le).cap
    exact ⟨_,hi.add (hd.const_mul _),hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl p.ap.le))⟩
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (-tm α 0)) := by
    simpa only [mul_zero,add_zero] using (p.startLimit ha).add (he.start.const_mul p.a)
  have hu : ∀ᶠ t in atTop, g t ≤ p.upper α t+p.a*u t := by
    filter_upwards [h₁,eventually_gt_atTop (0:ℝ)] with t ht ht'
    exact add_le_add (p.bulkU ha ht') (mul_le_mul_of_nonneg_left ht p.ap.le)
  obtain ⟨hi,hh⟩ := integrate (p.switch::k) (p.rateC ha) (fun _ hx => p.rateN ha hx)
    hc hd hg hu ((p.upperLim ha).add (h₂.const_mul p.a))
  refine ⟨hi,?_⟩
  unfold Load
  rw [h] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left h₃ p.ap.le]

end Profile

end Cert.Path
end

/-! ## Coordinates -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def χ (r : ℝ) := 6*v r/(1+6*v r)
def U (p : Profile) (r : ℝ) := p.h r/(1+p.h r)
def L (p : Profile) (r : ℝ) := p.w r/(1+p.w r)

def dχ (r : ℝ) := -χ r*(1-χ r)
def dy (p : Profile) (r : ℝ) (j : Kind) := preFactor j*p.w r
def du (p : Profile) (r : ℝ) := p.U r*(1-p.U r)*p.l r/p.h r
def dl (p : Profile) (r : ℝ) := p.L r*(1-p.L r)*(p.l r/p.h r-1)
def dwgt (p : Profile) (r : ℝ) := p.w r*(p.l r/p.h r-1)

theorem sX (α r : ℝ) : (p.st r).X (model α) = χ r := rfl
theorem sU (r : ℝ) : (p.st r).U = p.U r := by rw [State.U,p.sh];rfl
theorem sL (α r : ℝ) : (p.st r).L (model α) = p.L r := by rw [State.L,p.sw];rfl

theorem χden (r : ℝ) : 0 < 1+6*v r := add_pos zero_lt_one (mul_pos (by norm_num) (vp _))
theorem Uden (hr : 0 ≤ r) : 0 < 1+p.h r := add_pos_of_pos_of_nonneg zero_lt_one (p.h0 hr)
theorem Lden (hr : 0 ≤ r) : 0 < 1+p.w r := add_pos_of_pos_of_nonneg zero_lt_one (p.wn hr)
theorem χc : Continuous χ := (continuous_const.mul vc).div
  (continuous_const.add (continuous_const.mul vc)) (fun t => (χden t).ne')
theorem Uc : ContinuousOn p.U (Ici 0) :=
  p.ch.continuousOn.div (continuous_const.add p.ch).continuousOn (fun _ ht => (p.Uden ht).ne')
theorem Lc : ContinuousOn p.L (Ici 0) :=
  p.cw.continuousOn.div (continuous_const.add p.cw).continuousOn (fun _ ht => (p.Lden ht).ne')

theorem χD (r : ℝ) : HasDerivAt χ (dχ r) r := by
  have hi := (vDeriv r).const_mul 6
  convert hi.div (hi.const_add 1) (χden r).ne' using 1 <;> try rfl
  unfold dχ χ
  have h := χden r
  field_simp
  ring

theorem wForm (hr : 0 < r) : p.incoming r-p.w r = p.dwgt r := by
  have h := p.hp hr
  have a := p.ap
  unfold dwgt incoming w
  field_simp

theorem wD (hr : 0 < r) : HasDerivAt p.w (p.dwgt r) r := by
  rw [← p.wForm hr];exact p.dwIn _

theorem uD (hr : 0 < r) : HasDerivAt p.U (p.du r) r := by
  have h := p.hp hr
  have hh := p.Uden hr.le
  convert (p.dh r).div ((p.dh r).const_add 1) hh.ne' using 1 <;> try rfl
  unfold du U
  field_simp

theorem lD (hr : 0 < r) : HasDerivAt p.L (p.dl r) r := by
  have h := p.hp hr
  have hh := p.Lden hr.le
  convert (p.wD hr).div ((p.wD hr).const_add 1) hh.ne' using 1 <;> try rfl
  unfold dl L dwgt
  field_simp

theorem χLimit : Tendsto χ atTop (𝓝 0) := by
  have h₀ := vLimit.const_mul (6:ℝ)
  have hi := h₀.div ((tendsto_const_nhds (x:=(1:ℝ))).add h₀) (by norm_num)
  simpa only [mul_zero,zero_div] using! hi
theorem YLimit : Tendsto p.Y atTop (𝓝 (min (p.μ/p.a) 1)) := p.WLimit.min tendsto_const_nhds

theorem gSize (hr : 0 ≤ r) : 0 ≤ p.g r^2/p.h r ∧ p.g r^2/p.h r ≤ v r*p.w r/p.a := by
  refine ⟨div_nonneg (sq_nonneg _) (p.h0 hr),?_⟩
  have hi : p.g r ≤ p.w r :=
    max_le (p.wn hr) (by linarith only [p.Yu r])
  rcases hr.eq_or_lt with e|e
  · simp [← e,p.w0,p.start]
  apply (div_le_iff₀ (p.hp e)).mpr
  apply le_trans (pow_le_pow_left₀ (show 0 ≤ p.g r from le_max_left _ _) hi 2)
  rw [sq,div_mul_eq_mul_div,mul_right_comm, mul_div_assoc]
  unfold w
  exact le_of_eq (by ring)

theorem gStart : Tendsto (fun t => p.g t^2/p.h t) (𝓝[>] 0) (𝓝 0) := by
  have h := ((vc.mul p.cw).tendsto 0).div_const p.a
  simp only [Pi.mul_apply,p.w0,mul_zero,zero_div] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds h)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (p.gSize (mem_Ioi.mp ht).le).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (p.gSize (mem_Ioi.mp ht).le).2

theorem gEnd : Tendsto (fun t => p.g t^2/p.h t) atTop (𝓝 0) := by
  have h := (vLimit.mul p.wLimit).div_const p.a
  rw [zero_mul,zero_div] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (p.gSize ht).1
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (p.gSize ht).2

end Profile

end Cert.Path
end

/-! ## PotentialPath -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def pot (p : Profile) (f : ℝ → Data ℝ) (t : ℝ) :=
  p.w t*(f t).b+χ t*p.Y t*(f t).a-(f t).q*(p.g t^2/p.h t)
def dA (p : Profile) (d : Data ℝ) (r : ℝ) (j : Kind) :=
  d.ax*dχ r+d.ay*p.dy r j
def dBpoly (p : Profile) (d : Data ℝ) (r : ℝ) (j : Kind) :=
  d.bx*dχ r+d.by'*p.dy r j+d.bu*p.du r+d.bl*p.dl r

/-- Coefficients along the path. The first polynomial depends on X,Y only. -/
structure Fits (p : Profile) (f : ℝ → Data ℝ) : Prop where
  ca : ContinuousOn (fun t => (f t).a) (Ici 0)
  cb : ContinuousOn (fun t => (f t).b) (Ici 0)
  cq : ContinuousOn (fun t => (f t).q) (Ici 0)
  da : ∀ r j, p.off r → Cap j (p.st r) →
    HasDerivAt (fun t => (f t).a) (p.dA (f r) r j) r
  db : ∀ r j, p.off r → Cap j (p.st r) →
    HasDerivAt (fun t => (f t).b) (p.dBpoly (f r) r j) r
  dq : ∀ r j, p.off r → Cap j (p.st r) →
    HasDerivAt (fun t => (f t).q) ((f r).qy*p.dy r j) r

theorem potEq (α : ℝ) (f : ℝ → Data ℝ) {j : Kind} (hc : Cap j (p.st r)) :
    p.pot f r = (f r).potential (model α) (p.st r) j := by
  rw [Data.potential,p.sw,p.sX,p.sY hc,p.sg hc,p.sh,pot,mul_div_assoc]

variable {f : ℝ → Data ℝ}
theorem potC (hf : Fits p f) : ContinuousOn (p.pot f) (Ioi 0) := by
  have h₁ := hf.ca.mono Ioi_subset_Ici_self
  have h₂ := hf.cb.mono Ioi_subset_Ici_self
  have h₃ := hf.cq.mono Ioi_subset_Ici_self
  exact ((p.cw.continuousOn.mul h₂).add ((χc.mul p.cY).continuousOn.mul h₁)).sub
    (h₃.mul ((p.cg.pow 2).continuousOn.div p.ch.continuousOn (fun _ ht => (p.hp ht).ne')))

theorem potStart (hf : Fits p f) : Tendsto (p.pot f) (𝓝[>] 0) (𝓝 0) := by
  have h₁ := ((hf.ca 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
  have h₂ := ((hf.cb 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
  have h₃ := ((hf.cq 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
  have hw := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) (p.cw.tendsto 0)
  have hx := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) ((χc.mul p.cY).tendsto 0)
  simpa only [p.w0,Pi.mul_apply,p.Y0,zero_mul,mul_zero,add_zero,sub_zero] using!
    ((hw.mul h₂).add (hx.mul h₁)).sub (h₃.mul p.gStart)

set_option maxHeartbeats 600000 in
theorem potD (α : ℝ) (hf : Fits p f) (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) :
    HasDerivAt (p.pot f) ((f r).prime (model α) (p.st r) j (p.l r)) r := by
  have h₀ := p.dg h hc
  rw [p.wForm h.1] at h₀
  have hh := p.hp h.1
  have hd := (((p.wD h.1).mul (hf.db _ _ h hc)).add
    (((χD r).mul (p.dY h hc)).mul (hf.da _ _ h hc))).sub
      ((hf.dq _ _ h hc).mul (h₀.div (p.dh r) hh.ne'))
  convert hd using 1 <;> try rfl
  simp only [Data.prime,dA,dBpoly,dy,dχ,du,dl,dwgt,p.sX,p.sY hc,p.sw,p.sg hc,p.sh,p.sU,p.sL,
    Pi.mul_apply,Pi.div_apply]
  field_simp
  ring

end Profile

end Cert.Path
end

/-! ## SmallPath -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def lite (p : Profile) (t : ℝ) : Data ℝ :=
  let y := p.Y t
  let b := -3/1000-76/1000*y
  let a := 45/1000-191/1000*χ t
  ⟨(1-y)*a,(1-y)*(-191/1000),-a,(1-y)*b,0,-b-76/1000*(1-y),0,0,
    (75/1000)*y^2,(150/1000)*y,1570/1000,bernstein y⟩

theorem liteEq (α : ℝ) {j : Kind} (hc : Cap j (p.st r)) :
    p.lite r = fixed (model α) (p.st r) j := by
  rw [fixed,p.sY hc,p.sX]
  rfl

theorem liteFits : Fits p p.lite := by
  have hx := χc
  have hy := p.cY
  constructor
  · exact ((continuous_const.sub hy).mul
      (continuous_const.sub (continuous_const.mul hx))).continuousOn
  · exact ((continuous_const.sub hy).mul
      (continuous_const.sub (continuous_const.mul hy))).continuousOn
  · exact (continuous_const.mul (hy.pow 2)).continuousOn
  · intro r j hr hc
    have hd := ((p.dY hr hc).const_sub 1).mul (((χD r).const_mul (191/1000)).const_sub (45/1000))
    convert hd using 1 <;> try rfl
    simp only [lite,dA,dy]
    ring
  · intro r j hr hc
    have hd := ((p.dY hr hc).const_sub 1).mul
      (((p.dY hr hc).const_mul (76/1000)).const_sub (-3/1000))
    convert hd using 1 <;> try rfl
    simp only [lite,dBpoly,dy]
    ring
  · intro r j hr hc
    convert ((p.dY hr hc).pow 2).const_mul (75/1000) using 1 <;> try rfl
    simp only [lite,dy]
    norm_num
    ring

theorem liteEnd : Tendsto (p.pot p.lite) atTop (𝓝 0) := by
  have hy := p.YLimit
  have ha := ((tendsto_const_nhds (x:=(1:ℝ))).sub hy).mul
    ((tendsto_const_nhds (x:=(45/1000:ℝ))).sub (χLimit.const_mul (191/1000)))
  have hb := ((tendsto_const_nhds (x:=(1:ℝ))).sub hy).mul
    ((tendsto_const_nhds (x:=(-3/1000:ℝ))).sub (hy.const_mul (76/1000)))
  have hq := (hy.pow 2).const_mul (75/1000)
  simpa only [zero_mul,mul_zero,add_zero,sub_zero] using!
    ((p.wLimit.mul hb).add ((χLimit.mul hy).mul ha)).sub (hq.mul p.gEnd)

theorem smallSign (ha : Params α) (h : Mean α) (ok : accepted makeTable = true)
    (hw : p.a ≤ 1/500) (hr : 0 < r) :
    p.raw α r (p.kind r) ≤
      (p.lite r).bound (model α) (p.st r) (p.kind r) (p.l r) + remainder (model α) (p.st r) := by
  have hc := (p.mode hr.le).cap
  rw [p.liteEq α hc]
  have hs := p.reach α hr
  exact uniformSmall ok hs ha.smooth hc (p.alive ha h hc hr) (ha.gapPos _ _) hw
    (fun _ => ha.inputs ok hs) (p.lp _ hr.le).le (p.lu _ hr.le).le

end Profile

end Cert.Path
end

/-! ## JetPath -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def point (p : Profile) (t : ℝ) := Panel.center (χ t) (p.Y t) (p.U t) (p.L t)
def velocity (p : Profile) (r : ℝ) (j : Kind) : Four ℝ := ⟨dχ r,p.dy r j,p.du r,p.dl r⟩
def lin (q : Horner) (u d : Four ℝ) :=
  q.partialD u .x*d.x+q.partialD u .y*d.y+q.partialD u .h*d.h+q.partialD u .l*d.l

theorem pointC (i : Dir) : ContinuousOn (fun t => (p.point t).atD i) (Ici 0) := by
  cases i
  · exact χc.continuousOn.sub continuousOn_const
  · exact p.cY.continuousOn.sub continuousOn_const
  · exact p.Uc.sub continuousOn_const
  · exact p.Lc.sub continuousOn_const

theorem pointD (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) (i : Dir) :
    HasDerivAt (fun t => (p.point t).atD i) ((p.velocity r j).atD i) r := by
  cases i
  · exact (χD r).sub_const (1/2)
  · exact (p.dY h hc).sub_const (1/2)
  · exact (p.uD h.1).sub_const (1/8)
  · exact (p.lD h.1).sub_const (1/2)

theorem hornerC (q : Horner) : ContinuousOn (fun t => q.value (p.point t)) (Ici 0) := by
  induction q with
  | num n => exact continuousOn_const
  | arm i _ _ u v => exact u.add ((p.pointC i).mul v)

theorem linearArm (i : Dir) (q g : Horner) (u d : Four ℝ) :
    lin (.arm i q g) u d = lin q u d + (d.atD i*g.value u+u.atD i*lin g u d) := by
  cases i <;> simp [lin,Horner.partialD,Four.atD] <;> ring

theorem hornerD (h : p.off r) {j : Kind} (hc : Cap j (p.st r)) (q : Horner) :
    HasDerivAt (fun t => q.value (p.point t)) (lin q (p.point r) (p.velocity r j)) r := by
  induction q with
  | num n =>
    simp only [lin,Horner.partialD,zero_mul,add_zero]
    exact hasDerivAt_const _ (val n)
  | arm i q g u v =>
    rw [linearArm]
    exact u.add ((p.pointD h hc i).mul v)

theorem penC (f : Panel) : Continuous (fun y : ℝ => f.pen y) := by
  unfold Panel.pen
  fun_prop

theorem penD (f : Panel) (x : ℝ) : HasDerivAt (fun y : ℝ => f.pen y) (f.penD x) x := by
  have h := hasDerivAt_id' x
  have hd := (h.mul_const (val f.q3)).const_add (val f.q2)
  convert (h.mul ((h.mul hd).const_add (val f.q1))).const_add (val f.q0) using 1 <;> try rfl
  simp only [Panel.penD,Pi.mul_apply]
  ring

def big (p : Profile) (f : Panel) (t : ℝ) : Data ℝ :=
  let u := p.point t
  ⟨f.a.value u,f.a.partialD u .x,f.a.partialD u .y,
    f.b.value u,f.b.partialD u .x,f.b.partialD u .y,
    f.b.partialD u .h,f.b.partialD u .l,f.pen (p.Y t),f.penD (p.Y t),
    val f.η,f.charge (p.Y t-1/2)⟩

theorem bigEq (α : ℝ) (f : Panel) {j : Kind} (hc : Cap j (p.st r)) :
    p.big f r = panelData f (model α) (p.st r) j := by
  rw [panelData,p.sX,p.sU,p.sL,p.sY hc]
  rfl

def Arity (f : Panel) := ∀ v : Four ℝ, f.a.partialD v .h = 0 ∧ f.a.partialD v .l = 0

theorem bigFits {f : Panel} (hf : Arity f) : Fits p (p.big f) := by
  refine ⟨p.hornerC _,p.hornerC _,((penC f).comp p.cY).continuousOn,?_,?_,?_⟩
  · intro r j h hc
    have hd := p.hornerD h hc f.a
    rw [lin,(hf _).1,(hf _).2,zero_mul,zero_mul,add_zero,add_zero] at hd
    exact hd
  · exact fun _ _ h hc => p.hornerD h hc f.b
  · exact fun _ _ h hc => (penD f _).comp _ (p.dY h hc)

theorem bigSign (ha : Params α) (h : Mean α) (ok : verify make panels = true)
    (hw : 1/500 ≤ p.a) :
    ∃ f, f.Good ℝ ∧ Arity f ∧ ∀ r, 0 < r → r ≤ 24 →
      p.raw α r (p.kind r) ≤ (p.big f r).bound (model α) (p.st r) (p.kind r) (p.l r) := by
  obtain ⟨f,_,hg,hf,hb⟩ := uniformLarge ok ha.smooth hw p.au.le
  refine ⟨f,hg,hf,?_⟩
  intro r hr hr'
  have hm := p.mode hr.le
  rw [p.bigEq α f hm.cap]
  exact hb _ _ _ _ _ rfl ((p.reach α hr).large hw hr') hm (p.alive ha h hm.cap hr)
    (p.Js ha hr) (p.lp _ hr.le).le (p.lu _ hr.le).le

end Profile

end Cert.Path
end

/-! ## Allowance -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


/-- The allowance in the centred coordinate z = Y-1/2. -/
structure Charge where
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  c₄ : ℝ
  c₅ : ℝ
  c₆ : ℝ

namespace Charge
def eval (f : Charge) (x : ℝ) :=
  let z := x-1/2
  f.c₀+z*(f.c₁+z*(f.c₂+z*(f.c₃+z*(f.c₄+z*(f.c₅+z*f.c₆)))))

def integral (f : Charge) (x : ℝ) :=
  let z := x-1/2
  f.c₀*z+(f.c₁/2)*z^2+(f.c₂/3)*z^3+(f.c₃/4)*z^4+(f.c₄/5)*z^5+(f.c₅/6)*z^6+(f.c₆/7)*z^7
def pay (f : Charge) (x : ℝ) := f.integral x-f.integral 0
def total (f : Charge) := f.c₀+f.c₂*(1/12)+f.c₄*(1/80)+f.c₆*(1/448)

def Positive (f : Charge) := ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ f.eval x

variable (f : Charge)

theorem start : f.pay 0 = 0 := sub_self _
theorem budget : f.pay 1 = f.total := by unfold pay integral total;ring

theorem D (x : ℝ) : HasDerivAt f.pay (f.eval x) x := by
  have h := (hasDerivAt_id' x).sub_const (1/2)
  have hd := ((((((h.const_mul f.c₀).add ((h.pow 2).const_mul (f.c₁/2))).add
    ((h.pow 3).const_mul (f.c₂/3))).add ((h.pow 4).const_mul (f.c₃/4))).add
    ((h.pow 5).const_mul (f.c₄/5))).add ((h.pow 6).const_mul (f.c₅/6))).add
    ((h.pow 7).const_mul (f.c₆/7))
  convert hd.sub_const (f.integral 0) using 1 <;> try rfl
  unfold eval
  norm_num
  ring

theorem C : Continuous f.pay := continuous_iff_continuousAt.mpr fun x => (f.D x).continuousAt

theorem upper (hf : Positive f) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : f.pay x ≤ f.total := by
  rw [← f.budget]
  exact rise f.C.continuousOn hu fun t ht =>
    ⟨_,f.D t,hf t (hx.trans ht.1.le) ht.2.le⟩

def fixedQ : Charge :=
  ⟨18008/64000,(-2928*2)/64000,(14160*4)/64000,(-20000*8)/64000,(15720*16)/64000,
    (7728*32)/64000,(-10288*64)/64000⟩

theorem fixedEq (y : ℝ) : fixedQ.eval y = bernstein y := by
  rw [← polynomialEq,polynomial]
  unfold fixedQ eval
  ring

theorem fixedNet : (1570/1000)*(1/4)-fixedQ.total = netFixed := by
  norm_num [netFixed,total,fixedQ]

theorem positive : Positive fixedQ := by
  intro y hy hu
  rw [fixedEq,bernstein]
  have hh := sub_nonneg.mpr hu
  positivity

def band (f : Panel) : Charge := ⟨val f.c0,val f.c1,val f.c2,val f.c3,val f.c4,val f.c5,val f.c6⟩

theorem bandPos {f : Panel} (h : f.Good ℝ) : Positive (band f) := h.pos
theorem bandNet (f : Panel) : val f.η*(1/4)-(band f).total = f.credit := rfl

end Charge

end Cert.Path
end

/-! ## TailPath -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology


variable {a b r : ℝ} {f : ℝ → ℝ}

def spill (f : ℝ → ℝ) (a t : ℝ) := f a-f (max t a)

theorem spillC (hf : Continuous f) (a : ℝ) : Continuous (spill f a) :=
  continuous_const.sub (hf.comp (continuous_id.max continuous_const))
theorem spillU (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (ha : 0 ≤ a) (r : ℝ) :
    spill f a r ≤ f a :=
  sub_le_self _ (hf _ (ha.trans (le_max_right _ _)))
theorem spill0 (f : ℝ → ℝ) (ha : 0 ≤ a) : spill f a 0 = 0 := by
  rw [spill,max_eq_right ha,sub_self]
theorem spillD (hr : r < a) (f : ℝ → ℝ) : HasDerivAt (spill f a) 0 r := by
  refine (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hr] with x hx
  rw [spill,max_eq_right (show x < a from hx).le,sub_self]
theorem spillD' (hr : a < r) (hf : HasDerivAt f (-b) r) : HasDerivAt (spill f a) b r := by
  have hi := hf.const_sub (f a)
  rw [neg_neg] at hi
  refine hi.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with x hx
  rw [spill,max_eq_left (show a < x from hx).le]

def liteTail (a r : ℝ) := v r^2/a*((9/2)*r^2+(11/2)*r+11/4)
def bigTail (r : ℝ) := v r^2*(r^2/2+r/2+1/4)*500*(9+(3/8)*500)
def bigRate (r : ℝ) := (r^2*v r^2)*500*(9+(3/8)*500)

theorem liteTailC (a : ℝ) : Continuous (liteTail a) := by
  unfold liteTail
  have h := vc
  fun_prop
theorem bigTailC : Continuous bigTail := by
  unfold bigTail
  have h := vc
  fun_prop

theorem liteTailN (ha : 0 < a) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ liteTail a r := by
  unfold liteTail;positivity
theorem bigTailN (r : ℝ) (hr : 0 ≤ r) : 0 ≤ bigTail r := by
  unfold bigTail;positivity
theorem cutoffP (ha : 0 < a) : 0 < cutoffT a := div_pos (by norm_num) ha

theorem liteTailEnd (α a : ℝ) : liteTail a (cutoffT a) = tailInt (model α) a := by
  simp only [liteTail,tailInt,Profile.vm,vSquare]
theorem bigTailEnd : bigTail 24 ≤ rest (v 24) := by
  unfold bigTail rest
  linarith only [sq_nonneg (v 24)]

theorem liteTailD (a r : ℝ) :
    HasDerivAt (liteTail a) (-(r*v r^2/a*(2+9*r))) r := by
  have h := hasDerivAt_id' r
  have hi := ((v₂deriv r).div_const a).mul
    (((((h.pow 2).const_mul (9/2)).add (h.const_mul (11/2)))).add_const (11/4))
  convert hi using 1 <;> try rfl
  norm_num
  ring

theorem bigTailD (r : ℝ) : HasDerivAt bigTail (-(bigRate r)) r := by
  have h := hasDerivAt_id' r
  have hi := (((v₂deriv r).mul
    ((((h.pow 2).div_const 2).add (h.div_const 2)).add_const (1/4))).mul_const 500).mul_const
      (9+(3/8)*500)
  convert hi using 1 <;> try rfl
  unfold bigRate
  norm_num
  ring

theorem spillLite (α : ℝ) (p : Profile) (h : r ≠ cutoffT p.a) :
    HasDerivAt (spill (liteTail p.a) (cutoffT p.a))
      (remainder (model α) (p.st r)) r := by
  rw [remainder,p.sRk,p.sa]
  rcases h.lt_or_gt with e|e
  · rw [if_pos e.le]
    exact spillD e _
  · rw [if_neg (not_le.mpr e)]
    exact spillD' e (liteTailD _ _)

end Cert.Path
end

/-! ## NetBudget -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

def account (p : Profile) (q : Charge) (η : ℝ) (e : ℝ → ℝ) (r : ℝ) :=
  q.pay (p.Y r) - η*p.mass r+e r

def active (p : Profile) (q : Charge) (η r : ℝ) :=
  preFactor (p.kind r)*p.w r*q.eval (p.Y r)-η*v r*p.w r

theorem control (q : Charge) (η : ℝ) (e : ℝ → ℝ) (b : ℝ) (k : List ℝ)
    (hq : q.Positive) (hc : ContinuousOn e (Ioi 0)) (h₀ : Tendsto e (𝓝[>] 0) (𝓝 0))
    (hd : ∀ r, p.off r → r ∉ k →
      ∃ d, HasDerivAt e d r ∧ p.raw α r (p.kind r) ≤ p.active q η r+d)
    {u : ℝ → ℝ} (he : ∀ᶠ r in atTop, e r ≤ u r) (hu : Tendsto u atTop (𝓝 b))
    (h : 1/2000 < η*(1/4)-q.total-b) : Control p α (p.account q η e) k := by
  constructor
  · exact (((q.C.comp p.cY).sub (continuous_const.mul p.cMass)).continuousOn).add hc
  · have h₁ := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0)
      (((q.C.comp p.cY).tendsto 0).sub ((p.cMass.tendsto 0).const_mul η))
    simpa only [Function.comp_apply,p.Y0,p.mass0,q.start,mul_zero,sub_zero,add_zero] using!
      h₁.add h₀
  · intro r hr hk
    obtain ⟨d,hi,hb⟩ := hd r hr hk
    have hq' := (q.D _).comp _ (p.dY hr (p.mode hr.1.le).cap)
    refine ⟨_,(hq'.sub ((p.massD r).const_mul η)).add hi,?_⟩
    unfold active at hb
    linarith only [hb]
  · refine ⟨fun t => q.total-η*p.mass t+u t,q.total-η*(1/4)+b,?_,
      (tendsto_const_nhds.sub (p.massLimit.const_mul η)).add hu,by linarith only [h]⟩
    filter_upwards [he,eventually_ge_atTop 0] with r hr hn
    exact add_le_add (sub_le_sub (q.upper hq (p.Yn hn) (p.Yu _)) le_rfl) hr

theorem fitRate {f : ℝ → Data ℝ} {S : Charge} {η R : ℝ}
    (hf : Fits p f) (hS : (f r).S = S.eval (p.Y r)) (he : (f r).η = η) (h : p.off r)
    (hi : p.raw α r (p.kind r) ≤ (f r).bound (model α) (p.st r) (p.kind r) (p.l r)+R) :
    ∃ d, HasDerivAt (p.pot f) d r ∧ p.raw α r (p.kind r) ≤ p.active S η r+(-d+R) := by
  refine ⟨_,p.potD α hf h (p.mode h.1.le).cap,?_⟩
  rw [Data.bound,p.sw,p.sRk,vm,he,hS] at hi
  unfold active
  linarith only [hi]

theorem hasControlSmall (ha : Params α) (h : Mean α) (ok : accepted makeTable = true)
    (hw : p.a ≤ 1/500) : ∃ e k, Control p α e k := by
  let c := cutoffT p.a
  let e := fun t => -p.pot p.lite t+spill (liteTail p.a) c t
  have h₁ := spillC (liteTailC p.a) c
  have h₂ : 0 < c := cutoffP p.ap
  have hh : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    have hi := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) (h₁.tendsto 0)
    rw [spill0 _ h₂.le] at hi
    simpa only [neg_zero,add_zero] using (p.potStart p.liteFits).neg.add hi
  refine ⟨_,[c],p.control Charge.fixedQ (1570/1000) e (tailInt (model α) p.a) [c]
    Charge.positive ((p.potC p.liteFits).neg.add h₁.continuousOn) hh ?_
    (u:=fun t => -p.pot p.lite t+tailInt (model α) p.a) ?_ ?_ ?_⟩
  · intro t ht hk
    obtain ⟨d,hd,h₃⟩ := p.fitRate (S:=Charge.fixedQ) (η:=1570/1000) p.liteFits
      (Charge.fixedEq _).symm rfl ht (p.smallSign ha h ok hw ht.1)
    exact ⟨_,hd.neg.add (spillLite α p (by simpa using hk)),h₃⟩
  · apply Eventually.of_forall
    intro t
    exact add_le_add le_rfl ((spillU (liteTailN p.ap) h₂.le t).trans_eq (liteTailEnd α p.a))
  · simpa only [neg_zero,zero_add] using p.liteEnd.neg.add
      (tendsto_const_nhds (x:=tailInt (model α) p.a))
  · rw [Charge.fixedNet];exact netSmall ha.smooth p.ap hw

end Profile

end Cert.Path
end

/-! ## Individual -/
noncomputable section
namespace Cert.Path
open RealBridge Set Filter Real Large MeasureTheory intervalIntegral
open scoped Topology

namespace Profile

variable (p : Profile) {r s t α : ℝ}

theorem tailSign (ha : Params α) (h : Mean α) (hw : 1/500 ≤ p.a)
    {f : Panel} (hf : f.Good ℝ) (hr : 24 ≤ r) :
    p.raw α r (p.kind r) ≤ p.active (Charge.band f) (val f.η) r+bigRate r := by
  have h₀ : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hc := (p.mode h₀.le).cap
  have hi := largeTail (p.reach α h₀) hc ha.smooth (p.alive ha h hc h₀)
    (show 0 ≤ p.J α r from ha.gapPos _ _) (p.lp r h₀.le).le (p.lu r h₀.le).le
    hw hr hf.emax
  rw [p.sw,p.sRk,vm] at hi
  have hn := Charge.bandPos hf _ (p.Yn h₀.le) (p.Yu r)
  have hpf : 0 ≤ (preFactor (p.kind r) : ℝ) := by unfold preFactor;split <;> norm_num
  have hh := mul_nonneg (mul_nonneg hpf (p.wn h₀.le)) hn
  unfold raw active bigRate
  linarith only [hi,hh]

theorem hasControlLarge (ha : Params α) (h : Mean α) (ok : verify make panels = true)
    (hw : 1/500 ≤ p.a) : ∃ e k, Control p α e k := by
  obtain ⟨f,hg,hf,hb⟩ := p.bigSign ha h ok hw
  let e := fun t => -p.pot (p.big f) (min t 24)+spill bigTail 24 t
  have h₁ := spillC bigTailC 24
  have h₂ := p.bigFits hf
  have hc : ContinuousOn e (Ioi 0) := by
    have hi : ContinuousOn (fun t => min t 24) (Ioi (0:ℝ)) :=
      (continuous_id.min continuous_const).continuousOn
    exact (((p.potC h₂).comp hi (fun _ ht => mem_Ioi.mpr (lt_min (mem_Ioi.mp ht) (by norm_num : (0:ℝ) < 24)))).neg).add h₁.continuousOn
  have hh : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    have hi := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) (h₁.tendsto 0)
    rw [spill0 _ (by norm_num : (0:ℝ) ≤ 24)] at hi
    have hx := (p.potStart h₂).neg.add hi
    rw [neg_zero,add_zero] at hx
    refine hx.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 24))]
      with t ht
    show _ = e t
    unfold e
    rw [min_eq_left (show t < 24 from ht).le]
  let b := endpoint (v 24)+rest (v 24)
  refine ⟨_,[24],p.control (Charge.band f) (val f.η) e b [24] (Charge.bandPos hg) hc hh
    ?_ (u:=fun _ => b) ?_ tendsto_const_nhds ?_⟩
  · intro t ht hk
    have hn : t ≠ 24 := by simpa using hk
    rcases hn.lt_or_gt with hl|hl
    · have hi := hb t ht.1 hl.le
      rw [← add_zero ((p.big f t).bound _ _ _ _)] at hi
      obtain ⟨d,hd,h₃⟩ := p.fitRate (S:=Charge.band f) (η:=val f.η) h₂ rfl rfl ht hi
      refine ⟨_,(hd.neg.add (spillD hl bigTail)).congr_of_eventuallyEq ?_,h₃⟩
      filter_upwards [gt_mem_nhds hl] with x hx
      unfold e
      simp only [Pi.add_apply,Pi.neg_apply,min_eq_left (show x < 24 from hx).le]
    · have hi := (spillD' hl (bigTailD t)).const_add (-p.pot (p.big f) 24)
      refine ⟨_,hi.congr_of_eventuallyEq ?_,p.tailSign ha h hw hg hl.le⟩
      filter_upwards [lt_mem_nhds hl] with x hx
      unfold e
      rw [min_eq_right (show 24 < x from hx).le]
  · have ht := (p.reach α (r:=24) (by norm_num)).large hw le_rfl
    have hm := p.mode (r:=24) (by norm_num)
    have hi := endBound ha.smooth ht hm hg rfl
    rw [← p.bigEq α f hm.cap,← p.potEq α (p.big f) hm.cap,vm] at hi
    filter_upwards [eventually_ge_atTop (24:ℝ)] with t ht
    unfold e b
    rw [min_eq_right ht]
    exact add_le_add ((neg_le_abs _).trans hi)
      ((spillU bigTailN (by norm_num : (0:ℝ) ≤ 24) _).trans bigTailEnd)
  · have hi := netLarge ha.smooth hg
    rw [vm] at hi
    rw [Charge.bandNet]
    unfold b
    linarith only [hi]

/-- The integrated individual-load estimate for all smooth profiles.
    The two integer acceptance premises are evaluated separately. -/
theorem individual (ha : Params α) (h : Mean α)
    (small : accepted makeTable = true) (bigOK : verify make panels = true) :
    IntegrableOn (p.rate α) (Ioi 0) ∧ p.Load α ≤ 1-p.a/2000 := by
  have he : ∃ e k, Control p α e k := by
    rcases le_total p.a (1/500) with hl|hl
    · exact p.hasControlSmall ha h small hl
    · exact p.hasControlLarge ha h bigOK hl
  obtain ⟨e,k,hk⟩ := he
  exact p.controlled ha h hk

end Profile

end Cert.Path
end

/-! ## Family -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {I : Type*} [Fintype I] {p : I → Profile} {r u : ℝ}

/-- Shares of the common log rank. -/
def Family (p : I → Profile) := ∀ r, 0 ≤ r → ∑ i, (p i).l r = 1

theorem conserved {f : I → ℝ → ℝ} {g d : ℝ → ℝ} (hp : Family p)
    (c : ∀ i, Continuous (f i)) (h : ∀ i, f i 0 = 0)
    (hd : ∀ i x, HasDerivAt (f i) (d x*(p i).l x) x)
    (h₀ : g 0 = 0) (hg : ∀ x, HasDerivAt g (d x) x)
    (hr : 0 ≤ r) : ∑ i, f i r = g r := by
  refine slopeEqual (f:=fun t => ∑ i, f i t)
    (continuous_finsetSum _ (fun i _ => c i)).continuousOn
    (continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)).continuousOn
    (by simp [h,h₀]) hr ?_
  intro t ht
  refine ⟨_,_,HasDerivAt.fun_sum (fun i _ => hd i t),hg t,?_⟩
  rw [← Finset.mul_sum,hp t ht.1.le,mul_one]

namespace Family
variable (hp : Family p)
include hp

theorem totalH (hr : 0 ≤ r) : ∑ i, (p i).h r = r := by
  refine conserved (f:=fun i => (p i).h) (g:=fun t => t) (d:=fun _ => 1) hp
    (fun i => (p i).ch) (fun i => (p i).start)
    (fun i t => ?_) rfl hasDerivAt_id' hr
  rw [one_mul];exact (p i).dh t

theorem totalM (hr : 0 ≤ r) : ∑ i, (p i).m r = 1-v r := by
  refine conserved (f:=fun i => (p i).m) (g:=fun t => 1-v t) (d:=v) hp
    (fun i => (p i).cm) (fun i => (p i).m0) (fun i t => (p i).dm t) (by simp [v0]) ?_ hr
  intro x
  simpa only [neg_neg] using (vDeriv x).const_sub 1

theorem totalM₂ (hr : 0 ≤ r) : ∑ i, (p i).m₂ r = 1-v r^2 := by
  refine conserved (f:=fun i => (p i).m₂) (g:=fun t => 1-v t^2) (d:=fun t => 2*v t^2) hp
    (fun i => (p i).cm₂) (fun i => (p i).m₂0) (fun i t => (p i).dm₂ t) (by simp [v0]) ?_ hr
  intro x
  simpa only [neg_mul,neg_neg] using (v₂deriv x).const_sub 1

theorem totalμ : ∑ i, (p i).μ = 1 := by
  have h := tendsto_finsetSum Finset.univ (fun i _ => (p i).mLimit)
  apply tendsto_nhds_unique h
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub vLimit
  rw [sub_zero] at ht
  exact ht.congr' (eventually_atTop.2 ⟨0,fun _ hx => (hp.totalM hx).symm⟩)

theorem totalA : ∑ i, (p i).a = 1 := by
  have h := tendsto_finsetSum Finset.univ (fun i _ => (p i).aLimit)
  apply tendsto_nhds_unique h
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub (vLimit.pow 2)
  norm_num at ht
  exact ht.congr' (eventually_atTop.2 ⟨0,fun _ hx => (hp.totalM₂ hx).symm⟩)

theorem totalG (hr : 0 ≤ r) : ∑ i, (p i).G r = F₀ r := by
  simp only [Profile.G,Finset.sum_sub_distrib,← Finset.mul_sum,hp.totalM hr,hp.totalH hr,F₀]
  ring

theorem totalBar (hu : u ∈ Icc 0 1) : ∑ i, (p i).a*(p i).Wbar u = u := by
  rcases hu.2.eq_or_lt with h|h
  · rw [h]
    exact (Finset.sum_congr rfl (fun i _ => by
      rw [(p i).barOne,mul_div_cancel₀ _ (p i).ap.ne'])).trans hp.totalμ
  obtain ⟨hn,he⟩ := Fs.inv ⟨hu.1,h⟩
  rw [← he]
  exact (Finset.sum_congr rfl (fun i _ => by
    rw [(p i).barValue hn,(p i).aW])).trans (hp.totalG hn)

theorem prod (hr : 0 ≤ r) : ∏ i, (1-(p i).prob r) = v r := by
  simp only [Profile.prob,sub_sub_cancel,v,← Real.exp_sum,Finset.sum_neg_distrib,hp.totalH hr]

end Family

end Cert.Order
end

/-! ## LogPrice -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


open Prophet.Sliding

def unitPrice (α x : ℝ) := 1/(1+α-x)
def cost (α x : ℝ) := -log (1-γ α*x)

variable {α x y : ℝ}

theorem realComplete : HasSuprema ℝ := by
  intro A h₁ h₂
  let S := {x | A x}
  have hn : S.Nonempty := h₁
  have hb : BddAbove S := h₂
  exact ⟨sSup S,fun _ hx => le_csSup hb hx,fun _ hx => csSup_le hn hx⟩

theorem den (h : Params α) (hx : x ≤ 1) : 0 < 1+α-x := by linarith only [hx,h.pos]
theorem disc (h : Params α) (hx : x ≤ 1) : 0 < 1-γ α*x := by
  have hi := den h hx
  have hu := h.pos
  unfold γ
  field_simp
  linarith

theorem priceP (h : Params α) (hx : x ≤ 1) : 0 < unitPrice α x := one_div_pos.mpr (den h hx)
theorem priceU (h : Params α) (hx : x ≤ 1) : unitPrice α x ≤ 3 := by
  apply (div_le_iff₀ (den h hx)).mpr
  linarith only [hx,h.lo]
theorem priceInc (h : Params α) (hxy : x ≤ y) (hy : y ≤ 1) :
    unitPrice α x ≤ unitPrice α y := one_div_le_one_div_of_le (den h hy) (by linarith)

theorem priceD (h : Params α) (hx : x ≤ 1) :
    HasDerivAt (unitPrice α) (unitPrice α x^2) x := by
  have hd := (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).const_sub (1+α)) (den h hx).ne'
  convert hd using 1 <;> try rfl
  simp [unitPrice]

theorem price0 (α : ℝ) : unitPrice α 0 = γ α := by rw [unitPrice,sub_zero];rfl
theorem cost0 (α : ℝ) : cost α 0 = 0 := by simp [cost]
theorem costD (h : Params α) (hx : x ≤ 1) : HasDerivAt (cost α) (unitPrice α x) x := by
  have hi := den h hx
  have ha := h.pos
  have hd := ((((hasDerivAt_id' x).const_mul (γ α)).const_sub 1).log (disc h hx).ne').neg
  convert hd using 1 <;> try rfl
  unfold unitPrice γ
  field_simp

theorem market (h : Params α) : Market (cost α) (unitPrice α) 1 := by
  refine ⟨cost0 α,fun _ _ hx => ⟨(priceP h hx).le,priceU h hx⟩,
    fun _ _ _ hxy hy => priceInc h hxy hy,?_⟩
  intro x y _ hxy hy
  have hc : ContinuousOn (cost α) (Icc x y) :=
    fun _ ht => (costD h (ht.2.trans hy)).continuousAt.continuousWithinAt
  constructor
  · rw [le_sub_iff_add_le]
    refine slopeOrder (f:=fun t => unitPrice α x*(t-x)+cost α x)
      ((continuous_const.mul (continuous_id.sub continuous_const)).add
        continuous_const).continuousOn hc (by simp) hxy ?_
    intro t ht
    refine ⟨_,_,(((hasDerivAt_id' t).sub_const x).const_mul _).add_const _,
      costD h (ht.2.le.trans hy),?_⟩
    rw [mul_one];exact priceInc h ht.1.le (ht.2.le.trans hy)
  · rw [sub_le_iff_le_add]
    refine slopeOrder (g:=fun t => unitPrice α y*(t-x)+cost α x) hc
      ((continuous_const.mul (continuous_id.sub continuous_const)).add
        continuous_const).continuousOn (by simp) hxy ?_
    intro t ht
    refine ⟨_,_,costD h (ht.2.le.trans hy),
      (((hasDerivAt_id' t).sub_const x).const_mul _).add_const _,?_⟩
    rw [mul_one];exact priceInc h ht.2.le hy

theorem feeN (h : Params α) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    0 ≤ cost α y-cost α x :=
  (mul_nonneg (priceP h (hxy.trans hy)).le (sub_nonneg.mpr hxy)).trans
    ((market h).sec x y hx hxy hy).1

theorem feeSurvival (h : Params α) (hx : x ≤ 1) (hy : y ≤ 1) :
    (1-γ α*x)*v (cost α y-cost α x) = 1-γ α*y := by
  rw [cost,cost,v,neg_sub,neg_sub_neg,Real.exp_sub,Real.exp_log (disc h hy),
    Real.exp_log (disc h hx),mul_div_cancel₀ _ (disc h hx).ne']

end Cert.Order
end

/-! ## CutPrice -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {α x y : ℝ}

def density (α u : ℝ) := φM α u+3/8
def linear (α u : ℝ) := density α u*u

theorem dc (ha : Params α) : ContinuousOn (density α) (Icc 0 1) :=
  (slopeC ha).add continuousOn_const
theorem lc (ha : Params α) : ContinuousOn (linear α) (Icc 0 1) := (dc ha).mul continuousOn_id

theorem denseEq (α x : ℝ) : density α x = unitPrice α x^2 := by
  change unitPrice α x*unitPrice α x-3/8+3/8 = _
  rw [sub_add_cancel,pow_two]

theorem intPrice (ha : Params α) (hx : x ∈ Icc 0 1) :
    piece (density α) x = unitPrice α x-γ α := by
  refine slopeEqual (g:=fun t => unitPrice α t-γ α) (cpiece (dc ha)).continuousOn ?_
    (by simp [pieceZero,price0]) hx.1 ?_
  · exact fun _ ht => ((priceD ha (ht.2.trans hx.2)).sub_const _).continuousAt.continuousWithinAt
  intro t ht
  exact ⟨_,_,dpiece (dc ha) ⟨ht.1.le,ht.2.le.trans hx.2⟩,
    (priceD ha (ht.2.le.trans hx.2)).sub_const _,denseEq _ _⟩

theorem intLinear (ha : Params α) (hx : x ∈ Icc 0 1) :
    piece (linear α) x = unitPrice α x*x-cost α x := by
  refine slopeEqual (g:=fun t => unitPrice α t*t-cost α t) (cpiece (lc ha)).continuousOn ?_
    (by simp [pieceZero,cost0]) hx.1 ?_
  · intro t ht
    exact (((priceD ha (ht.2.trans hx.2)).mul (hasDerivAt_id' t)).sub
      (costD ha (ht.2.trans hx.2))).continuousAt.continuousWithinAt
  intro t ht
  have hi := ht.2.le.trans hx.2
  refine ⟨_,_,dpiece (lc ha) ⟨ht.1.le,hi⟩,
    ((priceD ha hi).mul (hasDerivAt_id' t)).sub (costD ha hi),?_⟩
  rw [linear,denseEq,mul_one,add_sub_cancel_right]

theorem integratedCost (ha : Params α) (hx : x ∈ Icc 0 1) :
    cost α x = γ α*x+(∫ u in (0:ℝ)..1, density α u*max 0 (x-u)) := by
  rw [weightedFront (g:=fun u => u) (dc ha) continuousOn_id hx
    (fun _ hu => hu.2) (fun _ _ hu => hu.1),intPrice ha hx]
  change _ = γ α*x+((unitPrice α x-γ α)*x-piece (linear α) x)
  rw [intLinear ha hx]
  ring

variable {I : Type*} [Fintype I] {p : I → Profile}

theorem Family.pointwise (hp : Family p) (b : I → ℝ) (ha : Params α) (hx : x ∈ Icc 0 1) :
    density α x * max 0 ((∑ i, b i)-x) ≤
      ∑ i, (p i).a*(p i).hinge α (b i/(p i).a) x := by
  have hn := add_nonneg (slopePos' ha hx) (by norm_num : (0:ℝ) ≤ 3/8)
  rw [mul_max_of_nonneg _ _ (show 0 ≤ density α x from hn),mul_zero]
  apply max_le (Finset.sum_nonneg (fun i _ => mul_nonneg (p i).ap.le (le_max_left _ _)))
  calc
    _ = ∑ i, (φM α x*(b i-(p i).a*(p i).Wbar x)+3/8*(b i-(p i).a*x)) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        Finset.sum_sub_distrib,Finset.sum_sub_distrib,hp.totalBar hx,← Finset.sum_mul,hp.totalA]
      unfold density
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (p i).ap.le)
      exact le_of_eq (by have h := (p i).ap;field_simp)

theorem Family.cut (hp : Family p) (ha : Params α) (b : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, b i ≤ (p i).μ) :
    cost α (∑ i, b i) ≤ ∑ i, (p i).K α (b i) := by
  have h₁ := (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hu i)).trans_eq hp.totalμ
  have h₀ := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hb i)
  let F := fun i u => (p i).a*(p i).hinge α (b i/(p i).a) u
  have hF : ∀ i, ContinuousOn (F i) (Icc 0 1) := fun i =>
    continuousOn_const.mul ((p i).cHinge ha _)
  have hG : ContinuousOn (fun u => density α u*max 0 ((∑ i, b i)-u)) (Icc 0 1) :=
    (dc ha).mul (continuousOn_const.sup (continuousOn_const.sub continuousOn_id))
  have hc : ContinuousOn (fun u => ∑ i, F i u) (Icc 0 1) :=
    continuousOn_finsetSum _ (fun i _ => hF i)
  have h := intervalIntegral.integral_mono_on zero_le_one (unitInt hG) (unitInt hc)
    (fun _ hu => hp.pointwise b ha hu)
  rw [intervalIntegral.integral_finsetSum (fun i _ => unitInt (hF i))] at h
  simp only [F,intervalIntegral.integral_const_mul] at h
  rw [integratedCost ha ⟨h₀,h₁⟩]
  simp only [Profile.K,Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add le_rfl h

end Cert.Order
end

/-! ## Increments -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {α x y b u : ℝ}

theorem posStep {a d e : ℝ} (h : a ≤ d) (he : 0 ≤ e) :
    max 0 (a+e)-max 0 a ≤ max 0 (d+e)-max 0 d := by
  rcases le_total d 0 with hd|hd
  · exact sub_le_sub (max_le_max le_rfl (add_le_add h le_rfl))
      (by rw [max_eq_left hd];exact le_max_left _ _)
  · rw [max_eq_right (add_nonneg hd he),max_eq_right hd,add_sub_cancel_left,sub_le_iff_le_add]
    exact max_le (add_nonneg he (le_max_left _ _))
      (by linarith only [le_max_right 0 a])

theorem monotonePart (p : Profile) (ha : Params α) (h : x ≤ y) (hb : 0 ≤ b)
    (hu : u ∈ Icc 0 1) :
    p.hinge α ((x+b)/p.a) u-p.hinge α (x/p.a) u ≤
    p.hinge α ((y+b)/p.a) u-p.hinge α (y/p.a) u := by
  have h₁ := slopePos' ha hu
  have h₂ := div_le_div_of_nonneg_right h p.ap.le
  have h₃ : 0 ≤ b/p.a := div_nonneg hb p.ap.le
  let z := fun a => φM α u*(a/p.a-p.Wbar u)+3/8*(a/p.a-u)
  have hz : z x ≤ z y := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_left h₂ h₁,h₂]
  have he : ∀ a, z (a+b) = z a+(φM α u+3/8)*(b/p.a) := by
    intro a;unfold z;ring
  change max 0 (z (x+b))-max 0 (z x) ≤ max 0 (z (y+b))-max 0 (z y)
  rw [he,he]
  exact posStep hz (mul_nonneg (add_nonneg h₁ (by norm_num)) h₃)

theorem Kstep (p : Profile) (ha : Params α) (h : x ≤ y) (hb : 0 ≤ b) :
    p.K α (x+b)-p.K α x ≤ p.K α (y+b)-p.K α y := by
  let f := fun t => p.hinge α (t/p.a)
  have hf : ∀ t, IntervalIntegrable (f t) volume 0 1 :=
    fun t => unitInt (p.cHinge ha _)
  have h₁ : (∫ u in (0:ℝ)..1, f (x+b) u-f x u) ≤ ∫ u in (0:ℝ)..1, f (y+b) u-f y u := by
    exact intervalIntegral.integral_mono_on zero_le_one ((hf _).sub (hf _))
      ((hf _).sub (hf _)) (fun _ hu => monotonePart p ha h hb hu)
  rw [intervalIntegral.integral_sub (hf (x+b)) (hf x),
    intervalIntegral.integral_sub (hf (y+b)) (hf y)] at h₁
  unfold Profile.K
  unfold f at h₁
  linarith only [mul_le_mul_of_nonneg_left h₁ p.ap.le]

end Cert.Order
end

/-! ## QMass -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable (p : Profile) {s r x y b q z α : ℝ}

theorem pSpan : Span p.prob 1 :=
  ⟨by simp [Profile.prob,p.start,v0],
    strictIncrease p.cp.continuousOn (fun t ht =>
      ⟨_,p.dp t,mul_pos (vp _) (p.lp t ht.le)⟩),p.cp.continuousOn,p.probLimit⟩

/-- Native area and complementary survival at a given qualification probability. -/
def massQ (p : Profile) (q : ℝ) := if q < 1 then p.b (back p.prob q) else p.μ
def otherQ (p : Profile) (q : ℝ) := if q < 1 then p.z (back p.prob q) else 0

theorem massP (hr : 0 ≤ r) : massQ p (p.prob r) = p.b r := by
  rw [massQ,if_pos ((pSpan p).mem hr).2,(pSpan p).bk hr]
theorem otherP (hr : 0 ≤ r) : otherQ p (p.prob r) = p.z r := by
  rw [otherQ,if_pos ((pSpan p).mem hr).2,(pSpan p).bk hr]

theorem massZero : massQ p 0 = 0 := by
  rw [← (pSpan p).zero,massP p le_rfl,p.b0,(pSpan p).zero]
theorem otherZero : otherQ p 0 = 1 := by
  rw [← (pSpan p).zero,otherP p le_rfl,p.z0]
theorem massEnd : massQ p 1 = p.μ := if_neg (lt_irrefl _)
theorem otherEnd : otherQ p 1 = 0 := if_neg (lt_irrefl _)

theorem zMono (hs : 0 ≤ s) (hsr : s ≤ r) : p.z r ≤ p.z s :=
  vDown (p.RStrict.monotoneOn hs (hs.trans hsr) hsr)

theorem nativeD (t : ℝ) : HasDerivAt p.b (p.prob t*(p.z t*(1-p.l t))) t := by
  have h := p.bderiv t
  rwa [show p.prob t*(p.z t*(1-p.l t)) = (p.z t-v t)*(1-p.l t)
    by rw [← mul_assoc,Profile.prob,mul_comm _ (p.z t),mul_sub (p.z t),mul_one,p.identity]]

theorem nativeChord (hs : 0 ≤ s) (hsr : s ≤ r) :
    p.prob s*(p.z s-p.z r) ≤ p.b r-p.b s ∧
    p.b r-p.b s ≤ p.prob r*(p.z s-p.z r) := by
  have hr := hs.trans hsr
  constructor
  · rw [le_sub_iff_add_le]
    refine slopeOrder (f:=fun t => p.prob s*(p.z s-p.z t)+p.b s)
      ((continuous_const.mul (continuous_const.sub p.cz)).add
        continuous_const).continuousOn p.cb.continuousOn (by simp) hsr ?_
    intro t ht
    have ht₀ := hs.trans ht.1.le
    refine ⟨_,_,(((p.dz t).const_sub (p.z s)).const_mul _).add_const _,
      nativeD p t,?_⟩
    rw [neg_mul,neg_neg]
    exact mul_le_mul_of_nonneg_right ((pSpan p).inc.monotoneOn hs ht₀ ht.1.le)
      (mul_nonneg (p.zp _).le (sub_nonneg.mpr (p.lu _ ht₀).le))
  · rw [sub_le_iff_le_add]
    refine slopeOrder (g:=fun t => p.prob r*(p.z s-p.z t)+p.b s)
      p.cb.continuousOn ((continuous_const.mul (continuous_const.sub p.cz)).add
        continuous_const).continuousOn (by simp) hsr ?_
    intro t ht
    have ht₀ := hs.trans ht.1.le
    refine ⟨_,_,nativeD p t,(((p.dz t).const_sub (p.z s)).const_mul _).add_const _,?_⟩
    rw [neg_mul,neg_neg]
    exact mul_le_mul_of_nonneg_right ((pSpan p).inc.monotoneOn ht₀ hr ht.2.le)
      (mul_nonneg (p.zp _).le (sub_nonneg.mpr (p.lu _ ht₀).le))

theorem nativeEnd (hs : 0 ≤ s) :
    p.prob s*p.z s ≤ p.μ-p.b s ∧ p.μ-p.b s ≤ p.z s := by
  have h := (tendsto_const_nhds (x:=p.z s)).sub p.zLimit
  have hi := p.bLimit.sub_const (p.b s)
  have hl := le_of_tendsto_of_tendsto (h.const_mul (p.prob s)) hi
    (eventually_atTop.2 ⟨s,fun _ ht => (nativeChord p hs ht).1⟩)
  have hu := le_of_tendsto_of_tendsto hi (p.probLimit.mul h)
    (eventually_atTop.2 ⟨s,fun _ ht => (nativeChord p hs ht).2⟩)
  rw [sub_zero] at hl
  rw [sub_zero,one_mul] at hu
  exact ⟨hl,hu⟩

end Cert.Order
end

/-! ## QChord -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable (p : Profile) {s r x y b q z α : ℝ}

structure PairQ (p : Profile) (x y : ℝ) : Prop where
  more : massQ p x < massQ p y
  less : otherQ p y ≤ otherQ p x
  lower : x*(otherQ p x-otherQ p y) ≤ massQ p y-massQ p x
  upper : massQ p y-massQ p x ≤ y*(otherQ p x-otherQ p y)

theorem chord (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) : PairQ p x y := by
  obtain ⟨hs,hs'⟩ := (pSpan p).inv ⟨hx,hxy.trans_le hy⟩
  rcases hy.eq_or_lt with h|h
  · rw [← hs',h]
    constructor
    · rw [massP p hs,massEnd];exact p.bu hs
    · rw [otherEnd,otherP p hs];exact (p.zp _).le
    · rw [otherEnd,otherP p hs,massP p hs,massEnd,sub_zero]
      exact (nativeEnd p hs).1
    · rw [otherEnd,otherP p hs,massP p hs,massEnd,sub_zero,one_mul]
      exact (nativeEnd p hs).2
  obtain ⟨hr,hr'⟩ := (pSpan p).inv ⟨hx.trans hxy.le,h⟩
  have hl := ((pSpan p).inc.lt_iff_lt hs hr).mp ((hs'.trans_lt hxy).trans_eq hr'.symm)
  rw [← hs',← hr']
  constructor
  · rw [massP p hs,massP p hr];exact p.bStrict hs hr hl
  · rw [otherP p hr,otherP p hs];exact zMono p hs hl.le
  · rw [massP p hs,massP p hr,otherP p hs,otherP p hr];exact (nativeChord p hs hl.le).1
  · rw [massP p hs,massP p hr,otherP p hs,otherP p hr];exact (nativeChord p hs hl.le).2

theorem stepQ (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    massQ p x ≤ massQ p y ∧ otherQ p y ≤ otherQ p x ∧
    x*(otherQ p x-otherQ p y) ≤ massQ p y-massQ p x ∧
    massQ p y-massQ p x ≤ y*(otherQ p x-otherQ p y) := by
  rcases hxy.eq_or_lt with e|e
  · simp [e]
  have h := chord p hx e hy
  exact ⟨h.more.le,h.less,h.lower,h.upper⟩

def target (p : Profile) (r x : ℝ) :=
  if x ≤ p.prob r then massQ p x else p.b r+p.prob r*(p.z r-otherQ p x)

theorem target0 (hr : 0 ≤ r) : target p r 0 = 0 := by
  rw [target,if_pos (p.p0 hr),massZero]
theorem target1 (hr : 0 ≤ r) : target p r 1 = p.m r := by
  rw [target,if_neg (not_le.mpr ((pSpan p).mem hr).2),otherEnd,sub_zero,mul_comm _ (p.z r),
    Profile.prob,mul_sub,mul_one,p.identity,Profile.b]
  ring

theorem targetSlope (hr : 0 ≤ r) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    target p r y-target p r x ≤ min y (p.prob r)*(otherQ p x-otherQ p y) := by
  have h := chord p hx hxy hy
  unfold target
  by_cases h₀ : y ≤ p.prob r
  · rw [if_pos h₀,if_pos (hxy.le.trans h₀),min_eq_left h₀]
    exact h.upper
  rw [if_neg h₀,min_eq_right (le_of_not_ge h₀)]
  split
  · rename_i he
    have hi := (stepQ p hx he ((pSpan p).mem hr).2.le).2.2.2
    rw [massP p hr,otherP p hr] at hi
    linarith only [hi]
  · exact le_of_eq (by ring)

theorem shortfall (hr : 0 ≤ r) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    target p r y-target p r x-(y-x)*(otherQ p x-otherQ p y) ≤
      (massQ p y-massQ p x)*(min y (p.prob r)/y) := by
  have h := chord p hx hxy hy
  have hp := hx.trans_lt hxy
  have hn := le_min hp.le (p.p0 hr)
  have h₀ := mul_le_mul_of_nonneg_right h.lower (div_nonneg hn hp.le)
  apply le_trans _ h₀
  have h₁ := targetSlope p hr hx hxy hy
  have h₂ := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr (min_le_left y (p.prob r))))
    (sub_nonneg.mpr h.less)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₁ hp.le,h₂]

end Cert.Order
end

/-! ## Mesh -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


def node (m n : ℕ) := (n:ℝ)/m
def massAt (p : Profile) (m n : ℕ) := massQ p (node m n)
def sideAt (p : Profile) (m n : ℕ) := otherQ p (node m n)
def costAt (p : Profile) (α : ℝ) (m n : ℕ) := p.K α (massAt p m n)
def lengthOf (p : Profile) (m n : ℕ) := massAt p m (n+1)-massAt p m n
def fundsOf (p : Profile) (α : ℝ) (m n : ℕ) := costAt p α m (n+1)-costAt p α m n

variable {m n : ℕ} {α r : ℝ}

theorem node0 (m : ℕ) : node m 0 = 0 := by simp [node]
theorem nodeM (hm : 0 < m) : node m m = 1 := div_self (by positivity)
theorem nodeN (m n : ℕ) : 0 ≤ node m n := by unfold node;positivity
theorem nodeU (hm : 0 < m) (hn : n ≤ m) : node m n ≤ 1 :=
  (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr (by rw [one_mul];exact_mod_cast hn)
theorem nodeStep (hm : 0 < m) (n : ℕ) : node m n < node m (n+1) := by
  unfold node
  apply div_lt_div_of_pos_right _ (by positivity)
  exact_mod_cast Nat.lt_succ_self n
theorem nodeP (hm : 0 < m) (n : ℕ) : 0 < node m (n+1) :=
  (nodeN m n).trans_lt (nodeStep hm n)
theorem nodeWidth (m n : ℕ) : node m (n+1)-node m n = 1/m := by
  simp [node,add_div]

variable (p : Profile)
theorem lengthP (hn : n < m) : 0 < lengthOf p m n := by
  have hm := lt_of_le_of_lt (Nat.zero_le n) hn
  exact sub_pos.mpr (chord p (nodeN m n) (nodeStep hm n) (nodeU hm hn)).more

theorem fundsN (ha : Params α) (hn : n < m) : 0 ≤ fundsOf p α m n :=
  sub_nonneg.mpr (p.Kinc ha (sub_pos.mp (lengthP p hn)).le)

theorem mass0 (p : Profile) (m : ℕ) : massAt p m 0 = 0 := by rw [massAt,node0,massZero]
theorem massFinal (hm : 0 < m) : massAt p m m = p.μ := by rw [massAt,nodeM hm,massEnd]
theorem costInitial (ha : Params α) (m : ℕ) : costAt p α m 0 = 0 := by
  rw [costAt,mass0,p.Kzero ha]
theorem lengthSum (hm : 0 < m) : ∑ j : Fin m, lengthOf p m j = p.μ := by
  rw [Fin.sum_univ_eq_sum_range]
  unfold lengthOf
  rw [Finset.sum_range_sub,massFinal p hm,mass0,sub_zero]
theorem fundsSum (ha : Params α) (hm : 0 < m) :
    ∑ j : Fin m, fundsOf p α m j = p.K α p.μ := by
  rw [Fin.sum_univ_eq_sum_range]
  unfold fundsOf
  rw [Finset.sum_range_sub,costInitial p ha,sub_zero,costAt,massFinal p hm]

theorem itemReward (hr : 0 ≤ r) (hm : 0 < m) :
    p.m r-1/m ≤ ∑ j : Fin m, lengthOf p m j*(min (node m (j.val+1)) (p.prob r)/node m (j.val+1)) := by
  let T := fun n => target p r (node m n)
  have h : ∀ j : Fin m, T (j.val+1)-T j.val-(1/m)*(sideAt p m j-sideAt p m (j.val+1)) ≤
      lengthOf p m j*(min (node m (j.val+1)) (p.prob r)/node m (j.val+1)) := by
    intro j
    have hi := shortfall p hr (nodeN m j) (nodeStep hm j) (nodeU hm j.isLt)
    rw [nodeWidth] at hi
    exact hi
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun j => T (j+1)-T j),
    Fin.sum_univ_eq_sum_range (fun j => sideAt p m j-sideAt p m (j+1)),
    Finset.sum_range_sub,Finset.sum_range_sub'] at he
  simp only [T,sideAt,node0,nodeM hm,target0 p hr,target1 p hr,
    otherZero,otherEnd,sub_zero,mul_one] at he
  exact he

end Cert.Order
end

/-! ## MeshBudget -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable (p : Profile) {α q : ℝ} {m n : ℕ}

theorem packed (ha : Params α) (u : ℕ → ℝ) (hu : ∀ i, u i = 0 ∨ u i = 1) (hn : n ≤ m) :
    let x := ∑ i ∈ Finset.range n, u i*lengthOf p m i
    0 ≤ x ∧ x ≤ massAt p m n ∧
    p.K α x ≤ ∑ i ∈ Finset.range n, u i*fundsOf p α m i := by
  induction n with
  | zero => simp [mass0,p.Kzero ha]
  | succ n ih =>
    have hl : n < m := hn
    obtain ⟨h₁,h₂,h₃⟩ := ih hl.le
    have hp := lengthP p hl
    dsimp only
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    rcases hu n with h|h
    · rw [h,zero_mul,zero_mul,add_zero,add_zero]
      exact ⟨h₁,h₂.trans (sub_pos.mp hp).le,h₃⟩
    rw [h,one_mul,one_mul]
    refine ⟨add_nonneg h₁ hp.le,?_,?_⟩
    · rw [show lengthOf p m n = massAt p m (n+1)-massAt p m n from rfl]
      linarith only [h₂]
    have h₄ := Kstep p ha h₂ hp.le
    have he : massAt p m n+lengthOf p m n = massAt p m (n+1) := by
      unfold lengthOf;ring
    rw [he] at h₄
    rw [show fundsOf p α m n = p.K α (massAt p m (n+1))-p.K α (massAt p m n) from rfl]
    linarith only [h₃,h₄]

theorem subCost (ha : Params α) (hm : 0 < m) (u : Fin m → ℝ)
    (hu : ∀ i, u i = 0 ∨ u i = 1) :
    let x := ∑ i : Fin m, u i*lengthOf p m i
    0 ≤ x ∧ x ≤ p.μ ∧ p.K α x ≤ ∑ i : Fin m, u i*fundsOf p α m i := by
  let w := fun i : ℕ => if h : i < m then u ⟨i,h⟩ else 0
  have hw : ∀ i, w i = 0 ∨ w i = 1 := by
    intro i
    unfold w
    split
    · exact hu _
    · exact Or.inl rfl
  have h := packed p ha w hw (le_refl m)
  rw [← Fin.sum_univ_eq_sum_range (fun i => w i*lengthOf p m i),
    ← Fin.sum_univ_eq_sum_range (fun i => w i*fundsOf p α m i),massFinal p hm] at h
  simpa only [w,dif_pos (Fin.isLt _),Fin.eta] using h

theorem early (ha : Params α) (hq : q ∈ Icc (0:ℝ) 1) (hn : n ≤ m) :
    (∑ i ∈ Finset.range n, if node m (i+1) ≤ q then fundsOf p α m i else 0) ≤
      p.K α (massQ p (min (node m n) q)) := by
  induction n with
  | zero => simp [node0,min_eq_left hq.1,massZero,p.Kzero ha]
  | succ n ih =>
    have hl : n < m := hn
    have hm : 0 < m := (Nat.zero_le n).trans_lt hl
    have h := ih hl.le
    rw [Finset.sum_range_succ]
    split
    · rename_i he
      rw [min_eq_left he]
      rw [min_eq_left ((nodeStep hm n).le.trans he)] at h
      rw [fundsOf,costAt,costAt,massAt,massAt]
      linarith only [h]
    rw [add_zero]
    have h₀ := le_min (nodeN m n) hq.1
    have h₁ := min_le_min (nodeStep hm n).le (le_refl q)
    exact h.trans (p.Kinc ha (stepQ p h₀ h₁ ((min_le_right _ _).trans hq.2)).1)

theorem prefixBudget (ha : Params α) (hm : 0 < m) (hq : q ∈ Icc (0:ℝ) 1) :
    (∑ i : Fin m, if node m (i.val+1) ≤ q then fundsOf p α m i else 0) ≤ p.K α (massQ p q) := by
  have h := early p ha hq (le_refl m)
  rw [nodeM hm,min_eq_right hq.2] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => if node m (i+1) ≤ q then fundsOf p α m i else 0)]
  exact h

end Cert.Order
end

/-! ## Funding -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {T I : Type*} [Fintype T] [Fintype I] {α : ℝ} {m : ℕ}

/-- The amount and the maximum payment for each label. -/
structure Book (P : ℝ → ℝ) (b c : T → ℝ) : Prop where
  pos : ∀ t, 0 < b t
  nn : ∀ t, 0 ≤ c t
  total : ∑ t, b t = 1
  subset : ∀ u : T → ℝ, (∀ t, u t = 0 ∨ u t = 1) →
    P (∑ t, u t*b t) ≤ ∑ t, u t*c t

def size (p : I → Profile) (m : ℕ) (t : I × Fin m) := lengthOf (p t.1) m t.2
def grant (p : I → Profile) (α : ℝ) (m : ℕ) (t : I × Fin m) := fundsOf (p t.1) α m t.2
def quota (m : ℕ) (t : I × Fin m) := node m (t.2.val+1)

omit [Fintype I] in
theorem quotaIn (hm : 0 < m) (t : I × Fin m) : quota m t ∈ Ioc (0:ℝ) 1 :=
  ⟨nodeP hm _,nodeU hm t.2.isLt⟩

theorem Family.funding {p : I → Profile} (hp : Family p) (ha : Params α) (hm : 0 < m) :
    Book (cost α) (size p m) (grant p α m) := by
  refine ⟨fun t => lengthP _ t.2.isLt,fun t => fundsN _ ha t.2.isLt,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [size,lengthSum _ hm,hp.totalμ]
  intro u hu
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  let x := fun i => ∑ j : Fin m, u (i,j)*size p m (i,j)
  have h := fun i => subCost (p i) ha hm (fun j => u (i,j)) (fun j => hu (i,j))
  exact (hp.cut ha x (fun i => (h i).1) (fun i => (h i).2.1)).trans
    (Finset.sum_le_sum (fun i _ => (h i).2.2))

variable [DecidableEq I]
def through (i : I) (m : ℕ) (q : ℝ) (t : I × Fin m) : ℝ :=
  if t.1 = i ∧ quota m t ≤ q then 1 else 0

omit [Fintype I] in
theorem throughN (i : I) (m : ℕ) (q : ℝ) (t : I × Fin m) : 0 ≤ through i m q t := by
  unfold through
  split <;> simp

theorem grantThrough (p : I → Profile) (ha : Params α) (hm : 0 < m) (i : I)
    {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    (∑ t, through i m q t*grant p α m t) ≤ (p i).K α (massQ (p i) q) := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
  · simpa only [through,quota,grant,true_and,ite_mul,one_mul,zero_mul] using!
      prefixBudget (p i) ha hm hq
  · intro j _ hji
    simp [through,hji]
  · simp

end Cert.Order
end

/-! ## Tape -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


open Prophet.Sliding

variable {T : Type*}
abbrev Tape (T : Type*) := List (T × ℝ)

def width : Tape T → ℝ
  | [] => 0
  | h::l => h.2+width l

def Valid : Tape T → Prop
  | [] => True
  | h::l => 0 ≤ h.2 ∧ Valid l

def bill (P : ℝ → ℝ) (u : T → ℝ) (x : ℝ) : Tape T → ℝ
  | [] => 0
  | h::l => u h.1*fee P h.2 x + bill P u (x+h.2) l

variable {l k : Tape T} {s x b : ℝ}

theorem widthN (h : Valid l) : 0 ≤ width l := by
  induction l with
  | nil => exact le_rfl
  | cons j l ih => exact add_nonneg h.1 (ih h.2)

theorem widthJoin (l k : Tape T) : width (l++k) = width l + width k := by
  induction l with
  | nil => simp [width]
  | cons j l ih => simp only [List.cons_append,width,ih,add_assoc]

theorem Valid.join (hl : Valid l) (hk : Valid k) : Valid (l++k) := by
  induction l with
  | nil => exact hk
  | cons j l ih => exact ⟨hl.1,ih hl.2⟩

theorem billJoin (P : ℝ → ℝ) (u : T → ℝ) (x : ℝ) (l k : Tape T) :
    bill P u x (l++k) = bill P u x l + bill P u (x+width l) k := by
  induction l generalizing x with
  | nil => simp [width,bill]
  | cons j l ih => simp only [List.cons_append,bill,width,ih,add_assoc]

theorem splitTape (hl : Valid l) (hs : 0 ≤ s) (hu : s ≤ width l) :
    ∃ a b : Tape T, Valid a ∧ Valid b ∧ width a = s ∧ width b = width l-s ∧
      ∀ P u x, bill P u x l = bill P u x a + bill P u (x+s) b := by
  induction l generalizing s with
  | nil =>
    have e : s = 0 := le_antisymm hu hs
    exact ⟨[],[],trivial,trivial,e.symm,by simp [e],by simp [bill]⟩
  | cons j l ih =>
    rw [width] at hu
    by_cases hj : s ≤ j.2
    · refine ⟨[(j.1,s)],(j.1,j.2-s)::l,⟨hs,trivial⟩,⟨sub_nonneg.mpr hj,hl.2⟩,
        by simp [width],by simp only [width]; ring,?_⟩
      intro P u x
      simp only [bill,fee,show x+s+(j.2-s) = x+j.2 by ring]
      ring
    have h : 0 ≤ s-j.2 := sub_nonneg.mpr (le_of_not_ge hj)
    obtain ⟨a,b,ha,hb,h₁,h₂,h₃⟩ := ih hl.2 h (by linarith only [hu])
    refine ⟨j::a,b,⟨hl.1,ha⟩,hb,by rw [width,h₁];ring,by rw [width,h₂];ring,?_⟩
    intro P u x
    rw [bill,bill,h₃ P u (x+j.2),show x+j.2+(s-j.2) = x+s by ring,add_assoc]

theorem cutLeft (P : ℝ → ℝ) (u : T → ℝ) (b : ℝ) (hl : Valid l) (h : x+width l ≤ s) :
    bill (cut P b s) u x l = bill P u x l := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [width,← add_assoc] at h
    have h₁ := le_trans (le_add_of_nonneg_right (widthN hl.2)) h
    have h₀ := le_trans (le_add_of_nonneg_right hl.1) h₁
    rw [bill,bill,ih hl.2 h]
    simp only [fee,cut,if_pos h₀,if_pos h₁]

theorem cutRightVal (P : ℝ → ℝ) (b : ℝ) (h : s ≤ x) :
    cut P b s x = P (x+b)-fee P b s := by
  rw [cut]
  split
  · rename_i h'
    rw [le_antisymm h' h,fee]
    ring
  rfl

theorem cutRight (P : ℝ → ℝ) (u : T → ℝ) (b : ℝ) (hl : Valid l) (h : s ≤ x) :
    bill (cut P b s) u x l = bill P u (x+b) l := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    have hj := h.trans (le_add_of_nonneg_right hl.1)
    rw [bill,bill,ih hl.2 hj,fee,fee,cutRightVal P b hj,cutRightVal P b h,
      add_right_comm x j.2 b]
    ring

end Cert.Order
end

/-! ## Allocation -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


open Prophet.Sliding

variable {T : Type*} {s b : ℝ} {l : Tape T}

theorem insertTape (t : T) (hl : Valid l) (hb : 0 ≤ b) (hs : 0 ≤ s) (hu : s ≤ width l) :
    ∃ k : Tape T, Valid k ∧ width k = b+width l ∧
      ∀ P u, bill P u 0 k = u t*fee P b s + bill (cut P b s) u 0 l := by
  obtain ⟨a,d,ha,hd,h₁,h₂,h₃⟩ := splitTape hl hs hu
  refine ⟨a++(t,b)::d,ha.join ⟨hb,hd⟩,?_,?_⟩
  · rw [widthJoin,width,h₁,h₂]
    ring
  intro P u
  rw [billJoin,h₁,zero_add,bill,h₃,zero_add,cutLeft P u b ha (by rw [h₁,zero_add]),
    cutRight P u b hd le_rfl]
  ring

theorem cutId (b s : ℝ) : cut id b s = id := by
  funext x
  simp [cut,fee]

def job (b c : T → ℝ) (t : T) : Prophet.Sliding.Task ℝ := (b t,c t/b t)

variable {b c : T → ℝ} {P : ℝ → ℝ} {ts : List T} {ss : List ℝ}

theorem allocate (hb : ∀ t, 0 < b t) (hs : Serves P (ts.map (job b c)) ss) :
    ∃ l : Tape T, Valid l ∧ width l = mass (ts.map (job b c)) ∧
      (∀ u, bill id u 0 l = (ts.map fun t => u t*b t).sum) ∧
      (∀ u : T → ℝ, (∀ t, 0 ≤ u t) → bill P u 0 l ≤ (ts.map fun t => u t*c t).sum) := by
  induction ts generalizing ss P with
  | nil => exact ⟨[],trivial,rfl,fun _ => rfl,fun _ _ => le_rfl⟩
  | cons t ts ih =>
    rw [List.map_cons] at hs
    cases hs with
    | step _ _ _ s _ hr rest =>
      obtain ⟨l,hl,hw,hm,hc⟩ := ih rest
      obtain ⟨k,hk,hkw,hkb⟩ := insertTape t hl (hb t).le hr.start (hr.stop.trans_eq hw.symm)
      refine ⟨k,hk,by rw [hkw,hw];rfl,?_,?_⟩
      · intro u
        rw [hkb,cutId,hm,List.map_cons,List.sum_cons]
        simp [fee]
      intro u hu
      rw [hkb,List.map_cons,List.sum_cons]
      have hr' : fee P (b t) s ≤ c t/b t*b t := hr.affordable
      rw [div_mul_cancel₀ _ (hb t).ne'] at hr'
      exact add_le_add (mul_le_mul_of_nonneg_left hr' (hu t)) (hc u hu)

theorem massMap (b c : T → ℝ) (ts : List T) :
    mass (ts.map (job b c)) = (ts.map b).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons,mass,ih,List.map_cons,List.sum_cons]; rfl

theorem fundsMap (hb : ∀ t, 0 < b t) (c : T → ℝ) (ts : List T) :
    funds (ts.map (job b c)) = (ts.map c).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,funds,ih,List.map_cons,List.sum_cons]
    simp only [job,div_mul_cancel₀ _ (hb t).ne']

end Cert.Order
end

/-! ## Clearing -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


open Prophet.Sliding

variable {T : Type*} {P D : ℝ → ℝ} {b c : T → ℝ} {ts : List T}

theorem inOrder (hb : ∀ t, 0 < b t)
    (ho : ts.Pairwise fun t u => c t/b t ≤ c u/b u)
    {x : ℝ} (hx : ∀ t ∈ ts, x ≤ c t/b t) :
    OrderedFrom x (ts.map (job b c)) := by
  induction ts generalizing x with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp ho
    exact ⟨hb t,hx t (List.mem_cons_self ..),ih h₂ h₁⟩

variable [Fintype T]

theorem selectSum [DecidableEq T] (f : T → ℝ) (h : ts.Nodup) :
    (∑ t, (if t ∈ ts then (1:ℝ) else 0)*f t) = (ts.map f).sum := by
  rw [← List.sum_toFinset _ h]
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  congr 1
  ext t
  simp

theorem Book.fits (hb : Book P b c) (hn : ts.Nodup) : Fits P (ts.map (job b c)) := by
  classical
  intro u v h
  obtain ⟨a,d,he,rfl,rfl⟩ := List.map_eq_append_iff.mp h
  rw [he] at hn
  have hn' := hn.of_append_left
  have hh := hb.subset (fun t => if t ∈ a then 1 else 0) (by intro t;split <;> simp)
  rw [selectSum b hn',selectSum c hn'] at hh
  rw [massMap,fundsMap hb.pos]
  exact hh

theorem allSum (h : ts.Perm (Finset.univ : Finset T).toList) (f : T → ℝ) :
    (ts.map f).sum = ∑ t, f t := by
  classical
  rw [(h.map f).sum_eq,← List.sum_toFinset f (Finset.nodup_toList _),
    Finset.toList_toFinset]

theorem Book.clear (hb : Book P b c) (hd : Market P D 1) :
    ∃ l : Tape T, Valid l ∧ width l = 1 ∧
      (∀ u, bill id u 0 l = ∑ t, u t*b t) ∧
      (∀ u : T → ℝ, (∀ t, 0 ≤ u t) → bill P u 0 l ≤ ∑ t, u t*c t) := by
  let le := fun t u => decide (c t/b t ≤ c u/b u)
  let ts := (Finset.univ : Finset T).toList.mergeSort le
  have hp : ts.Perm (Finset.univ : Finset T).toList := List.mergeSort_perm _ _
  have ho : ts.Pairwise (fun t u => c t/b t ≤ c u/b u) := by
    have he : ∀ t u v, le t u = true → le u v = true → le t v = true := by
      simp only [le,decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have ht : ∀ t u, (le t u || le u t) = true := by
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    simpa only [ts,le,decide_eq_true_eq] using List.pairwise_mergeSort he ht
      (Finset.univ : Finset T).toList
  have hj := inOrder hb.pos ho (fun t _ => div_nonneg (hb.nn t) (hb.pos t).le)
  have hw : mass (ts.map (job b c)) = 1 := by rw [massMap,allSum hp,hb.total]
  rw [← hw] at hd
  obtain ⟨ss,hss⟩ := schedule realComplete hd hj
    (hb.fits (hp.symm.nodup (Finset.nodup_toList _)))
  obtain ⟨l,hl,h₁,h₂,h₃⟩ := allocate hb.pos hss
  exact ⟨l,hl,h₁.trans hw,fun u => (h₂ u).trans (allSum hp _),
    fun u hu => (h₃ u hu).trans_eq (allSum hp _)⟩

end Cert.Order
end

/-! ## Events -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


/-- A weighted chance of inspecting offer i and qualifying its top q fraction. -/
structure Event (I : Type*) where
  i : I
  q : ℝ
  w : ℝ
  qpos : 0 < q
  qle : q ≤ 1
  wnn : 0 ≤ w

abbrev Plan (I : Type*) := List (Event I)
variable {I : Type*} [DecidableEq I]

def attempts (i : I) : Plan I → ℝ
  | [] => 0
  | e::l => (if e.i = i then e.w else 0) + attempts i l

def exposure (i : I) (q : ℝ) : Plan I → ℝ
  | [] => 0
  | e::l => (if e.i = i ∧ e.q ≤ q then e.w*e.q else 0) + exposure i q l

def bump (z : I → ℝ) (i : I) (x : ℝ) (j : I) := if j = i then z j+x else z j

/-- Multiaffine extension in the mass remaining for each offer. -/
def payout (A : I → ℝ → ℝ) (S : Finset I) (z : I → ℝ) : Plan I → ℝ
  | [] => 0
  | e::l => if e.i ∈ S then
      e.w*A e.i e.q*(∏ j ∈ S.erase e.i, z j) + payout A S (bump z e.i (-(e.w*e.q))) l
    else payout A S z l

theorem attemptsN (i : I) (l : Plan I) : 0 ≤ attempts i l := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [attempts]
    exact add_nonneg (by split; exact e.wnn;exact le_rfl) ih

variable {i j : I} {z z' : I → ℝ} {S : Finset I}

theorem bumpEq (z : I → ℝ) (i : I) (x : ℝ) : bump z i x i = z i+x := by simp [bump]

theorem bumpNe (h : j ≠ i) (z : I → ℝ) (x : ℝ) : bump z i x j = z j := if_neg h

theorem bumpComm (z : I → ℝ) (i j : I) (x y : ℝ) :
    bump (bump z i x) j y = bump (bump z j y) i x := by
  funext k
  unfold bump
  split <;> split <;> ring

theorem bumpAdd (z : I → ℝ) (i : I) (x y : ℝ) :
    bump (bump z i x) i y = bump z i (x+y) := by
  funext k
  by_cases h : k = i <;> simp [bump,h,add_assoc]

theorem prodBump (hi : i ∈ S) (z : I → ℝ) (x : ℝ) :
    (∏ j ∈ S, bump z i x j) = (z i+x)*(∏ j ∈ S.erase i, z j) := by
  rw [← Finset.mul_prod_erase S _ hi,bumpEq]
  exact congrArg ((z i+x)*·) (Finset.prod_congr rfl (fun _ h => bumpNe (Finset.mem_erase.mp h).1 _ _))

theorem payoutCongr (A : I → ℝ → ℝ) (l : Plan I) (h : ∀ i ∈ S, z i = z' i) :
    payout A S z l = payout A S z' l := by
  induction l generalizing z z' with
  | nil => rfl
  | cons e l ih =>
    rw [payout,payout]
    split
    · have he := Finset.prod_congr (rfl : S.erase e.i = S.erase e.i)
        (fun i hi => h i (Finset.mem_erase.mp hi).2)
      rw [he,ih (z:=bump z e.i (-(e.w*e.q))) (z':=bump z' e.i (-(e.w*e.q)))]
      intro i hi
      simp only [bump,h i hi]
    exact ih h

theorem payoutErase (A : I → ℝ → ℝ) (l : Plan I) (S : Finset I) (z : I → ℝ) (i : I) (x : ℝ) :
    payout A (S.erase i) (bump z i x) l = payout A (S.erase i) z l :=
  payoutCongr A l (fun _ hi => bumpNe (Finset.mem_erase.mp hi).1 _ _)

end Cert.Order
end

/-! ## Payout -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {I : Type*} [DecidableEq I] {S : Finset I} {i : I}

theorem payoutBump (A : I → ℝ → ℝ) (l : Plan I) (hi : i ∈ S) (z : I → ℝ) (x : ℝ) :
    payout A S (bump z i x) l = payout A S z l+x*payout A (S.erase i) z l := by
  induction l generalizing z with
  | nil => simp [payout]
  | cons e l ih =>
    by_cases he : e.i ∈ S
    · rw [payout,payout,payout,if_pos he,if_pos he,bumpComm,ih]
      by_cases h : e.i = i
      · rw [← h]
        rw [payoutErase,if_neg (Finset.notMem_erase _ _)]
        have hp : (∏ j ∈ S.erase e.i, bump z e.i x j) = ∏ j ∈ S.erase e.i, z j :=
          Finset.prod_congr rfl (fun _ hj => bumpNe (Finset.mem_erase.mp hj).1 _ _)
        rw [hp,add_assoc]
      have h₁ : e.i ∈ S.erase i := Finset.mem_erase.mpr ⟨h,he⟩
      have h₂ : i ∈ S.erase e.i := Finset.mem_erase.mpr ⟨Ne.symm h,hi⟩
      rw [if_pos h₁,prodBump h₂,← Finset.mul_prod_erase (S.erase e.i) z h₂,
        Finset.erase_right_comm]
      ring
    have h' : e.i ∉ S.erase i := fun h => he (Finset.mem_erase.mp h).2
    rw [payout,payout,payout,if_neg he,if_neg he,if_neg h',ih]

theorem partitionPayout (A : I → ℝ → ℝ) (e : Event I) (l : Plan I) (he : e.i ∈ S)
    (z : I → ℝ) :
    payout A S z (e::l) = payout A S (bump z e.i (-e.w)) l +
      e.w*(A e.i e.q*(∏ j ∈ S.erase e.i, z j)+(1-e.q)*payout A (S.erase e.i) z l) := by
  rw [payout,if_pos he,payoutBump A l he,payoutBump A l he]
  ring

def evaluate (T : I → ℝ → ℝ) : List I → ℝ
  | [] => 0
  | i::l => T i (evaluate T l)

/-- The order may omit unused offers. -/
def From (S : Finset I) (l : List I) := l.Nodup ∧ ∀ i ∈ l, i ∈ S

theorem prepend {l : List I} (h : From (S.erase i) l) (hi : i ∈ S) : From S (i::l) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hn => Finset.notMem_erase _ _ (h.2 _ hn),h.1⟩,?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact hi
  exact (Finset.mem_erase.mp (h.2 j hj)).2

theorem splitWeights {z : I → ℝ} {e : Event I} {l : Plan I}
    (hz : ∀ i ∈ S, attempts i (e::l) ≤ z i) :
    (∀ i ∈ S, attempts i l ≤ bump z e.i (-e.w) i) ∧
    (∀ i ∈ S.erase e.i, attempts i l ≤ z i) := by
  constructor
  · intro j hj
    have h := hz j hj
    rw [attempts] at h
    by_cases he : e.i = j
    · rw [if_pos he] at h
      rw [he,bumpEq]
      linarith only [h]
    rw [bumpNe (Ne.symm he)]
    simpa only [if_neg he,zero_add] using h
  intro j hj
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
  simpa only [attempts,if_neg (Ne.symm hne),zero_add] using hz j hm

end Cert.Order
end

/-! ## Purify -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {I : Type*} [DecidableEq I] {S : Finset I} {z : I → ℝ} {A T : I → ℝ → ℝ}

def Bellman (A T : I → ℝ → ℝ) := ∀ (i : I) (q : ℝ), q ∈ Icc (0:ℝ) 1 →
  ∀ x, A i q+(1-q)*x ≤ T i x

theorem prodSafe {l : Plan I} (hz : ∀ i ∈ S, attempts i l ≤ z i) : 0 ≤ ∏ i ∈ S, z i :=
  Finset.prod_nonneg (fun i hi => (attemptsN i _).trans (hz i hi))

theorem mixture {a b p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : a ≤ p*x) (hb : b ≤ q*y) :
    a+b ≤ (p+q)*max x y := by
  rw [add_mul]
  exact add_le_add (ha.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hp))
    (hb.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hq))

theorem purify (ht : Bellman A T) (l : Plan I) (hz : ∀ i ∈ S, attempts i l ≤ z i) :
    ∃ o, From S o ∧ payout A S z l ≤ (∏ i ∈ S, z i)*evaluate T o := by
  induction l generalizing S z with
  | nil => exact ⟨[],⟨List.nodup_nil,by simp⟩,by simp [evaluate,payout]⟩
  | cons e l ih =>
    by_cases he : e.i ∈ S
    · obtain ⟨h₁,h₂⟩ := splitWeights hz
      obtain ⟨a,ha,hx⟩ := ih h₁
      obtain ⟨b,hb,hy⟩ := ih h₂
      have hz' := prodSafe h₂
      have h : e.w*(A e.i e.q*(∏ j ∈ S.erase e.i, z j)+(1-e.q)*payout A (S.erase e.i) z l)
          ≤ (e.w*(∏ j ∈ S.erase e.i, z j))*evaluate T (e.i::b) := by
        rw [mul_assoc,evaluate]
        refine mul_le_mul_of_nonneg_left ?_ e.wnn
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (ht e.i e.q ⟨e.qpos.le,e.qle⟩ (evaluate T b)) hz')
        linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr e.qle)]
      have hm := mixture (prodSafe h₁) (mul_nonneg e.wnn hz') hx h
      rw [← partitionPayout A e l he,prodBump he,← add_mul,add_assoc,neg_add_cancel,add_zero,
        Finset.mul_prod_erase _ _ he] at hm
      rcases le_total (evaluate T a) (evaluate T (e.i::b)) with hle|hle
      · rw [max_eq_right hle] at hm
        exact ⟨e.i::b,prepend hb he,hm⟩
      rw [max_eq_left hle] at hm
      exact ⟨a,ha,hm⟩
    rw [payout,if_neg he]
    apply ih
    intro i hi
    have hn : e.i ≠ i := by rintro h;exact he (h.symm ▸ hi)
    simpa only [attempts,if_neg hn,zero_add] using hz i hi

variable [Fintype I]
theorem pureOrder (ht : Bellman A T) (l : Plan I) (hz : ∀ i, attempts i l ≤ 1) :
    ∃ o : List I, o.Nodup ∧ payout A Finset.univ (fun _ => 1) l ≤ evaluate T o := by
  obtain ⟨o,ho,h⟩ := purify (S:=Finset.univ) (z:=fun _ => 1) ht l (fun i _ => hz i)
  exact ⟨o,ho.1,by simpa using h⟩

end Cert.Order
end

/-! ## Survival -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


open Prophet.Sliding

variable {I : Type*} [DecidableEq I] {m : ℕ}
variable {α x y d : ℝ} {z : I → ℝ} {e : Event I}

structure ChargeOf (z : I → ℝ) (d : ℝ) (e : Event I) : Prop where
  paid : e.w*e.q = z e.i*(1-v d)

def nextZ (z : I → ℝ) (e : Event I) := bump z e.i (-(e.w*e.q))

omit [DecidableEq I] in
theorem makeEvent (hm : 0 < m) (t : I × Fin m) (hz : ∀ i, 0 ≤ z i) (hd : 0 ≤ d) :
    ∃ e : Event I, e.i = t.1 ∧ e.q = quota m t ∧ ChargeOf z d e := by
  have hq := quotaIn hm t
  let w := z t.1*(1-v d)/quota m t
  have hw : 0 ≤ w := div_nonneg
    (mul_nonneg (hz _) (sub_nonneg.mpr ((vDown hd).trans_eq v0))) hq.1.le
  exact ⟨⟨t.1,_,w,hq.1,hq.2,hw⟩,rfl,rfl,⟨div_mul_cancel₀ _ hq.1.ne'⟩⟩

theorem ChargeOf.active (h : ChargeOf z d e) : nextZ z e e.i = z e.i*v d := by
  rw [nextZ,bumpEq,h.paid]
  ring

theorem ChargeOf.nonneg (h : ChargeOf z d e) (hz : ∀ i, 0 ≤ z i) : ∀ i, 0 ≤ nextZ z e i := by
  intro i
  by_cases he : i = e.i
  · rw [he,h.active]
    exact mul_nonneg (hz _) (vp _).le
  rw [nextZ,bumpNe he]
  exact hz _

theorem smaller (z : I → ℝ) (e : Event I) (i : I) : nextZ z e i ≤ z i := by
  by_cases he : i = e.i
  · rw [he,nextZ,bumpEq]
    exact add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg e.wnn e.qpos.le))
  rw [nextZ,bumpNe he]

theorem exposeStep (h : ChargeOf z d e) (l : Plan I) (i : I) (q : ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hb : exposure i q l ≤ nextZ z e i*(1-v a)) :
    exposure i q (e::l) ≤ z i*(1-v ((if e.i = i ∧ e.q ≤ q then 1 else 0)*d+a)) := by
  rw [exposure]
  by_cases he : e.i = i ∧ e.q ≤ q
  · rw [if_pos he,if_pos he,one_mul,vpAdd,← he.1,h.paid]
    rw [← he.1,h.active] at hb
    linarith only [hb]
  rw [if_neg he,if_neg he,zero_mul,zero_add,zero_add]
  exact hb.trans (mul_le_mul_of_nonneg_right (smaller z e i)
    (sub_nonneg.mpr ((vDown ha).trans_eq v0)))

variable [Fintype I]

theorem ChargeOf.global (h : ChargeOf z (cost α y-cost α x) e) (ha : Params α)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : ∏ i, z i = 1-γ α*x) :
    ∏ i, nextZ z e i = 1-γ α*y := by
  rw [nextZ,prodBump (Finset.mem_univ e.i)]
  have he := h.active
  rw [nextZ,bumpEq] at he
  rw [he,mul_right_comm,Finset.mul_prod_erase _ _ (Finset.mem_univ e.i),
    hz,feeSurvival ha hx hy]

theorem ChargeOf.earn (h : ChargeOf z (cost α y-cost α x) e) (ha : Params α)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : ∏ i, z i = 1-γ α*x) (u : ℝ) :
    e.w*u*(∏ i ∈ Finset.univ.erase e.i, z i) = γ α*(u/e.q)*(y-x) := by
  let r := ∏ i ∈ Finset.univ.erase e.i, z i
  have he : z e.i*r = 1-γ α*x := (Finset.mul_prod_erase _ _ (Finset.mem_univ e.i)).trans hz
  have h₁ : e.w*e.q*r = γ α*(y-x) := by
    rw [h.paid,mul_right_comm,he,mul_sub,mul_one,feeSurvival ha hx hy]
    ring
  rw [show γ α*(u/e.q)*(y-x) = γ α*(y-x)*(u/e.q) by ring,← h₁]
  change e.w*u*r = _
  have hq := e.qpos
  field_simp

end Cert.Order
end

/-! ## Execute -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


open Prophet.Sliding

variable {I : Type*} [DecidableEq I] {m : ℕ}
variable {α x : ℝ} {z : I → ℝ} {l : Tape (I × Fin m)}

theorem spentN (ha : Params α) (i : I) (q : ℝ) (hl : Valid l)
    (hx : 0 ≤ x) (hu : x+width l ≤ 1) :
    0 ≤ bill (cost α) (through i m q) x l := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons j l ih =>
    rw [width,← add_assoc] at hu
    have h₁ := le_trans (le_add_of_nonneg_right (widthN hl.2)) hu
    have hf := feeN ha hx (le_add_of_nonneg_right hl.1) h₁
    exact add_nonneg (mul_nonneg (throughN i m q j.1) hf)
      (ih hl.2 (add_nonneg hx hl.1) hu)

def earning (A : I → ℝ → ℝ) (m : ℕ) (t : I × Fin m) := A t.1 (quota m t)/quota m t

variable [Fintype I]

theorem execute (ha : Params α) (hm : 0 < m) (hl : Valid l)
    (hx : 0 ≤ x) (hu : x+width l ≤ 1)
    (hz : ∀ i, 0 ≤ z i) (ht : ∏ i, z i = 1-γ α*x) :
    ∃ L : Plan I,
      (∀ i q, exposure i q L ≤ z i*(1-v (bill (cost α) (through i m q) x l))) ∧
      (∀ A, payout A Finset.univ z L = γ α*bill id (earning A m) x l) := by
  induction l generalizing x z with
  | nil => exact ⟨[],by simp [exposure,bill,v0],by simp [payout,bill]⟩
  | cons j l ih =>
    rw [width,← add_assoc] at hu
    have h₁ := le_trans (le_add_of_nonneg_right (widthN hl.2)) hu
    have h₀ := le_add_of_nonneg_right (a:=x) hl.1
    have hf := feeN ha hx h₀ h₁
    obtain ⟨e,he,hq,hc⟩ := makeEvent hm j.1 hz hf
    obtain ⟨L,hw,hv⟩ := ih hl.2 (add_nonneg hx hl.1) hu (hc.nonneg hz)
      (hc.global ha (h₀.trans h₁) h₁ ht)
    refine ⟨e::L,?_,?_⟩
    · intro i q
      have h := exposeStep hc L i q (spentN ha i q hl.2 (add_nonneg hx hl.1) hu) (hw i q)
      rw [bill,through,← he,← hq]
      exact h
    intro A
    rw [payout,if_pos (Finset.mem_univ _),← nextZ, hv,bill,earning,← hq,← he,
      hc.earn ha (h₀.trans h₁) h₁ ht]
    simp only [fee,id_eq]
    ring

theorem Family.plan {p : I → Profile} (hp : Family p) (ha : Params α) (hm : 0 < m) :
    ∃ L : Plan I,
      (∀ i q, q ∈ Icc (0:ℝ) 1 → exposure i q L ≤ 1-v ((p i).K α (massQ (p i) q))) ∧
      (∀ A, payout A Finset.univ (fun _ => 1) L =
        γ α*(∑ t, earning A m t*size p m t)) := by
  obtain ⟨l,hl,h₁,h₂,h₃⟩ := (hp.funding ha hm).clear (market ha)
  obtain ⟨L,h₄,h₅⟩ := execute ha hm hl (x:=0) (z:=fun _ => 1) le_rfl (by rw [h₁,zero_add])
    (fun _ => zero_le_one) (by simp)
  refine ⟨L,?_,fun A => (h₅ A).trans (congrArg (γ α*·) (h₂ _))⟩
  intro i q hq
  have h := h₄ i q
  rw [one_mul] at h
  exact h.trans (sub_le_sub_left (vDown ((h₃ _ (throughN i m q)).trans
    (grantThrough p ha hm i hq))) _)

end Cert.Order
end

/-! ## AttemptRate -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {I : Type*} (p : Profile) {r q : ℝ}

def factor (p : Profile) (r : ℝ) := v (p.h r)*p.l r/(p.prob r)^2
def unspent (p : Profile) (q r : ℝ) := 1-q/max q (p.prob r)

theorem unspentC (hq : 0 < q) : Continuous (unspent p q) :=
  continuous_const.sub (continuous_const.div (continuous_const.max p.cp)
    (fun _ => (hq.trans_le (le_max_left _ _)).ne'))

theorem unspent0 (hq : 0 < q) : unspent p q 0 = 0 := by
  rw [unspent,(pSpan p).zero,max_eq_left hq.le,div_self hq.ne',sub_self]

theorem unspentEnd (hq : q ≤ 1) : Tendsto (unspent p q) atTop (𝓝 (1-q)) := by
  have hm := (tendsto_const_nhds (x:=q)).max p.probLimit
  rw [max_eq_right hq] at hm
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=q)).div hm one_ne_zero)
  rw [div_one] at h
  exact h

theorem unspentD (hq : 0 < q) (hne : q ≠ p.prob r) :
    HasDerivAt (unspent p q) (if q ≤ p.prob r then q*factor p r else 0) r := by
  rcases hne.lt_or_gt with h|h
  · rw [if_pos h.le]
    have hh := ((hasDerivAt_const r q).div (p.dp r) (hq.trans h).ne').const_sub 1
    rw [show -( (0*p.prob r-q*(v (p.h r)*p.l r))/p.prob r^2) = q*factor p r by
      unfold factor;ring] at hh
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [p.cp.continuousAt.eventually (lt_mem_nhds h)] with t ht
    rw [unspent,max_eq_right (show q < p.prob t from ht).le]
    rfl
  rw [if_neg h.not_ge]
  refine (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [p.cp.continuousAt.eventually (gt_mem_nhds h)] with t ht
  rw [unspent,max_eq_left (show p.prob t < q from ht).le,div_self hq.ne',sub_self]

variable [DecidableEq I] (i : I)

def withheld (p : Profile) (i : I) : Plan I → ℝ → ℝ
  | [] => fun _ => 0
  | e::l => fun r => (if e.i = i then e.w else 0)*unspent p e.q r + withheld p i l r

theorem withheldC (l : Plan I) : Continuous (withheld p i l) := by
  induction l with
  | nil => exact continuous_const
  | cons e l ih => exact (continuous_const.mul (unspentC p e.qpos)).add ih

theorem withheld0 (l : Plan I) : withheld p i l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [withheld,unspent0 p e.qpos,ih,mul_zero,add_zero]

theorem withheldEnd (l : Plan I) :
    Tendsto (withheld p i l) atTop (𝓝 (attempts i l-exposure i 1 l)) := by
  induction l with
  | nil => simp only [withheld,attempts,exposure,sub_zero]; exact tendsto_const_nhds
  | cons e l ih =>
    have h := ((tendsto_const_nhds (x:=if e.i = i then e.w else 0)).mul
      (unspentEnd p e.qle)).add ih
    simp only [attempts,exposure,e.qle,and_true]
    convert h using 2 <;> try rfl
    split <;> ring

theorem withheldD (l : Plan I) (hr : 0 ≤ r)
    (hk : r ∉ l.map (fun e => back p.prob e.q)) :
    HasDerivAt (withheld p i l) (factor p r*exposure i (p.prob r) l) r := by
  induction l with
  | nil => rw [exposure,mul_zero];exact hasDerivAt_const r _
  | cons e l ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at hk
    have hn : e.q ≠ p.prob r := by
      intro h
      exact hk.1 (by rw [h,(pSpan p).bk hr])
    have h := ((unspentD p e.qpos hn).const_mul (if e.i = i then e.w else 0)).add (ih hk.2)
    rw [exposure]
    convert h using 1 <;> try rfl
    by_cases ha : e.i = i <;> by_cases hb : e.q ≤ p.prob r <;> simp [ha,hb]
    ring

end Cert.Order
end

/-! ## Legal -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


open Large

variable {I : Type*} [DecidableEq I] (p : Profile) (i : I) {α : ℝ} (l : Plan I)

theorem attemptIntegral (ha : Params α) (hi : IntegrableOn (p.rate α) (Ioi 0))
    (h : ∀ q, q ∈ Icc (0:ℝ) 1 → exposure i q l ≤ 1-v (p.K α (massQ p q))) :
    attempts i l-exposure i 1 l ≤ ∫ r in Ioi 0, p.rate α r := by
  have hd : ∀ r, 0 < r → r ∉ l.map (fun e => back p.prob e.q) →
      ∃ d, HasDerivAt (fun r => -withheld p i l r) d r ∧ -p.rate α r ≤ d := by
    intro r hr hk
    refine ⟨_,(withheldD p i l hr.le hk).neg,neg_le_neg ?_⟩
    have hm := (pSpan p).mem hr.le
    have he := h (p.prob r) ⟨hm.1,hm.2.le⟩
    rw [massP p hr.le] at he
    exact mul_le_mul_of_nonneg_left he (div_nonneg
      (mul_nonneg (vp _).le (p.lp r hr.le).le) (sq_nonneg _))
  have h₀ : Tendsto (withheld p i l) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := (withheldC p i l).continuousAt (x:=0)
    simpa only [withheld0] using (h₁.continuousWithinAt (s:=Ioi 0)).tendsto
  have ht := ((withheldEnd p i l).comp hiLim).sub (h₀.comp loLim)
  rw [sub_zero] at ht
  refine le_of_tendsto_of_tendsto ht (windows.integral_tendsto_of_countably_generated hi)
    (Eventually.of_forall ?_)
  intro n
  have hh := slopeIntegral (l.map (fun e => back p.prob e.q)) (p.rateC ha).neg
    (withheldC p i l).neg.continuousOn hd (lop n) (leHi n)
  dsimp only [Function.comp_apply]
  rw [restrictW]
  simp only [Pi.neg_apply,MeasureTheory.integral_neg] at hh
  unfold wd
  linarith only [hh]

theorem legal (ha : Params α) (h : Mean α)
    (small : accepted makeTable = true) (bigOK : verify make panels = true)
    (hc : ∀ q, q ∈ Icc (0:ℝ) 1 → exposure i q l ≤ 1-v (p.K α (massQ p q))) :
    attempts i l ≤ 1-p.a/2000 := by
  obtain ⟨hi,hu⟩ := p.individual ha h small bigOK
  have ht := hc 1 ⟨zero_le_one,le_rfl⟩
  rw [massEnd] at ht
  rw [Profile.Load,Profile.terminal] at hu
  linarith only [ht,hu,attemptIntegral p i l ha hi hc]

variable [Fintype I] {m : ℕ} {A T : I → ℝ → ℝ}

theorem Family.order {p : I → Profile} (hp : Family p)
    (ha : Params α) (h : Mean α)
    (small : accepted makeTable = true) (bigOK : verify make panels = true)
    (hm : 0 < m) (ht : Bellman A T) :
    ∃ o : List I, o.Nodup ∧
        γ α*(∑ t, earning A m t*size p m t) ≤ evaluate T o := by
  obtain ⟨l,hc,hv⟩ := hp.plan ha hm
  have hz : ∀ i, attempts i l ≤ 1 := fun i =>
    (legal (p i) i l ha h small bigOK (hc i)).trans (sub_le_self _ (by have := (p i).ap;positivity))
  obtain ⟨o,ho,he⟩ := pureOrder ht l hz
  rw [hv] at he
  exact ⟨o,ho,he⟩

end Cert.Order
end

/-! ## Layers -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {I L : Type*}

/-- Columns in a chain of marginal tails indexed by reward level. -/
structure Tails (Q : I → L → ℝ) : Prop where
  prob : ∀ i k, Q i k ∈ Icc (0:ℝ) 1
  chain : ∀ k l, (∀ i, Q i k ≤ Q i l) ∨ (∀ i, Q i l ≤ Q i k)

def area [Fintype L] (Q : I → L → ℝ) (d : L → ℝ) (i : I) (q : ℝ) :=
  ∑ k, d k*min q (Q i k)

def exceed [Fintype I] (Q : I → L → ℝ) (k : L) := 1-∏ i, (1-Q i k)

def benchmark [Fintype I] [Fintype L] (Q : I → L → ℝ) (d : L → ℝ) :=
  ∑ k, d k*exceed Q k

variable {Q : I → L → ℝ} {d : L → ℝ} {T : I → ℝ → ℝ}

theorem Tails.noLoss [Fintype L] (h : Tails Q) (ht : Bellman (area Q d) T) (i : I) (x : ℝ) :
    x ≤ T i x := by
  have he := ht i 0 ⟨le_rfl,zero_le_one⟩ x
  simpa only [area,min_eq_left (h.prob i _).1,mul_zero,Finset.sum_const_zero,zero_add,sub_zero,
    one_mul] using he

theorem extendOrder (hn : ∀ i x, x ≤ T i x) (a b : List I) :
    evaluate T b ≤ evaluate T (a++b) := by
  induction a with
  | nil => exact le_rfl
  | cons i a ih => exact ih.trans (hn i _)

variable [Fintype I]
def Full (o : List I) := o.Nodup ∧ ∀ i, i ∈ o

theorem bestOrder (hn : ∀ i x, x ≤ T i x) :
    ∃ o : List I, Full o ∧ ∀ a : List I, a.Nodup → evaluate T a ≤ evaluate T o := by
  classical
  let l := (Finset.univ : Finset I).toList
  let z := l.permutations.toFinset
  have hz : z.Nonempty := ⟨l,List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl _))⟩
  obtain ⟨o,ho,hmax⟩ := Finset.exists_max_image z (evaluate T) hz
  have hp : o.Perm l := List.mem_permutations.mp (List.mem_toFinset.mp ho)
  have hall : ∀ i, i ∈ l := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  refine ⟨o,⟨hp.symm.nodup (Finset.nodup_toList _),fun i => hp.mem_iff.mpr (hall i)⟩,?_⟩
  intro a ha
  let b := (Finset.univ.filter (fun i => i ∉ a)).toList
  have hb : ∀ i, i ∈ b ↔ i ∉ a := by simp [b]
  have hab : (b++a).Nodup :=
    (Finset.nodup_toList _).append ha (List.disjoint_left.mpr fun {i} h => (hb i).mp h)
  have hh := (List.perm_ext_iff_of_nodup hab (Finset.nodup_toList (Finset.univ : Finset I))).mpr
    (by intro i; rw [List.mem_append,hb];simp [or_comm,em])
  exact (extendOrder hn b a).trans
    (hmax _ (List.mem_toFinset.mpr (List.mem_permutations.mpr hh)))

end Cert.Order
end

/-! ## LayerReward -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {m : ℕ} {δ x y q b r : ℝ}

/-- Upper area implies that errors from approximating a tail are paid only once. -/
theorem chordLoss (hq : 0 < q) (hn : 0 ≤ b) {z : ℝ} (hu : b ≤ q*z)
    (hd : 0 ≤ δ) (hx : x ≤ y+δ) :
    b*(min q x/q)-δ*z ≤ b*(min q y/q) := by
  have h : min q x ≤ min q y+δ := by
    rw [← min_add_add_right]
    exact min_le_min (le_add_of_nonneg_right hd) hx
  have hi := mul_le_mul_of_nonneg_left h hn
  rw [← mul_div_assoc,← mul_div_assoc,div_sub' hq.ne']
  exact (div_le_div_iff_of_pos_right hq).mpr (by
    linarith only [hi,mul_le_mul_of_nonneg_left hu hd])

theorem robustItem (p : Profile) (hr : 0 ≤ r) (hm : 0 < m)
    (hd : 0 ≤ δ) (hx : p.prob r ≤ y+δ) :
    p.m r-1/m-δ ≤ ∑ j : Fin m, lengthOf p m j*(min (node m (j.val+1)) y/node m (j.val+1)) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j : Fin m => fun _ =>
    chordLoss (z:=sideAt p m j-sideAt p m (j.val+1)) (nodeP hm j) (lengthP p j.isLt).le
      (chord p (nodeN m j) (nodeStep hm j) (nodeU hm j.isLt)).upper hd hx)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun j => sideAt p m j-sideAt p m (j+1)),
    Finset.sum_range_sub'] at h
  simp only [sideAt,node0,nodeM hm,otherZero,otherEnd,sub_zero,mul_one] at h
  exact (sub_le_sub (itemReward p hr hm) (le_refl δ)).trans h

variable {I L : Type*} [Fintype I] {p : I → Profile} {Q : I → L → ℝ}
def score (p : I → Profile) (m : ℕ) (Q : I → L → ℝ) (k : L) :=
  ∑ t : I × Fin m, size p m t*(min (quota m t) (Q t.1 k)/quota m t)

theorem Family.scoreLo (hp : Family p) (hr : 0 ≤ r) (hm : 0 < m)
    (hd : 0 ≤ δ) {k : L} (hx : ∀ i, (p i).prob r ≤ Q i k+δ) :
    1-v r-Fintype.card I*(1/m+δ) ≤ score p m Q k := by
  rw [score,Fintype.sum_prod_type]
  have h := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => robustItem (p i) hr hm hd (hx i))
  simp only [Finset.sum_sub_distrib,hp.totalM hr,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at h
  rw [mul_add,← sub_sub]
  exact h

variable [Fintype L]

theorem totalScore (p : I → Profile) (m : ℕ) (Q : I → L → ℝ) (d : L → ℝ) :
    (∑ t, earning (area Q d) m t*size p m t) = ∑ k, d k*score p m Q k := by
  simp only [earning,area,score,Finset.sum_div,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

end Cert.Order
end

/-! ## NearTails -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


open Large

variable {I L : Type*} {x y : I → ℝ} {α δ : ℝ}

theorem prodDrift (hd : 0 ≤ δ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (hy : ∀ i, y i ∈ Icc (0:ℝ) 1) (he : ∀ i, y i ≤ x i+δ) (S : Finset I) :
    (∏ i ∈ S, y i) ≤ (∏ i ∈ S, x i)+S.card*δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one]
    have h₁ := Finset.prod_nonneg (s:=S) (fun i _ => (hy i).1)
    have h₂ := Finset.prod_le_one (s:=S) (fun i _ => (hy i).1) (fun i _ => (hy i).2)
    have h₃ : (0:ℝ) ≤ S.card*δ := by positivity
    linarith only [mul_le_mul_of_nonneg_right (he i) h₁,
      mul_le_mul_of_nonneg_left ih (hx i).1,mul_le_mul_of_nonneg_right (hx i).2 h₃,
      mul_le_mul_of_nonneg_left h₂ hd]

variable [Fintype I] {p : I → Profile} {Q : I → L → ℝ} {m : ℕ}

def Near (p : I → Profile) (Q : I → L → ℝ) (δ : ℝ) :=
  ∀ k, ∃ r, 0 ≤ r ∧ ∀ i, |(p i).prob r-Q i k| ≤ δ

theorem Family.approxScore (hp : Family p) (hQ : Tails Q)
    (hm : 0 < m) (hn : Near p Q (1/m)) (k : L) :
    exceed Q k-Fintype.card I*(3/m) ≤ score p m Q k := by
  have hd : (0:ℝ) ≤ 1/m := by positivity
  obtain ⟨r,hr,h⟩ := hn k
  have h₁ := hp.scoreLo (Q:=Q) hr hm hd (k:=k)
    (fun i => by linarith only [(abs_le.mp (h i)).2])
  have h₂ := prodDrift (x:=fun i => 1-Q i k) (y:=fun i => 1-(p i).prob r) hd
    (fun i => ⟨sub_nonneg.mpr (hQ.prob i k).2,sub_le_self _ (hQ.prob i k).1⟩)
    (fun i => ⟨sub_nonneg.mpr ((pSpan (p i)).mem hr).2.le,sub_le_self _ ((p i).p0 hr)⟩)
    (fun i => by linarith only [(abs_le.mp (h i)).1]) Finset.univ
  rw [hp.prod hr,Finset.card_univ] at h₂
  unfold exceed
  rw [show 3/(m:ℝ) = 3*(1/m) by ring]
  linarith only [h₁,h₂]

variable [Fintype L] {d : L → ℝ} {T : I → ℝ → ℝ}

theorem Family.approxLower (hp : Family p)
    (ha : Params α) (h : Mean α)
    (small : accepted makeTable = true) (bigOK : verify make panels = true)
    (hQ : Tails Q) (hd : ∀ k, 0 ≤ d k) (ht : Bellman (area Q d) T)
    (hm : 0 < m) (hn : Near p Q (1/m)) :
    ∃ o : List I, o.Nodup ∧
      γ α*(benchmark Q d-(∑ k, d k)*Fintype.card I*(3/m)) ≤ evaluate T o := by
  classical
  obtain ⟨o,ho,he⟩ := hp.order ha h small bigOK hm ht
  rw [totalScore] at he
  refine ⟨o,ho,le_trans (mul_le_mul_of_nonneg_left ?_ (γpos ha).le) he⟩
  have hi := Finset.sum_le_sum (s:=Finset.univ) (fun k _ =>
    mul_le_mul_of_nonneg_left (hp.approxScore hQ hm hn k) (hd k))
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at hi
  rw [benchmark,mul_assoc]
  exact hi

end Cert.Order
end

/-! ## Trapezoid -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


/-- Smooth primitive of a linear ramp from zero to one. -/
def ramp (e t : ℝ) := (max 0 t^2-max 0 (t-e)^2)/(2*e)
def rampD (e t : ℝ) := (max 0 t-max 0 (t-e))/e
def pieceArea (x y e t : ℝ) := ramp e (t-x)-ramp e (t-(y-e))
def trapezoid (x y e t : ℝ) := rampD e (t-x)-rampD e (t-(y-e))

variable {e t x y : ℝ}
theorem dRamp (e t : ℝ) : HasDerivAt (ramp e) (rampD e t) t := by
  have h := (dposSq (t-e)).comp t ((hasDerivAt_id' t).sub_const e)
  have hd := ((dposSq t).sub h).div_const (2*e)
  convert hd using 1 <;> try rfl
  unfold rampD
  ring

theorem rampLow (he : 0 < e) (ht : t ≤ 0) : ramp e t = 0 ∧ rampD e t = 0 := by
  simp [ramp,rampD,max_eq_left ht,max_eq_left (show t-e ≤ 0 from by linarith only [he,ht])]

theorem rampHigh (he : 0 < e) (ht : e ≤ t) : ramp e t = t-e/2 ∧ rampD e t = 1 := by
  rw [ramp,rampD,max_eq_right (he.le.trans ht),max_eq_right (sub_nonneg.mpr ht)]
  constructor <;> field_simp <;> ring

theorem rampSlope (he : 0 < e) (t : ℝ) : rampD e t ∈ Icc (0:ℝ) 1 := by
  rcases le_total t 0 with h|h
  · rw [(rampLow he h).2]
    exact ⟨le_rfl,zero_le_one⟩
  rcases le_total e t with ht|ht
  · rw [(rampHigh he ht).2]
    exact ⟨zero_le_one,le_rfl⟩
  rw [rampD,max_eq_right h,max_eq_left (sub_nonpos.mpr ht),sub_zero]
  exact ⟨div_nonneg h he.le,(div_le_one he).mpr ht⟩

theorem trapD (x y e t : ℝ) : HasDerivAt (pieceArea x y e) (trapezoid x y e t) t := by
  have h := fun u => (dRamp e (t-u)).comp t ((hasDerivAt_id' t).sub_const u)
  simpa only [mul_one] using! (h x).sub (h (y-e))

theorem trapC (x y e : ℝ) : Continuous (trapezoid x y e) := by
  have h : Continuous (rampD e) := (continuous_const.max continuous_id |>.sub
    (continuous_const.max (continuous_id.sub continuous_const))).div_const e
  exact (h.comp (continuous_id.sub continuous_const)).sub (h.comp (continuous_id.sub continuous_const))

theorem trapLow (he : 0 < e) (hw : 2*e ≤ y-x) (ht : t ≤ x) :
    pieceArea x y e t = 0 ∧ trapezoid x y e t = 0 := by
  obtain ⟨h₀,h₁⟩ := rampLow he (sub_nonpos.mpr ht)
  obtain ⟨h₂,h₃⟩ := rampLow he (show t-(y-e) ≤ 0 from by linarith only [he,hw,ht])
  simp only [pieceArea,trapezoid,h₀,h₁,h₂,h₃,sub_zero,and_self]

theorem trapHigh (he : 0 < e) (hw : 2*e ≤ y-x) (ht : y ≤ t) :
    pieceArea x y e t = y-x-e ∧ trapezoid x y e t = 0 := by
  obtain ⟨h₀,h₁⟩ := rampHigh he (show e ≤ t-x from by linarith only [he,hw,ht])
  obtain ⟨h₂,h₃⟩ := rampHigh he (show e ≤ t-(y-e) from by linarith only [ht])
  rw [pieceArea,trapezoid,h₀,h₁,h₂,h₃,sub_self]
  exact ⟨by ring,rfl⟩

theorem trapIn (he : 0 < e) (hw : 2*e ≤ y-x) (t : ℝ) :
    trapezoid x y e t ∈ Icc (0:ℝ) 1 := by
  rcases le_total t (y-e) with h|h
  · rw [trapezoid,(rampLow he (sub_nonpos.mpr h)).2,sub_zero]
    exact rampSlope he _
  rw [trapezoid,(rampHigh he (show e ≤ t-x from by linarith only [h,hw])).2]
  have ht := rampSlope he (t-(y-e))
  exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

end Cert.Order
end

/-! ## Splice -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {u x y e d : ℝ} {p : Profile}

structure Flat (p : Profile) (u x : ℝ) : Prop where
  slope : ∀ t, x ≤ t → p.l t = u
  line : ∀ t, x ≤ t → p.h t = p.h x+u*(t-x)

def straight (hu : u ∈ Ioo (0:ℝ) 1) : Profile where
  h := fun t => u*t
  l := fun _ => u
  start := mul_zero _
  dh := fun t => by simpa only [mul_one] using ((hasDerivAt_id' t).const_mul u)
  cl := continuous_const
  lp := fun _ _ => hu.1
  lu := fun _ _ => hu.2
  toTop := tendsto_id.const_mul_atTop hu.1
  otherTop := by
    have h := (tendsto_id (α:=ℝ) (x:=atTop)).const_mul_atTop (sub_pos.mpr hu.2)
    exact h.congr' (Eventually.of_forall (fun t => by simp only [id_eq];ring))

theorem straightFlat (hu : u ∈ Ioo (0:ℝ) 1) : Flat (straight hu) u 0 :=
  ⟨fun _ _ => rfl,fun _ _ => by simp [straight]⟩

theorem openMix (hu : u ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : u+(d-u)*t ∈ Ioo (0:ℝ) 1 := by
  rcases le_total d u with h|h
  · refine ⟨?_,?_⟩
    · linarith only [hd.1,mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h) (sub_nonneg.mpr ht.2)]
    linarith only [hu.2,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht.1]
  refine ⟨?_,?_⟩
  · linarith only [hu.1,mul_nonneg (sub_nonneg.mpr h) ht.1]
  linarith only [hd.2,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.2)]

theorem newSlope (hf : Flat p u x) (hu : u ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (he : 0 < e) (hw : 2*e ≤ y-x) (t : ℝ) (ht : 0 ≤ t) :
    p.l t+(d-u)*trapezoid x y e t ∈ Ioo (0:ℝ) 1 := by
  rcases le_total t x with hl|hl
  · rw [(trapLow he hw hl).2,mul_zero,add_zero]
    exact ⟨p.lp t ht,p.lu t ht⟩
  rw [hf.slope t hl]
  exact openMix hu hd (trapIn he hw t)

def splice (hf : Flat p u x) (hu : u ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (hx : 0 ≤ x) (he : 0 < e) (hw : 2*e ≤ y-x) : Profile where
  h := fun t => p.h t+(d-u)*pieceArea x y e t
  l := fun t => p.l t+(d-u)*trapezoid x y e t
  start := by rw [p.start,(trapLow he hw hx).1,mul_zero,zero_add]
  dh := fun t => (p.dh t).add ((trapD x y e t).const_mul (d-u))
  cl := p.cl.add (continuous_const.mul (trapC x y e))
  lp := fun t ht => (newSlope hf hu hd he hw t ht).1
  lu := fun t ht => (newSlope hf hu hd he hw t ht).2
  toTop := by
    apply (tendsto_atTop_add_const_right atTop ((d-u)*(y-x-e)) p.toTop).congr'
    filter_upwards [eventually_ge_atTop y] with t ht
    rw [(trapHigh he hw ht).1]
  otherTop := by
    apply (tendsto_atTop_add_const_right atTop (-((d-u)*(y-x-e))) p.otherTop).congr'
    filter_upwards [eventually_ge_atTop y] with t ht
    rw [(trapHigh he hw ht).1]
    ring

theorem spliceFlat (hf : Flat p u x) (hu : u ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (hx : 0 ≤ x) (he : 0 < e) (hw : 2*e ≤ y-x) : Flat (splice hf hu hd hx he hw) u y := by
  have hxy : x ≤ y := by linarith only [he,hw]
  constructor
  · intro t ht
    simp only [splice,(trapHigh he hw ht).2,hf.slope t (hxy.trans ht),mul_zero,add_zero]
  intro t ht
  simp only [splice,(trapHigh he hw ht).1,(trapHigh he hw (le_refl y)).1,
    hf.line t (hxy.trans ht),hf.line y hxy]
  ring

end Cert.Order
end

/-! ## AppendKnot -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {I : Type*} [Fintype I] [Nontrivial I]
variable {p : I → Profile} {x y u : ℝ}

theorem interior {d : I → ℝ} (hd : ∀ i, 0 < d i) (ht : ∑ i, d i = 1) (i : I) :
    d i ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨hd i,(Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (hd j)
    (fun k _ _ => (hd k).le)).trans_eq ht⟩

theorem equalShare (I : Type*) [Fintype I] [Nontrivial I] :
    ∃ u : ℝ, u ∈ Ioo (0:ℝ) 1 ∧ ∑ _ : I, u = 1 := by
  let u : ℝ := 1/Fintype.card I
  have hp := (show (0:ℝ) < Fintype.card I by exact_mod_cast Fintype.card_pos)
  have ht : ∑ _ : I, u = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold u
    field_simp
  exact ⟨u,interior (fun _ => one_div_pos.mpr hp) ht (Classical.arbitrary I),ht⟩

theorem fitKnot {a : I → ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hs : ∑ _ : I, u = 1)
    (h : ∀ i, 0 < a i) (ht : ∑ i, a i = y-x) :
    ∃ e : ℝ, 0 < e ∧ 2*e ≤ y-x ∧
      ∃ d : I → ℝ, (∀ i, d i ∈ Ioo (0:ℝ) 1) ∧ ∑ i, d i = 1 ∧
        ∀ i, u*(y-x)+(d i-u)*(y-x-e) = a i := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  let e := min ((y-x)/2) (a j)
  have hy : 0 < y-x :=
    (Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty).trans_eq ht
  have he : 0 < e := lt_min (by positivity) (h j)
  have hw : 2*e ≤ y-x := by linarith only [show e ≤ (y-x)/2 from min_le_left _ _]
  have hn : 0 < y-x-e := by linarith only [he,hw]
  let d := fun i => (a i-u*e)/(y-x-e)
  have hd : ∀ i, 0 < d i := by
    intro i
    have hi : e ≤ a i := (min_le_right _ _).trans (hj i (Finset.mem_univ i))
    exact div_pos (sub_pos.mpr ((mul_lt_of_lt_one_left he hu.2).trans_le hi)) hn
  have ht' : ∑ i, d i = 1 := by
    unfold d
    rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul,hs,ht,one_mul,div_self hn.ne']
  refine ⟨e,he,hw,d,interior hd ht',ht',fun i => ?_⟩
  rw [sub_mul,show d i*(y-x-e) = a i-u*e from div_mul_cancel₀ _ hn.ne']
  ring

theorem appendKnot {v : I → ℝ} (hp : Family p) (hx : 0 ≤ x)
    (hu : u ∈ Ioo (0:ℝ) 1) (hs : ∑ _ : I, u = 1)
    (hf : ∀ i, Flat (p i) u x) (hy : ∑ i, v i = y) (h : ∀ i, (p i).h x < v i) :
    ∃ q : I → Profile, Family q ∧ (∀ i, Flat (q i) u y) ∧
      (∀ i, (q i).h y = v i) ∧ ∀ i t, t ≤ x → (q i).h t = (p i).h t := by
  obtain ⟨e,he,hw,d,hd,ht,hk⟩ := fitKnot (x:=x) (y:=y) (a:=fun i => v i-(p i).h x)
    hu hs (fun i => sub_pos.mpr (h i)) (by rw [Finset.sum_sub_distrib,hy,hp.totalH hx])
  refine ⟨fun i => splice (hf i) hu (hd i) hx he hw,?_,
    fun i => spliceFlat (hf i) hu (hd i) hx he hw,?_,?_⟩
  · intro r hr
    simp only [splice,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
      hp r hr,ht,hs,sub_self,zero_mul,add_zero]
  · intro i
    simp only [splice,(trapHigh he hw (le_refl y)).1,
      (hf i).line y (show x ≤ y from by linarith only [hw,he])]
    linarith only [hk i]
  intro i t ht'
  simp only [splice,(trapLow he hw ht').1,mul_zero,add_zero]

end Cert.Order
end

/-! ## Interpolate -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {I L : Type*}

structure Grid (g : I → L → ℝ) : Prop where
  positive : ∀ i k, 0 < g i k
  order : ∀ k l, (∀ i, g i k < g i l) ∨ (∀ i, g i k = g i l) ∨ (∀ i, g i l < g i k)

variable [Fintype I] {g : I → L → ℝ}
def rank (g : I → L → ℝ) (k : L) := ∑ i, g i k

structure Hits (g : I → L → ℝ) (S : Finset L) (u x : ℝ) (p : I → Profile) : Prop where
  fam : Family p
  flat : ∀ i, Flat (p i) u x
  fit : ∀ k ∈ S, ∀ i, (p i).h (rank g k) = g i k
  max : ∀ k ∈ S, rank g k ≤ x
  endAt : x = 0 ∨ ∃ k ∈ S, x = rank g k

variable [Nontrivial I] {u : ℝ}

theorem Grid.pos (hg : Grid g) (k : L) : 0 < rank g k :=
  Finset.sum_pos (fun i _ => hg.positive i k) Finset.univ_nonempty

theorem Grid.compare (hg : Grid g) {k l : L} (h : rank g k ≤ rank g l) :
    (∀ i, g i k < g i l) ∨ (∀ i, g i k = g i l) := by
  rcases hg.order k l with hl|he|hu
  · exact Or.inl hl
  · exact Or.inr he
  exact False.elim (not_lt_of_ge h
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hu i)))

theorem Grid.hit (hg : Grid g) (hu : u ∈ Ioo (0:ℝ) 1) (hs : ∑ _ : I, u = 1) (S : Finset L) :
    ∃ x p, Hits g S u x p := by
  classical
  induction S using Finset.induction_on_max_value (rank g) with
  | empty =>
    refine ⟨0,fun _ => straight hu,fun _ _ => hs,fun _ => straightFlat hu,by simp,by simp,Or.inl rfl⟩
  | insert k S _ hmax ih =>
    obtain ⟨x,p,hp⟩ := ih
    have he : 0 ≤ x ∧ ((∀ i, (p i).h x < g i k) ∨ (x = rank g k ∧ ∀ i, (p i).h x = g i k)) := by
      rcases hp.endAt with h|⟨l,hl,h⟩
      · rw [h]
        exact ⟨le_rfl,Or.inl fun i => by rw [(p i).start];exact hg.positive i k⟩
      rw [h]
      refine ⟨(hg.pos l).le,?_⟩
      rcases hg.compare (hmax l hl) with h'|h'
      · exact Or.inl fun i => (hp.fit l hl i).trans_lt (h' i)
      exact Or.inr ⟨Finset.sum_congr rfl (fun i _ => h' i),fun i => (hp.fit l hl i).trans (h' i)⟩
    have hq : ∃ q : I → Profile, Family q ∧ (∀ i, Flat (q i) u (rank g k)) ∧
        (∀ i, (q i).h (rank g k) = g i k) ∧ ∀ i t, t ≤ x → (q i).h t = (p i).h t := by
      rcases he.2 with hl|⟨hx,hh⟩
      · exact appendKnot hp.fam he.1 hu hs hp.flat rfl hl
      rw [← hx]
      exact ⟨p,hp.fam,hp.flat,hh,fun _ _ _ => rfl⟩
    obtain ⟨q,hf,ht,hnew,hold⟩ := hq
    refine ⟨rank g k,q,hf,ht,?_,?_,Or.inr ⟨k,Finset.mem_insert_self ..,rfl⟩⟩
    · intro l hl i
      rcases Finset.mem_insert.mp hl with h|h
      · rw [h]; exact hnew i
      exact (hold i _ (hp.max _ h)).trans (hp.fit _ h i)
    intro l hl
    rcases Finset.mem_insert.mp hl with h|h
    · rw [h]
    exact hmax _ h

theorem Grid.interpolate [Fintype L] (hg : Grid g) :
    ∃ p : I → Profile, Family p ∧ ∀ k i, (p i).h (rank g k) = g i k := by
  obtain ⟨u,hu,hs⟩ := equalShare I
  obtain ⟨_,p,hp⟩ := hg.hit hu hs Finset.univ
  exact ⟨p,hp.fam,fun k => hp.fit k (Finset.mem_univ _)⟩

end Cert.Order
end

/-! ## SmoothTails -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {I L : Type*} [Fintype I] {Q : I → L → ℝ} {δ a b : ℝ}

def center (Q : I → L → ℝ) (k : L) := (1+∑ i, Q i k)/(2+Fintype.card I)
def mix (δ a b : ℝ) := (1-δ)*a+δ*b
def tilt (Q : I → L → ℝ) (δ : ℝ) (i : I) (k : L) := mix δ (Q i k) (center Q k)
def hazard (q : ℝ) := -log (1-q)
def knots (Q : I → L → ℝ) (δ : ℝ) (i : I) (k : L) := hazard (tilt Q δ i k)

theorem Tails.centerIn (h : Tails Q) (k : L) : center Q k ∈ Ioo (0:ℝ) 1 := by
  have ha := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (h.prob i k).1)
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h.prob i k).2)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hb
  unfold center
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith only [hb])⟩

theorem mixIn (hd : δ ∈ Ioc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    mix δ a b ∈ Ioo (0:ℝ) 1 := by
  have he := sub_nonneg.mpr hd.2
  exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg he ha.1) (mul_pos hd.1 hb.1),
    (add_lt_add_of_le_of_lt (mul_le_of_le_one_right he ha.2)
      (mul_lt_of_lt_one_right hd.1 hb.2)).trans_eq (sub_add_cancel _ _)⟩

theorem mixClose (hd : δ ∈ Ioc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    |mix δ a b-a| ≤ δ := by
  rw [show mix δ a b-a = δ*(b-a) by unfold mix;ring,abs_mul,abs_of_pos hd.1]
  apply mul_le_of_le_one_right hd.1.le
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem Tails.tilted (h : Tails Q) (hd : δ ∈ Ioc (0:ℝ) 1) (i : I) (k : L) :
    tilt Q δ i k ∈ Ioo (0:ℝ) 1 := mixIn hd (h.prob i k) (h.centerIn k)

theorem Tails.ordered (h : Tails Q) (hd : δ ∈ Ioc (0:ℝ) 1) {k l : L}
    (hl : ∀ i, Q i k ≤ Q i l) :
    (∀ i, knots Q δ i k < knots Q δ i l) ∨ (∀ i, knots Q δ i k = knots Q δ i l) := by
  by_cases he : ∀ i, Q i k = Q i l
  · have hc : center Q k = center Q l := by simp only [center,he]
    exact Or.inr fun i => by rw [knots,knots,tilt,tilt,he,hc]
  push Not at he
  obtain ⟨j,hj⟩ := he
  have hc : center Q k < center Q l :=
    div_lt_div_of_pos_right (by
      apply add_lt_add_of_le_of_lt le_rfl
      exact Finset.sum_lt_sum (fun i _ => hl i)
        ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hl j) hj⟩) (by positivity)
  left
  intro i
  have ht : tilt Q δ i k < tilt Q δ i l :=
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hl i) (sub_nonneg.mpr hd.2))
      (mul_lt_mul_of_pos_left hc hd.1)
  exact neg_lt_neg (Real.log_lt_log (sub_pos.mpr (h.tilted hd i l).2)
    (sub_lt_sub_left ht _))

theorem Tails.grid (h : Tails Q) (hd : δ ∈ Ioc (0:ℝ) 1) : Grid (knots Q δ) := by
  constructor
  · intro i k
    have ht := h.tilted hd i k
    exact neg_pos.mpr (Real.log_neg (sub_pos.mpr ht.2) (sub_lt_self _ ht.1))
  intro k l
  rcases h.chain k l with h'|h'
  · rcases h.ordered hd h' with h₁|h₁
    · exact Or.inl h₁
    exact Or.inr (Or.inl h₁)
  rcases h.ordered hd h' with h₁|h₁
  · exact Or.inr (Or.inr h₁)
  exact Or.inr (Or.inl fun i => (h₁ i).symm)

theorem Tails.approximate [Fintype L] [Nontrivial I] (h : Tails Q) (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∃ p : I → Profile, Family p ∧ Near p Q δ := by
  obtain ⟨p,hp,hq⟩ := (h.grid hd).interpolate
  refine ⟨p,hp,fun k => ⟨_,((h.grid hd).pos k).le,fun i => ?_⟩⟩
  rw [Profile.prob,hq,knots,hazard,v,neg_neg,Real.exp_log (sub_pos.mpr (h.tilted hd i k).2),
    sub_sub_cancel]
  exact mixClose hd (h.prob i k) (h.centerIn k)

end Cert.Order
end

/-! ## TailBound -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


open Large

variable {I L : Type*} [Fintype I] [Fintype L] {Q : I → L → ℝ} {d : L → ℝ}
variable {T : I → ℝ → ℝ} {α : ℝ}

theorem tailsMany [Nontrivial I]
    (ha : Params α) (h : Mean α)
    (small : accepted makeTable = true) (bigOK : verify make panels = true)
    (hQ : Tails Q) (hd : ∀ k, 0 ≤ d k) (ht : Bellman (area Q d) T) :
    ∃ o : List I, Full o ∧ γ α*benchmark Q d ≤ evaluate T o := by
  obtain ⟨o,ho,hh⟩ := bestOrder (hQ.noLoss ht)
  refine ⟨o,ho,?_⟩
  have hl := ((tendsto_const_nhds (x:=benchmark Q d)).sub
    ((tendsto_const_div_atTop_nhds_zero_nat (3:ℝ)).const_mul
      ((∑ k, d k)*Fintype.card I))).const_mul (γ α)
  rw [mul_zero,sub_zero] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have hd' : 1/(m:ℝ) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hm)⟩
  obtain ⟨p,hp,hn⟩ := hQ.approximate hd'
  obtain ⟨b,hb,hu⟩ := hp.approxLower ha h small bigOK hQ hd ht hm hn
  exact hu.trans (hh b hb)

theorem γle (ha : Params α) : γ α ≤ 1 :=
  (div_le_one (add_pos zero_lt_one ha.pos)).mpr (le_add_of_nonneg_right ha.pos.le)

/-- A finite family of tails, with arbitrary ties and any nonnegative layer widths.
    The conclusion concerns one full deterministic permutation of the offers. -/
theorem tailBound
    (ha : Params α) (h : Mean α)
    (small : accepted makeTable = true) (bigOK : verify make panels = true)
    (hQ : Tails Q) (hd : ∀ k, 0 ≤ d k) (ht : Bellman (area Q d) T) :
    ∃ o : List I, Full o ∧ γ α*benchmark Q d ≤ evaluate T o := by
  cases subsingleton_or_nontrivial I with
  | inr => exact tailsMany ha h small bigOK hQ hd ht
  | inl =>
    cases isEmpty_or_nonempty I with
    | inl =>
      exact ⟨[],⟨List.nodup_nil,isEmptyElim⟩,by simp [benchmark,exceed,evaluate]⟩
    | inr hi =>
      obtain ⟨i⟩ := hi
      have he : benchmark Q d = ∑ k, d k*Q i k := by
        simp only [benchmark,exceed,Fintype.prod_subsingleton _ i,sub_sub_cancel]
      have hh := ht i 1 ⟨zero_le_one,le_rfl⟩ 0
      simp only [area,min_eq_right (hQ.prob i _).2,mul_zero,add_zero] at hh
      refine ⟨[i],⟨by simp,fun j => by simp [Subsingleton.elim j i]⟩,?_⟩
      rw [he]
      exact (mul_le_of_le_one_left (Finset.sum_nonneg (fun k _ =>
        mul_nonneg (hd k) (hQ.prob i k).1)) (γle ha)).trans hh

end Cert.Order
end

/-! ## RewardGrid -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


/-- k+1 is the higher endpoint of cell k. -/
def height (d : ℝ) (k : ℕ) : ℝ := k*d
def increment (d x : ℝ) (k : ℕ) := max x (height d (k+1)) - max x (height d k)
def payAt (d y : ℝ) (f : ℕ → ℝ) (k : ℕ) := if height d (k+1) ≤ y then f k else 0

variable {d x y : ℝ} {n : ℕ}

theorem height0 (d : ℝ) : height d 0 = 0 := by simp [height]
theorem heightNext (d : ℝ) (k : ℕ) : height d (k+1) = height d k + d := by
  simp [height,add_mul]
theorem heightN (hd : 0 ≤ d) (k : ℕ) : 0 ≤ height d k := by unfold height;positivity

theorem incrementWidth (hd : 0 ≤ d) (x : ℝ) (k : ℕ) : increment d x k ∈ Icc (0:ℝ) d := by
  rw [increment,heightNext]
  refine ⟨sub_nonneg.mpr (max_le_max le_rfl (le_add_of_nonneg_right hd)),?_⟩
  rw [sub_le_iff_le_add',← max_add_add_right]
  exact max_le_max (le_add_of_nonneg_right hd) le_rfl

theorem remainder (d x : ℝ) (n : ℕ) :
    (∑ k : Fin n, (d-increment d x k)) ≤ max x 0 := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fin.sum_univ_eq_sum_range]
  unfold increment
  rw [Finset.sum_range_sub (fun k => max x (height d k)),height0]
  have h : (n:ℝ)*d ≤ max x (height d n) := le_max_right _ _
  linarith only [h]

theorem paidLe (hd : 0 ≤ d) (hy : 0 ≤ y) (x : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, payAt d y (increment d x) k) ≤
      max x (min y (height d n))-max x 0 := by
  induction n with
  | zero => simp [height0,min_eq_right hy]
  | succ n ih =>
    rw [Finset.sum_range_succ,payAt]
    have hl : height d n ≤ height d (n+1) := by rw [heightNext]; exact le_add_of_nonneg_right hd
    split
    · rename_i h
      rw [min_eq_right h,increment]
      rw [min_eq_right (hl.trans h)] at ih
      linarith only [ih]
    rw [add_zero]
    exact ih.trans (sub_le_sub (max_le_max le_rfl (min_le_min le_rfl hl)) le_rfl)

theorem paidUpper (hd : 0 ≤ d) (hy : 0 ≤ y) (x : ℝ) (n : ℕ) :
    (∑ k : Fin n, payAt d y (increment d x) k) ≤ max x y-max x 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact (paidLe hd hy x n).trans (sub_le_sub
    (max_le_max le_rfl (min_le_left _ _)) le_rfl)

theorem paidLower (hd : 0 ≤ d) (y : ℝ) (n : ℕ) :
    min y (height d n)-d ≤ ∑ k ∈ Finset.range n, payAt d y (fun _ => d) k := by
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,height0]
    exact sub_nonpos.mpr ((min_le_right _ _).trans hd)
  | succ n ih =>
    rw [Finset.sum_range_succ,payAt]
    split
    · rename_i h
      have hl : height d n ≤ height d (n+1) := by rw [heightNext]; exact le_add_of_nonneg_right hd
      rw [min_eq_right h,heightNext]
      rw [min_eq_right (hl.trans h)] at ih
      linarith only [ih]
    rename_i h
    rw [add_zero,min_eq_left (le_of_not_ge h)]
    rcases le_total y (height d n) with h'|h'
    · rw [min_eq_left h'] at ih; exact ih
    rw [min_eq_right h'] at ih
    have he : ∀ k ∈ Finset.range n, height d (k+1) ≤ y := by
      intro k hk
      apply le_trans _ h'
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hk : k+1 ≤ n)) hd
    simp only [payAt,Finset.sum_ite_of_true he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [heightNext,height] at h
    linarith only [h]

end Cert.Order
end

/-! ## ProbabilityGrid -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators

open ProbabilityTheory

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {X : I → Ω → ℝ} {Y : Ω → ℝ} {d : ℝ}

def reach (μ : Measure Ω) (Y : Ω → ℝ) (t : ℝ) := μ.real {w | t ≤ Y w}

def qGrid (μ : Measure Ω) (X : I → Ω → ℝ) (d : ℝ) (n : ℕ) (i : I) (j : Fin n) :=
  reach μ (X i) (height d (j.val+1))

def option (μ : Measure Ω) (X : I → Ω → ℝ) (i : I) (x : ℝ) := ∫ w, max x (X i w) ∂μ

theorem reachMono (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) :
    Antitone (reach μ Y) := fun _ _ h => measureReal_mono (fun _ hy => h.trans hy)

theorem gridProperties (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℝ)
    (d : ℝ) (n : ℕ) : Tails (qGrid μ X d n) := by
  refine ⟨fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩,fun k l => ?_⟩
  rcases le_total (height d (k.val+1)) (height d (l.val+1)) with h|h
  · exact Or.inr fun i => reachMono μ (X i) h
  exact Or.inl fun i => reachMono μ (X i) h

omit [MeasurableSpace Ω] in
theorem payIndicator (Y : Ω → ℝ) (d : ℝ) (f : ℕ → ℝ) (j : ℕ) :
    (fun w => payAt d (Y w) f j) =
      {w | height d (j+1) ≤ Y w}.indicator (fun _ => f j) := by
  funext w
  simp [Set.indicator,payAt]

theorem payInt (μ : Measure Ω) [IsProbabilityMeasure μ] (hy : Measurable Y)
    (d : ℝ) (f : ℕ → ℝ) (j : ℕ) :
    Integrable (fun w => payAt d (Y w) f j) μ := by
  rw [payIndicator]
  exact (integrable_const _).indicator (measurableSet_le measurable_const hy)

theorem paySum (μ : Measure Ω) [IsProbabilityMeasure μ] (hy : Measurable Y)
    (d : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    (∫ w, ∑ j : Fin n, payAt d (Y w) f j ∂μ) =
      ∑ j : Fin n, f j*reach μ Y (height d (j.val+1)) := by
  rw [MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin n)) (fun i _ => payInt μ hy d f i)]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hh := integral_indicator_const (μ:=μ) (f j)
    (measurableSet_le (measurable_const (a:=height d (j.val+1))) hy)
  rw [← payIndicator,smul_eq_mul,mul_comm] at hh
  exact hh

theorem optionLo (hy : Measurable Y) (hi : Integrable Y μ) (hn : ∀ᵐ w ∂μ, 0 ≤ Y w)
    (hd : 0 ≤ d) (x : ℝ) (n : ℕ) :
    (∑ j : Fin n, increment d x j*reach μ Y (height d (j.val+1))) ≤
      (∫ w, max x (Y w) ∂μ)-max x 0 := by
  have ht : Integrable (fun w => max x (Y w)) μ := (integrable_const _).sup hi
  have h := integral_mono_ae (integrable_finsetSum (Finset.univ : Finset (Fin n))
    (fun j _ => payInt μ hy d (increment d x) j)) (ht.sub (integrable_const (max x 0)))
    (hn.mono (fun _ h => paidUpper hd h _ _))
  simp only [Pi.sub_apply] at h
  rw [paySum μ hy,MeasureTheory.integral_sub ht (integrable_const _),
    MeasureTheory.integral_const,probReal_univ,one_smul] at h
  exact h

end Cert.Order
end

/-! ## Maximum -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators

open ProbabilityTheory

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {X : I → Ω → ℝ} {d : ℝ}

theorem cellCredit (hd : 0 ≤ d) (P q x : ℝ) (k : ℕ) :
    d*min q P ≤ increment d x k*P + q*(d-increment d x k) := by
  have h := incrementWidth hd x k
  linarith only [mul_le_mul_of_nonneg_left (min_le_left q P) (sub_nonneg.mpr h.2),
    mul_le_mul_of_nonneg_left (min_le_right q P) h.1]

theorem isOption (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hd : 0 ≤ d) (n : ℕ) :
    Bellman (area (qGrid μ X d n) (fun _ => d)) (option μ X) := by
  intro i q hq x
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j : Fin n => fun _ =>
    cellCredit hd (qGrid μ X d n i j) q x j.val)
  rw [Finset.sum_add_distrib] at hh
  have ha := optionLo (hm i) (hi i) (hn i) hd x n
  have hb := mul_le_mul_of_nonneg_left (remainder d x n) hq.1
  rw [Finset.mul_sum] at hb
  have hc := mul_le_mul_of_nonneg_left (le_max_left x 0) (sub_nonneg.mpr hq.2)
  unfold qGrid at hh
  unfold area qGrid option
  linarith only [ha,hb,hc,hh]

theorem reachComplement {Y : Ω → ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : Measurable Y) (x : ℝ) :
    μ.real (Y ⁻¹' Iio x) = 1-reach μ Y x := by
  have h : Y ⁻¹' Iio x = {w | x ≤ Y w}ᶜ := by ext w;simp
  rw [h,measureReal_compl (measurableSet_le measurable_const hm),probReal_univ]
  rfl

variable [Fintype I] [Nonempty I]

def prophet (X : I → Ω → ℝ) := Finset.univ.sup' Finset.univ_nonempty X

theorem prophetM (hm : ∀ i, Measurable (X i)) : Measurable (prophet X) :=
  Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hm i)

omit [IsProbabilityMeasure μ] in
theorem prophetInt (hi : ∀ i, Integrable (X i) μ) : Integrable (prophet X) μ :=
  Finset.sup'_mem {f : Ω → ℝ | Integrable f μ} (fun _ hf _ hg => Integrable.sup hf hg)
    Finset.univ Finset.univ_nonempty X (fun i _ => hi i)

omit [MeasurableSpace Ω] in
theorem noExceed (X : I → Ω → ℝ) (x : ℝ) :
    prophet X ⁻¹' Iio x = ⋂ i ∈ Finset.univ, X i ⁻¹' Iio x := by
  ext w
  simp only [mem_preimage,mem_Iio,prophet,Finset.sup'_apply,Finset.sup'_lt_iff,mem_iInter]

theorem maximumTail (hm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (x : ℝ) :
    reach μ (prophet X) x = 1-∏ i, (1-reach μ (X i) x) := by
  have hh := congrArg ENNReal.toReal (hX.measure_inter_preimage_eq_mul
    Finset.univ (sets:=fun _ => Iio x) (fun _ _ => measurableSet_Iio))
  rw [← noExceed,ENNReal.toReal_prod] at hh
  change μ.real (prophet X ⁻¹' Iio x) = ∏ i, μ.real (X i ⁻¹' Iio x) at hh
  simp only [reachComplement μ (prophetM hm),reachComplement μ (hm _)] at hh
  linarith only [hh]

end Cert.Order
end

/-! ## GridLimit -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators

open ProbabilityTheory

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Large
variable {X : I → Ω → ℝ} {Y : Ω → ℝ} {d α : ℝ}

theorem capLimit (hy : Integrable Y μ) :
    Tendsto (fun n : ℕ => ∫ w, min (Y w) (n:ℝ) ∂μ) atTop (𝓝 (∫ w, Y w ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun w => ‖Y w‖)
    (F:=fun (n : ℕ) w => min (Y w) (n:ℝ))
    (fun n => (hy.inf (integrable_const _)).aestronglyMeasurable) hy.norm ?_ ?_
  · intro n
    refine ae_of_all _ fun w => ?_
    rcases le_total (Y w) n with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
    exact h.trans (le_abs_self _)
  refine ae_of_all _ fun w => tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Y w))] with n h
  exact (min_eq_left h).symm

theorem priceOption (hi : ∀ i, Integrable (X i) μ) (i : I) (x : ℝ) : x ≤ option μ X i x := by
  have h := integral_mono (integrable_const (μ:=μ) x) ((integrable_const _).sup (hi i))
    (fun _ => le_max_left _ _)
  rw [MeasureTheory.integral_const,probReal_univ,one_smul] at h
  exact h

variable [Fintype I] [Nonempty I]

theorem gridLower (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hX : iIndepFun X μ) (hd : 0 ≤ d) (n : ℕ) :
    (∫ w, min (prophet X w) (height d n) ∂μ)-d ≤ benchmark (qGrid μ X d n) (fun _ => d) := by
  have ht : Integrable (fun w => min (prophet X w) (height d n)) μ :=
    (prophetInt hi).inf (integrable_const _)
  have hh : Integrable (fun w => ∑ j : Fin n, payAt d (prophet X w) (fun _ => d) j) μ :=
    integrable_finsetSum (Finset.univ : Finset (Fin n)) (fun j _ => payInt μ (prophetM hm) _ _ j)
  have h := integral_mono (ht.sub (integrable_const d)) hh (fun w => by
    simp only [Pi.sub_apply]
    rw [Fin.sum_univ_eq_sum_range]
    exact paidLower hd _ _)
  simp only [Pi.sub_apply] at h
  rw [MeasureTheory.integral_sub ht (integrable_const d),MeasureTheory.integral_const,
    probReal_univ,one_smul,paySum μ (prophetM hm)] at h
  simp only [maximumTail hm hX] at h
  exact h

theorem lowerValue
    (ha : Params α) (h : Mean α) (small : accepted makeTable = true)
    (bigOK : verify make panels = true)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hX : iIndepFun X μ) :
    ∃ o : List I, Full o ∧ γ α*(∫ w, prophet X w ∂μ) ≤ evaluate (option μ X) o := by
  obtain ⟨o,ho,hb⟩ := bestOrder (priceOption hi)
  refine ⟨o,ho,?_⟩
  have hc := ((capLimit (prophetInt hi)).sub tendsto_one_div_atTop_nhds_zero_nat).const_mul (γ α)
  rw [sub_zero] at hc
  refine le_of_tendsto hc ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm'
  have hd : (0:ℝ) ≤ 1/m := by positivity
  have hu := gridLower hm hi hX hd (m*m)
  rw [show height (1/m) (m*m) = (m:ℝ) by unfold height;rw [Nat.cast_mul];field_simp] at hu
  obtain ⟨b,hf,hv⟩ := tailBound ha h small bigOK (gridProperties μ X (1/m) (m*m))
    (fun _ => hd) (isOption hm hi hn hd _)
  exact (mul_le_mul_of_nonneg_left hu (γpos ha).le).trans (hv.trans (hb b hf.1))

end Cert.Order
end

/-! ## Inspection -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators

open ProbabilityTheory

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {X : I → Ω → ℝ} {T : I → ℝ → ℝ} {o : List I} {i : I}

/-- Reject only below the continuation value. The thresholds depend on the
    order and laws. No value beyond the current inspection is used. -/
def inspect (T : I → ℝ → ℝ) : List I → (I → ℝ) → ℝ
  | [], _ => 0
  | i::l, z => if z i < evaluate T l then inspect T l z else z i

def receipt (T : I → ℝ → ℝ) (X : I → Ω → ℝ) (o : List I) (w : Ω) :=
  inspect T o (fun i => X i w)

omit [MeasurableSpace Ω] in
theorem receiptEq {X' : I → Ω → ℝ} (T : I → ℝ → ℝ) (h : ∀ i ∈ o, X i = X' i) :
    receipt T X o = receipt T X' o := by
  induction o with
  | nil => rfl
  | cons i o ih =>
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    funext w
    change (if X i w < evaluate T o then receipt T X o w else X i w) =
      (if X' i w < evaluate T o then receipt T X' o w else X' i w)
    rw [h i (List.mem_cons_self ..),ht]

theorem receiptM (T : I → ℝ → ℝ) (hm : ∀ i ∈ o, Measurable (X i)) :
    Measurable (receipt T X o) := by
  induction o with
  | nil => exact measurable_const
  | cons i o ih =>
    have h := hm i (List.mem_cons_self ..)
    exact Measurable.ite (measurableSet_lt h (measurable_const (a:=evaluate T o)))
      (ih (fun j hj => hm j (List.mem_cons_of_mem _ hj))) h

omit [IsProbabilityMeasure μ] in
theorem separate (T : I → ℝ → ℝ) (hm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hi : i ∉ o) : IndepFun (X i) (receipt T X o) μ := by
  classical
  let S := o.toFinset
  let R : Finset I := {i}
  let pick := fun z : R → ℝ => z ⟨i,Finset.mem_singleton_self _⟩
  let Y := fun (j : I) (z : S → ℝ) => if h : j ∈ S then z ⟨j,h⟩ else 0
  have hpick : Measurable pick := measurable_pi_apply _
  have hY : ∀ j ∈ o, Measurable (Y j) := by
    intro j hj
    have hu : j ∈ S := List.mem_toFinset.mpr hj
    simp only [Y,dif_pos hu]
    exact measurable_pi_apply _
  have hd : Disjoint R S := Finset.disjoint_singleton_left.mpr
    (fun h => hi (List.mem_toFinset.mp h))
  let Z := fun (j : I) (w : Ω) => Y j (fun a : S => X a.val w)
  have he : receipt T Z o = receipt T X o := by
    apply receiptEq
    intro j hj
    have hu : j ∈ S := List.mem_toFinset.mpr hj
    funext w
    simp only [Z,Y,dif_pos hu]
  rw [← he]
  exact (hX.indepFun_finset R S hd hm).comp hpick (receiptM T hY)

def reject (x y : ℝ) : ℝ := if y < x then 1 else 0

theorem rejectM (x : ℝ) : Measurable (reject x) :=
  Measurable.ite (measurableSet_lt measurable_id (measurable_const (a:=x)))
    measurable_const measurable_const

omit [MeasurableSpace Ω] in
theorem adjust (Y Z : Ω → ℝ) (x : ℝ) :
    (fun w => if Y w < x then Z w else Y w) =
      (fun w => max x (Y w)) + (reject x ∘ Y)*(fun w => Z w-x) := by
  funext w
  simp only [Pi.add_apply,Pi.mul_apply,Function.comp_apply,reject]
  split
  · rename_i h
    rw [max_eq_left h.le]
    ring
  rename_i h
  rw [max_eq_right (le_of_not_gt h),zero_mul,add_zero]

omit [MeasurableSpace Ω] in
theorem residualIndicator (Y Z : Ω → ℝ) (x : ℝ) :
    (reject x ∘ Y)*(fun w => Z w-x) = {w | Y w < x}.indicator (fun w => Z w-x) := by
  funext w
  simp [reject,Set.indicator,ite_mul]

end Cert.Order
end

/-! ## StopBound -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators

open ProbabilityTheory

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Large
variable {X : I → Ω → ℝ} {Y Z : Ω → ℝ} {x α : ℝ}

theorem inspectionStep (hm : Measurable Y) (hi : Integrable Y μ)
    (hz : Measurable Z) (hj : Integrable Z μ) (h : IndepFun Y Z μ)
    (hx : (∫ w, Z w ∂μ) = x) :
    Integrable (fun w => if Y w < x then Z w else Y w) μ ∧
      (∫ w, if Y w < x then Z w else Y w ∂μ) = ∫ w, max x (Y w) ∂μ := by
  have ht : Integrable (fun w => max x (Y w)) μ := (integrable_const _).sup hi
  have hh : Integrable ((reject x ∘ Y)*(fun w => Z w-x)) μ := by
    rw [residualIndicator]
    exact (hj.sub (integrable_const x)).indicator (measurableSet_lt hm measurable_const)
  have he : IndepFun (reject x ∘ Y) (fun w => Z w-x) μ :=
    h.comp (rejectM x) (measurable_id.sub (measurable_const (a:=x)))
  have hg := he.integral_mul_eq_mul_integral ((rejectM x).comp hm).aestronglyMeasurable
    (hz.sub measurable_const).aestronglyMeasurable
  simp only [MeasureTheory.integral_sub hj (integrable_const x),MeasureTheory.integral_const,
    probReal_univ,one_smul,hx,sub_self,mul_zero] at hg
  rw [adjust Y Z x]
  refine ⟨ht.add hh,?_⟩
  exact (MeasureTheory.integral_add ht hh).trans (by rw [hg,add_zero])

theorem realized (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hX : iIndepFun X μ) {o : List I} (ho : o.Nodup) :
    Integrable (receipt (option μ X) X o) μ ∧
      (∫ w, receipt (option μ X) X o w ∂μ) = evaluate (option μ X) o := by
  induction o with
  | nil => exact ⟨integrable_const _,by simp [receipt,inspect,evaluate]⟩
  | cons i l ih =>
    obtain ⟨hn,h⟩ := List.nodup_cons.mp ho
    obtain ⟨hj,hv⟩ := ih h
    exact inspectionStep (hm i) (hi i) (receiptM _ (fun j _ => hm j)) hj
      (separate _ hm hX hn) hv

variable [Fintype I] [Nonempty I]

/-- Arbitrary finite independent measurable nonnegative integrable offers.
    The selected order is fixed in advance. The receipt is the actual first
    value at least as large as the expectation of optimal continuation. -/
theorem stopBound
    (ha : Params α) (h : Mean α)
    (small : accepted makeTable = true) (bigOK : verify make panels = true)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hX : iIndepFun X μ) :
    ∃ o : List I, Full o ∧ Integrable (receipt (option μ X) X o) μ ∧
      γ α*(∫ w, prophet X w ∂μ) ≤ ∫ w, receipt (option μ X) X o w ∂μ := by
  obtain ⟨o,ho,hb⟩ := lowerValue ha h small bigOK hm hi hn hX
  obtain ⟨hj,hv⟩ := realized hm hi hX ho.1
  exact ⟨o,ho,hj,hb.trans_eq hv.symm⟩

end Cert.Order
end
