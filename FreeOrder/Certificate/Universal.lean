import FreeOrder.Certificate.StopBound
import FreeOrder.Certificate.ScalarNat

/-! ## ScalarBasis -/
noncomputable section
namespace Cert.Scalar
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {j n k : ℕ} {r : ℝ}

def q (r : ℝ) := (1+r)*v r
def B (n j : ℕ) (r : ℝ) := v r^n*(1+r)^j

theorem qIn (hr : 0 ≤ r) : q r ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (by positivity) (vp _).le,sub_nonneg.mp (Fu hr).1⟩

theorem basisN (n j : ℕ) (hr : 0 ≤ r) : 0 ≤ B n j r :=
  mul_nonneg (pow_nonneg (vp _).le _) (pow_nonneg (by positivity) _)

theorem basisU (h : j < n) (hr : 0 ≤ r) : B n j r ≤ v r := by
  have hv := (vDown hr).trans_eq v0
  have hq := qIn hr
  calc
    B n j r ≤ v r^(j+1)*(1+r)^j := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (vp _).le hv h) (pow_nonneg (by positivity) _)
    _ = v r*q r^j := by rw [q,mul_pow,pow_succ];ring
    _ ≤ _ := mul_le_of_le_one_right (vp _).le (pow_le_one₀ hq.1 hq.2)

theorem basisI (h : j < n) : IntegrableOn (B n j) (Ioi 0) := by
  have hc : Continuous (B n j) := (vc.pow _).mul ((continuous_const.add continuous_id).pow _)
  refine (vInt 0).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
  have hn := (mem_Ioi.mp hr).le
  rw [Real.norm_eq_abs,abs_of_nonneg (basisN n j hn)]
  exact basisU h hn

theorem basisL (h : j < n) : Tendsto (B n j) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vLimit ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact basisN n j hr
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  exact basisU h hr

theorem powerV (n : ℕ) (r : ℝ) : HasDerivAt (fun t => v t^n) (-(n:ℝ)*v r^n) r := by
  cases n with
  | zero => simpa using hasDerivAt_const r (1:ℝ)
  | succ n =>
    have h := (vDeriv r).pow (n+1)
    rw [Nat.add_sub_cancel,show ((n+1:ℕ):ℝ)*v r^n*(-v r) =
        -((n+1:ℕ):ℝ)*v r^(n+1) by ring] at h
    exact h

theorem basisD (n j : ℕ) (r : ℝ) :
    HasDerivAt (B n j) ((j:ℝ)*B n (j-1) r-(n:ℝ)*B n j r) r := by
  have hd := (powerV n r).mul (((hasDerivAt_id' r).const_add 1).pow j)
  convert hd using 1 <;> try rfl
  simp only [B,Pi.pow_apply]
  ring

theorem basisStep (h : j < n) :
    (n:ℝ)*(∫ r in Ioi 0, B n j r) = 1+(j:ℝ)*(∫ r in Ioi 0, B n (j-1) r) := by
  have hi := (basisI (show j-1 < n from by omega)).const_mul (j:ℝ)
  have hj := (basisI h).const_mul (n:ℝ)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f':=fun r => (j:ℝ)*B n (j-1) r-(n:ℝ)*B n j r) (fun r _ => basisD n j r)
    (hi.sub hj) (basisL h)
  rw [MeasureTheory.integral_sub hi hj,MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,show B n j 0 = 1 by simp [B,v0]] at hh
  linarith only [hh]

theorem basisNum (h : j < n) :
    (∫ r in Ioi 0, B n j r)*(n:ℝ)^(j+1) = num n j := by
  induction j with
  | zero =>
    have hh := basisStep h
    simp only [Nat.cast_zero,zero_mul,add_zero] at hh
    simpa only [num,Nat.cast_one,Nat.zero_add,pow_one,mul_comm] using hh
  | succ j ih =>
    have hh := basisStep h
    rw [Nat.add_sub_cancel] at hh
    rw [num,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,← ih (by omega),pow_succ _ (j+1)]
    linarith only [congrArg (· * (n:ℝ)^(j+1)) hh]

end Cert.Scalar
end

/-! ## ScalarMoments -/
noncomputable section
namespace Cert.Scalar
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {j n k : ℕ} {r : ℝ}
theorem denP (n : ℕ) : 0 < den n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ j ih => rw [den];positivity

theorem divides (h : j < n) : (j+1)^(j+1) ∣ den n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [den]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · rw [e];exact dvd_mul_left _ _
    exact dvd_mul_of_dvd_left (ih e) _

def Z (k j : ℕ) (r : ℝ) := v r*q r^j*F₀ r^k
def moment (k j : ℕ) := ∫ r in Ioi 0, Z k j r

theorem ZIn (k j : ℕ) (hr : 0 ≤ r) : Z k j r ∈ Icc (0:ℝ) (v r) := by
  have hx := qIn hr
  have hy := Fu hr
  have hp := mul_nonneg (vp r).le (pow_nonneg hx.1 j)
  exact ⟨mul_nonneg hp (pow_nonneg hy.1 _),
    (mul_le_of_le_one_right hp (pow_le_one₀ hy.1 hy.2)).trans
      (mul_le_of_le_one_right (vp r).le (pow_le_one₀ hx.1 hx.2))⟩

theorem ZI (k j : ℕ) : IntegrableOn (Z k j) (Ioi 0) := by
  have hm : Measurable (Z k j) := by unfold Z F₀ q v;fun_prop
  refine (vInt 0).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
  have h := ZIn k j (mem_Ioi.mp hr).le
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem momentN (k j : ℕ) : 0 ≤ moment k j :=
  setIntegral_nonneg measurableSet_Ioi (fun _ hr => (ZIn k j (mem_Ioi.mp hr).le).1)

theorem initial (j : ℕ) :
    moment 0 j*((j+1:ℕ):ℝ)^(j+1) = num (j+1) j := by
  have he : Z 0 j = B (j+1) j := by
    funext r
    simp only [Z,q,B,pow_zero,mul_one,mul_pow,pow_succ]
    ring
  rw [moment,he]
  exact basisNum (Nat.lt_succ_self j)

theorem momentStep (k j : ℕ) : moment (k+1) j = moment k j-moment k (j+1) := by
  have he : Z (k+1) j = fun r => Z k j r-Z k (j+1) r := by
    funext r
    simp only [Z,F₀,q,pow_succ]
    ring
  rw [moment,he,MeasureTheory.integral_sub (ZI k j) (ZI k (j+1))]
  rfl

theorem momEq (h : k+j < n) :
    moment k j*den n = (mom (den n) k j : ℝ) := by
  induction k generalizing j with
  | zero =>
    rw [mom,Nat.cast_mul,← initial]
    have he := congrArg (Nat.cast (R:=ℝ)) (Nat.div_mul_cancel (divides (show j < n by omega)))
    rw [Nat.cast_mul,Nat.cast_pow] at he
    linarith only [congrArg (moment 0 j*·) he]
  | succ k ih =>
    have h₁ := ih (j:=j) (by omega)
    have h₂ := ih (j:=j+1) (by omega)
    have hn := momentN (k+1) j
    rw [momentStep] at hn
    have hj : mom (den n) k (j+1) ≤ mom (den n) k j := by
      rw [← Nat.cast_le (α:=ℝ),← h₁,← h₂]
      exact mul_le_mul_of_nonneg_right (sub_nonneg.mp hn) (Nat.cast_nonneg _)
    rw [momentStep,sub_mul,h₁,h₂,mom,Nat.cast_sub hj]

theorem first : moment 1 0 = 1/4 := by
  have h := momEq (k:=1) (j:=0) (n:=2) (by decide)
  norm_num [den,mom,num] at h
  linarith only [h]

end Cert.Scalar
end

/-! ## ScalarTail -/
noncomputable section
namespace Cert.Scalar
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {α : ℝ} {r : ℝ} {n k : ℕ}

def tailFn (α : ℝ) (k : ℕ) (r : ℝ) := Z k 0 r * H₀ α r
def tail (α : ℝ) (k : ℕ) := ∫ r in Ioi 0, tailFn α k r

theorem tailRange (ha : Params α) (k : ℕ) (hr : 0 ≤ r) :
    tailFn α k r ∈ Icc (0:ℝ) (v r*3) := by
  have h := ha.hu hr
  have hz := ZIn k 0 hr
  have hn : 0 ≤ H₀ α r := (by norm_num : (0:ℝ) ≤ 7/10).trans h.1
  exact ⟨mul_nonneg hz.1 hn,mul_le_mul hz.2 h.2 hn (vp _).le⟩

theorem tailI (ha : Params α) (k : ℕ) : IntegrableOn (tailFn α k) (Ioi 0) := by
  have hm : Measurable (tailFn α k) := by unfold tailFn Z F₀ H₀ q v;fun_prop
  refine ((vInt 0).mul_const 3).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
  have h := tailRange ha k (mem_Ioi.mp hr).le
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem tailIn (ha : Params α) (k : ℕ) : tail α k ∈ Icc (0:ℝ) 3 := by
  refine ⟨setIntegral_nonneg measurableSet_Ioi
    (fun _ hr => (tailRange ha k (mem_Ioi.mp hr).le).1),?_⟩
  have h := setIntegral_mono_on (tailI ha k) ((vInt 0).mul_const 3) measurableSet_Ioi
    (fun _ hr => (tailRange ha k (mem_Ioi.mp hr).le).2)
  rw [MeasureTheory.integral_mul_const,vTailInt,v0,one_mul] at h
  exact h

theorem Hgeom (ha : Params α) (hr : 0 ≤ r) :
    H₀ α r = γ α+γ α*F₀ r*H₀ α r := by
  have h₁ := ha.den hr
  have h₂ := ha.pos
  unfold H₀ γ F₀
  field_simp
  ring

theorem tailStep (ha : Params α) (k : ℕ) :
    tail α k = γ α*moment k 0 + γ α*tail α (k+1) := by
  have hf : EqOn (tailFn α k) (fun r => γ α*Z k 0 r + γ α*tailFn α (k+1) r) (Ioi 0) := by
    intro r hr
    unfold tailFn
    nth_rw 1 [Hgeom ha (mem_Ioi.mp hr).le]
    simp only [Z,pow_succ]
    ring
  unfold tail moment
  rw [setIntegral_congr_fun measurableSet_Ioi hf,MeasureTheory.integral_add
    ((ZI k 0).const_mul _) ((tailI ha (k+1)).const_mul _),
    MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul]

theorem tailZero (ha : Params α) :
    tail α 0 = tm α 0 + (1/4)*(3/8) := by
  have he : tailFn α 0 = fun r => RealBridge.price α r+Z 1 0 r*(3/8) := by
    funext r
    simp only [tailFn,Z,pow_zero,pow_one,mul_one,RealBridge.price,M]
    ring
  unfold tail tm
  rw [he,MeasureTheory.integral_add (ha.priceInt le_rfl) ((ZI 1 0).mul_const _),
    MeasureTheory.integral_mul_const]
  exact congrArg (fun m => (∫ r in Ioi 0, RealBridge.price α r)+m*(3/8)) first

theorem validMean (ha : Params α) (ht : tail α 0 = 1) : Mean α := by
  unfold Mean
  linarith only [tailZero ha,ht]

end Cert.Scalar
end

/-! ## ScalarBracket -/
noncomputable section
namespace Cert.Scalar
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {α : ℝ} {a b n k : ℕ}

theorem sumEq (ha : Params α) (he : γ α*b = (a:ℝ)) (hk : k ≤ n) :
    tail α 0*den n*(b:ℝ)^k =
      (part (den n) a b k : ℝ) + den n*(a:ℝ)^k*tail α k := by
  induction k with
  | zero => simp [part,mul_comm]
  | succ k ih =>
    have h₁ := ih (Nat.le_of_succ_le hk)
    have h₂ := momEq (k:=k) (j:=0) (n:=n) (by omega)
    rw [pow_succ _ k,← mul_assoc,h₁,part,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
      ← h₂,tailStep ha k,pow_succ _ k]
    linear_combination den n*(a:ℝ)^k*(moment k 0+tail α (k+1))*he

theorem sumLower (ha : Params α) (he : γ α*b = (a:ℝ))
    (h : den n*b^n < part (den n) a b n) (hb : 0 < b) : 1 < tail α 0 := by
  have hs := sumEq ha he (le_refl n)
  have hh : (den n:ℝ)*(b:ℝ)^n < (part (den n) a b n:ℝ) := by exact_mod_cast h
  have hd := denP n
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (den n:ℝ)*(b:ℝ)^n from by positivity)
  have hn := mul_nonneg (show 0 ≤ (den n:ℝ)*(a:ℝ)^n by positivity) (tailIn ha n).1
  linarith only [hs,hh,hn]

theorem sumUpper (ha : Params α) (he : γ α*b = (a:ℝ))
    (h : part (den n) a b n + 3*den n*a^n < den n*b^n) (hb : 0 < b) :
    tail α 0 < 1 := by
  have hs := sumEq ha he (le_refl n)
  have hh : (part (den n) a b n:ℝ) + 3*den n*(a:ℝ)^n < (den n:ℝ)*(b:ℝ)^n := by
    exact_mod_cast h
  have hd := denP n
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (den n:ℝ)*(b:ℝ)^n from by positivity)
  have hn := mul_le_mul_of_nonneg_left (tailIn ha n).2
    (show 0 ≤ (den n:ℝ)*(a:ℝ)^n by positivity)
  linarith only [hs,hh,hn]

def aLow : ℝ := (V:ℝ)/(U+1)-1
def aHigh : ℝ := (V:ℝ)/U-1

theorem lowIn : Params aLow := by constructor <;> norm_num [aLow,V,U]
theorem highIn : Params aHigh := by constructor <;> norm_num [aHigh,V,U]
theorem sorted : aLow < aHigh := by norm_num [aLow,aHigh,V,U]
theorem covers {x : ℝ} (hx : x ∈ Icc aLow aHigh) : Params x :=
  ⟨lowIn.lo.trans hx.1,hx.2.trans highIn.hi⟩

set_option maxRecDepth 4096 in
theorem leftSign : 1 < tail aLow 0 :=
  sumLower (a:=U+1) (b:=V) (n:=N) lowIn (by norm_num [γ,aLow,V,U]) checked.2 (by decide)
set_option maxRecDepth 4096 in
theorem rightSign : tail aHigh 0 < 1 :=
  sumUpper (a:=U) (b:=V) (n:=N) highIn (by norm_num [γ,aHigh,V,U]) checked.1 (by decide)

end Cert.Scalar
end

/-! ## KertzEquation -/
noncomputable section
namespace Cert.Scalar
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


def integrand (α x : ℝ) := 1/(α+x*(1-log x))
def primitive (α z : ℝ) := ∫ x in z..1, integrand α x
def kertz (α : ℝ) := ∫ x in (0:ℝ)..1, integrand α x

variable {α β x : ℝ}

theorem offsetN (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ x*(1-log x) :=
  mul_nonneg hx.1 (sub_nonneg.mpr ((Real.log_nonpos hx.1 hx.2).trans zero_le_one))
theorem eqDen (ha : 0 < α) (hx : x ∈ Icc (0:ℝ) 1) : 0 < α+x*(1-log x) :=
  add_pos_of_pos_of_nonneg ha (offsetN hx)

theorem cOffset : Continuous (fun x : ℝ => x*(1-log x)) := by
  simpa only [mul_sub,mul_one] using! (continuous_id.sub Real.continuous_mul_log)

theorem cPoint (ha : 0 < α) (hx : x ∈ Icc (0:ℝ) 1) : ContinuousAt (integrand α) x :=
  continuousAt_const.div (continuousAt_const.add cOffset.continuousAt) (eqDen ha hx).ne'

theorem cEq (ha : 0 < α) : ContinuousOn (integrand α) (Icc 0 1) :=
  fun _ hx => (cPoint ha hx).continuousWithinAt

theorem dPrim (ha : 0 < α) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (primitive α) (-integrand α x) x := by
  have hi : IntervalIntegrable (integrand α) volume x 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.2]
    exact (cEq ha).mono (Icc_subset_Icc hx.1 le_rfl)
  have hm : Measurable (integrand α) := by unfold integrand;fun_prop
  exact integral_hasDerivAt_left hi hm.stronglyMeasurable.stronglyMeasurableAtFilter (cPoint ha hx)

theorem primAt (ha : 0 < α) (hx : 0 ≤ x) :
    HasDerivAt (primitive α ∘ v) (tailFn α 0 x) x := by
  have h := (dPrim ha ⟨(vp x).le,(vDown hx).trans_eq v0⟩).comp x (vDeriv x)
  have he : -integrand α (v x)* -v x = tailFn α 0 x := by
    simp only [tailFn,Z,pow_zero,mul_one,integrand,H₀,v,Real.log_exp]
    ring
  rw [he] at h
  exact h

theorem kertzTail (ha : Params α) : kertz α = tail α 0 := by
  have hl := (dPrim ha.pos ⟨le_refl 0,zero_le_one⟩).continuousAt.tendsto.comp vLimit
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (f':=tailFn α 0)
    (fun _ hx => primAt ha.pos hx) (tailI ha 0) hl
  rw [Function.comp_apply,v0,show primitive α 1 = 0 by simp [primitive],sub_zero] at h
  exact h.symm

theorem kertzDown (ha : 0 < α) (hab : α < β) : kertz β < kertz α := by
  have hi : ∀ x ∈ Icc (0:ℝ) 1, integrand β x < integrand α x :=
    fun _ hx => one_div_lt_one_div_of_lt (eqDen ha hx) (by linarith only [hab])
  exact integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (cEq (ha.trans hab)) (cEq ha) (fun x hx => (hi x (Ioc_subset_Icc_self hx)).le)
      ⟨0,left_mem_Icc.mpr zero_le_one,hi 0 (left_mem_Icc.mpr zero_le_one)⟩

end Cert.Scalar
end

/-! ## Calibration -/
noncomputable section
namespace Cert.Scalar
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


variable {α β : ℝ}

/-- Clipping outside the calibration rectangle gives a globally continuous
    extension, so ordinary parameter continuity applies at both endpoints. -/
theorem kertzContinuous : ContinuousOn kertz (Icc aLow aHigh) := by
  let f : ℝ → ℝ → ℝ := fun a x => 1/max aLow (a+x*(1-log x))
  have hf : Continuous (Function.uncurry f) :=
    continuous_const.div
      (continuous_const.max (continuous_fst.add (cOffset.comp continuous_snd)))
      (fun _ => (lowIn.pos.trans_le (le_max_left _ _)).ne')
  have h : Continuous (fun a => ∫ x in (0:ℝ)..1, f a x) :=
    continuous_parametric_intervalIntegral_of_continuous hf continuous_const
  apply h.continuousOn.congr
  intro a ha
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  unfold f integrand
  rw [max_eq_right (ha.1.trans (le_add_of_nonneg_right (offsetN hx)))]

def Root (a : ℝ) : Prop := 0 < a ∧ kertz a = 1

theorem solution : ∃ a ∈ Ioo aLow aHigh, Root a := by
  have hl := leftSign.trans_eq (kertzTail lowIn).symm
  have hu := (kertzTail highIn).trans_lt rightSign
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc' sorted.le kertzContinuous (show
    (1:ℝ) ∈ Icc (kertz aHigh) (kertz aLow) from ⟨hu.le,hl.le⟩)
  refine ⟨a,⟨ha.1.lt_of_ne ?_,ha.2.lt_of_ne ?_⟩,(covers ha).pos,he⟩
  · intro h
    rw [h,he] at hl
    exact lt_irrefl _ hl
  intro h
  rw [h] at he
  exact hu.ne he

theorem unique (ha : Root α) (hb : Root β) : α = β := by
  rcases lt_trichotomy α β with h|h|h
  · exact False.elim ((kertzDown ha.1 h).ne (hb.2.trans ha.2.symm))
  · exact h
  exact False.elim ((kertzDown hb.1 h).ne (ha.2.trans hb.2.symm))

def root := Classical.choose solution
def fraction := γ root

theorem rootIn : root ∈ Ioo aLow aHigh := (Classical.choose_spec solution).1
theorem isRoot : Root root := (Classical.choose_spec solution).2

theorem calibrated : Params root := covers ⟨rootIn.1.le,rootIn.2.le⟩
theorem calibratedMean : Mean root := validMean calibrated
  ((kertzTail calibrated).symm.trans isRoot.2)

theorem fractionBounds :
    74544033211423/100000000000000 < fraction ∧
      fraction < 74544033211424/100000000000000 := by
  have h₁ : γ aHigh < γ root := one_div_lt_one_div_of_lt
    (add_pos zero_lt_one calibrated.pos) (by linarith only [rootIn.2])
  have h₂ : γ root < γ aLow := one_div_lt_one_div_of_lt
    (add_pos zero_lt_one lowIn.pos) (by linarith only [rootIn.1])
  rw [show γ aHigh = 74544033211423/100000000000000 by norm_num [γ,aHigh,U,V]] at h₁
  rw [show γ aLow = 74544033211424/100000000000000 by norm_num [γ,aLow,U,V]] at h₂
  exact ⟨h₁,h₂⟩

end Cert.Scalar
end

/-! ## Universal -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators

open ProbabilityTheory

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Scalar
open Large hiding root

/-- The constant is defined independently of the two storage computations. -/
theorem constantSpecification :
    (0 < root ∧ (∫ x in (0:ℝ)..1, 1/(root+x*(1-log x))) = 1) ∧
    (∀ a : ℝ, 0 < a → (∫ x in (0:ℝ)..1, 1/(a+x*(1-log x))) = 1 → a = root) ∧
    fraction = 1/(1+root) ∧
    74544033211423/100000000000000 < fraction ∧
    fraction < 74544033211424/100000000000000 :=
  ⟨isRoot,fun _ h e => Scalar.unique ⟨h,e⟩ isRoot,rfl,fractionBounds⟩

variable [Fintype I] [Nonempty I] {X : I → Ω → ℝ}

/-- The sharp lower bound. The only computational premises are the two
    closed propositions evaluated in RunBoth.lean. -/
theorem freeOrder
    (small : accepted makeTable = true) (bigOK : verify make panels = true)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hX : iIndepFun X μ) :
    ∃ o : List I, o.Nodup ∧ (∀ i, i ∈ o) ∧ Integrable (receipt (option μ X) X o) μ ∧
      fraction*(∫ w, Finset.univ.sup' Finset.univ_nonempty (fun i => X i w) ∂μ)
        ≤ ∫ w, inspect (option μ X) o (fun i => X i w) ∂μ := by
  obtain ⟨o,ho,hj,hb⟩ := stopBound calibrated calibratedMean small bigOK hm hi hn hX
  refine ⟨o,ho.1,ho.2,hj,?_⟩
  simp only [prophet,Finset.sup'_apply] at hb
  exact hb

end Cert.Order
end
