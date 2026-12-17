import FreeOrder.FullInfo.ClockMargin

/-! A finite rational scan for the benchmark. This implementation uses
a linear truncation depth in the reciprocal error. The root is used
only in the correctness statement. -/
open MeasureTheory Finset Set
namespace FreeOrder.FullInfo
noncomputable section

private abbrev C := Cert.IID.Scalar.fraction

lemma root_price : (∫ x in Ioo (0:ℝ) 1, priceKernel C x) = 1 := by
  have hc : 0 < C := by unfold C; linarith [Cert.IID.Scalar.fractionBounds.1]
  refine Eq.trans ?_ iid_root_integral
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  change C / (1 - C * clockCoordinate x) = 1/(C⁻¹ - 1 + x * (1-Real.log x))
  rw [show C⁻¹ - 1 + x * (1-Real.log x) = (1 - C * clockCoordinate x)/C by
    unfold clockCoordinate; field_simp; ring,one_div,inv_div]

lemma price_increase {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hx : x ∈ Ioo (0:ℝ) 1) : priceKernel a x + (b-a) ≤ priceKernel b x := by
  have h₁ := priceKernel_pos ha (hab.trans_lt hb) hx
  have h₂ := priceKernel_pos (ha.trans_le hab) hb hx
  have h := (clockCoordinate_bounds hx).1
  have hu : (1-a*clockCoordinate x)*(1-b*clockCoordinate x) ≤ 1 :=
    mul_le_one₀ (sub_le_self _ (mul_nonneg ha.le h)) h₂.le
      (sub_le_self _ (mul_nonneg (ha.le.trans hab) h))
  rw [add_comm,← le_sub_iff_add_le,priceKernel,priceKernel,div_sub_div _ _ h₂.ne' h₁.ne',
    le_div_iff₀ (mul_pos h₂ h₁)]
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hab)]

lemma truncation_test (q : ℚ) (hq : 0 < (q:ℝ)) (hu : (q:ℝ) ≤ 3/4) (N : ℕ) :
    (1 ≤ priceSum q N → C ≤ q) ∧
    (priceSum q N < 1 → (q:ℝ) ≤ C + 4*(3/4:ℝ)^(N+2)) := by
  have hc : 0 < C := by unfold C; linarith [Cert.IID.Scalar.fractionBounds.1]
  have hc' : C < 1 := by unfold C; linarith [Cert.IID.Scalar.fractionBounds.2]
  have hr : (q:ℝ) < 1 := by linarith
  have hI : IntegrableOn (priceKernel C) (Ioo 0 1) :=
    Integrable.of_integral_ne_zero (by rw [root_price]; norm_num)
  have hfin : volume (Ioo (0:ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  constructor
  · intro h
    by_contra! ht
    have hcomp := setIntegral_mono_on
      ((pricePolynomial_integrable q N).add (integrableOn_const (C:=C-q) hfin)) hI
      measurableSet_Ioo (fun _ hx => (add_le_add (priceKernel_sandwich hq hr hx N).1
        le_rfl).trans (price_increase hq ht.le hc' hx))
    simp only [Pi.add_apply] at hcomp
    rw [integral_add (pricePolynomial_integrable q N) (integrableOn_const hfin),
      pricePolynomial_integral,setIntegral_const,Real.volume_real_Ioo,sub_zero,
      max_eq_left zero_le_one,one_smul,root_price] at hcomp
    linarith only [hcomp,ht,show (1:ℝ) ≤ (priceSum q N:ℝ) by exact_mod_cast h]
  intro h
  rcases le_total (q:ℝ) C with hl|hl
  · exact hl.trans (le_add_of_nonneg_right (by positivity))
  let e := (q:ℝ)^(N+2)/(1-q)
  have he : e ≤ 4*(3/4:ℝ)^(N+2) := by
    unfold e
    have hh := div_le_div₀ (by positivity : 0 ≤ (3/4:ℝ)^(N+2)) (pow_le_pow_left₀ hq.le hu (N+2))
      (by norm_num : (0:ℝ) < 1/4) (show 1/4 ≤ 1-(q:ℝ) by linarith)
    exact hh.trans_eq (by ring)
  have hcomp := setIntegral_mono_on (hI.add (integrableOn_const (C:=(q:ℝ)-C) hfin))
    ((pricePolynomial_integrable q N).add (integrableOn_const (C:=e) hfin))
    measurableSet_Ioo (fun _ hx => (price_increase hc hl hr hx).trans
      (priceKernel_sandwich hq hr hx N).2)
  simp only [Pi.add_apply] at hcomp
  rw [integral_add hI (integrableOn_const hfin),
    integral_add (pricePolynomial_integrable q N) (integrableOn_const hfin),
    root_price,pricePolynomial_integral,setIntegral_const,setIntegral_const,
    Real.volume_real_Ioo,sub_zero,max_eq_left zero_le_one,one_smul,one_smul] at hcomp
  linarith only [hcomp,he,show (priceSum q N:ℝ) < 1 by exact_mod_cast h]

end

/-- Scan indices from left to right. If no index passes, use the last
index. The proof below excludes this fallback under the precision bound. -/
def gridPoint (m i : ℕ) : ℚ := 74/100 + (i:ℚ)/(100*m)
def scanRoot (m N : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => let i := scanRoot m N j
           if 1 ≤ priceSum (gridPoint m i) N then i else j+1

lemma scan_le (m N j : ℕ) : scanRoot m N j ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [scanRoot]
    split <;> omega

lemma scan_prev (m N j : ℕ) (h : 0 < scanRoot m N j) :
    priceSum (gridPoint m (scanRoot m N j - 1)) N < 1 := by
  induction j with
  | zero => simp [scanRoot] at h
  | succ j ih =>
    rw [scanRoot] at h ⊢
    split at h <;> rename_i he
    · rw [if_pos he]
      exact ih h
    · rw [if_neg he,Nat.add_sub_cancel]
      have hj : j = scanRoot m N j := by
        by_contra hn
        have hlt := lt_of_le_of_ne (scan_le m N j) (Ne.symm hn)
        clear h ih hn
        cases j with
        | zero => omega
        | succ j =>
          rw [scanRoot] at hlt he
          split at hlt <;> rename_i htest
          · rw [if_pos htest] at he
            exact he htest
          · omega
      rw [hj]
      exact lt_of_not_ge he

lemma scan_pass (m N j : ℕ) (h : 1 ≤ priceSum (gridPoint m j) N) :
    1 ≤ priceSum (gridPoint m (scanRoot m N j)) N := by
  cases j with
  | zero => exact h
  | succ j =>
    rw [scanRoot]
    split
    · assumption
    · exact h

def rootApprox (m : ℕ) := gridPoint m (scanRoot m (48*m) m)

lemma grid_real {m : ℕ} (i : ℕ) :
    (gridPoint m i : ℝ) = 74/100 + (i:ℝ)/(100*m) := by
  unfold gridPoint
  push_cast
  rfl

lemma grid_range {i m : ℕ} (hm : 1 ≤ m) (hi : i ≤ m) :
    (gridPoint m i : ℝ) ∈ Icc (74/100:ℝ) (3/4) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [grid_real]
  have hh : (i:ℝ)/(100*m) ≤ 1/100 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [show (i:ℝ) ≤ m by exact_mod_cast hi])
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

lemma grid_error {m : ℕ} (hm : 1 ≤ m) :
    4 * (3/4:ℝ)^(48*m+2) ≤ 1/(4*m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hh := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/3) (48*m+2)
  rw [show (1:ℝ)+1/3 = 4/3 by norm_num] at hh
  push_cast at hh
  rw [show (3/4:ℝ) = (4/3:ℝ)⁻¹ by norm_num,inv_pow,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

theorem rootApprox_correct {m : ℕ} (hm : 1000 ≤ m) :
    Cert.IID.Scalar.fraction ≤ (rootApprox m : ℝ) ∧
    (rootApprox m : ℝ) ≤ Cert.IID.Scalar.fraction + 1/(m:ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have htail := grid_error hm1
  have hp (i : ℕ) (hi : i ≤ m) := truncation_test (gridPoint m i)
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 74/100) (grid_range hm1 hi).1)
    (grid_range hm1 hi).2 (48*m)
  have htop : 1 ≤ priceSum (gridPoint m m) (48*m) := by
    by_contra! hh
    have h := (hp m le_rfl).2 hh
    rw [grid_real,show (m:ℝ)/(100*m) = 1/100 by field_simp] at h
    have hsmall : (1:ℝ)/(4*m) ≤ 1/4000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    unfold C at h
    linarith only [h,htail,hsmall,Cert.IID.Scalar.fractionBounds.2]
  let j := scanRoot m (48*m) m
  have hj : j ≤ m := scan_le _ _ _
  have hlow := (hp j hj).1 (scan_pass m (48*m) m htop)
  refine ⟨hlow,?_⟩
  have hj0 : 0 < j := by
    by_contra! hn
    rw [show j = 0 by omega,grid_real] at hlow
    unfold C at hlow
    norm_num at hlow
    linarith only [hlow,Cert.IID.Scalar.fractionBounds.1]
  have h := (hp (j-1) (by omega)).2 (scan_prev m (48*m) m hj0)
  rw [grid_real,Nat.cast_sub hj0,Nat.cast_one] at h
  change (gridPoint m j : ℝ) ≤ C + _
  rw [grid_real]
  rw [sub_div] at h
  have he : (1:ℝ)/(100*m) + 1/(4*m) ≤ 1/m := by field_simp; norm_num
  linarith only [h,htail,he]

end FreeOrder.FullInfo
