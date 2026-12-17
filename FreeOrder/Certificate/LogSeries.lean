import FreeOrder.Certificate.PsiReal

noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

variable {x y : ℝ}

theorem addTerm (z : ℝ) (j n : ℕ) :
    oddTerms z j (n+1) = oddTerms z j n+z^n/(2*((j+n:ℕ):ℝ)+1) := by
  induction n generalizing j with
  | zero => simp [oddTerms]
  | succ n ih =>
    rw [oddTerms,ih,oddTerms,show j+1+n = j+(n+1) by omega,pow_succ]
    ring

def truncLog (n : ℕ) (x : ℝ) := 2*x*oddTerms (x*x) 0 n

theorem truncSucc (n : ℕ) (x : ℝ) : truncLog (n+1) x =
    truncLog n x + 2*x^(2*n+1)/(2*(n:ℝ)+1) := by
  unfold truncLog
  rw [addTerm,Nat.zero_add,pow_succ,pow_mul,pow_two]
  ring

theorem truncDeriv (n : ℕ) (hx : x^2 < 1) :
    HasDerivAt (truncLog n) (2*(1-x^(2*n))/(1-x^2)) x := by
  induction n with
  | zero =>
    rw [show truncLog 0 = (fun _ => 0) by ext; simp [truncLog,oddTerms]]
    simpa using (hasDerivAt_const x (0:ℝ))
  | succ n ih =>
    have hd := ((((hasDerivAt_id' x).pow (2*n+1)).const_mul 2).div_const (2*(n:ℝ)+1))
    rw [show truncLog (n+1) = fun y => truncLog n y+2*y^(2*n+1)/(2*(n:ℝ)+1)
      by ext; apply truncSucc]
    have h := ih.add hd
    simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at h
    convert h using 1 <;> try rfl
    rw [show 2*(n+1) = 2*n+2 by omega,pow_add]
    have hn : 0 < 2*(n:ℝ)+1 := by positivity
    have hh := sub_pos.mpr hx
    field_simp
    ring

def diffLog (n : ℕ) (x : ℝ) := log (1+x)-log (1-x)-truncLog n x

theorem diffDeriv (n : ℕ) (hl : 0 ≤ x) (hu : x < 1) :
    HasDerivAt (diffLog n) (2*x^(2*n)/(1-x^2)) x := by
  have h₁ : 0 < 1+x := by positivity
  have h₂ := sub_pos.mpr hu
  have h₃ : x^2 < 1 := by nlinarith
  have h₄ := sub_pos.mpr h₃
  have hi := ((hasDerivAt_id' x).const_sub 1).log h₂.ne'
  have h := ((logDeriv hl).sub hi).sub (truncDeriv n h₃)
  unfold diffLog
  convert h using 1 <;> try rfl
  field_simp
  ring

theorem diffLow (n : ℕ) (hl : 0 ≤ x) (hu : x < 1) : 0 ≤ diffLog n x := by
  have ht : diffLog n 0 = 0 := by simp [diffLog,truncLog]
  apply ht.ge.trans
  apply intervalRise hl
  intro t h
  have hu' := lt_of_le_of_lt h.2 hu
  have hs : 0 < 1-t^2 := by nlinarith [h.1]
  have hh : 0 ≤ t := h.1
  exact ⟨_,diffDeriv n hh hu',by positivity⟩

def errorCap (n : ℕ) (x y : ℝ) := 2*x^(2*n+1)/((2*(n:ℝ)+1)*(1-y^2))

theorem diffHigh (n : ℕ) (hl : 0 ≤ x) (hm : x ≤ y) (hu : y < 1) :
    diffLog n x ≤ errorCap n y y := by
  have hn := hl.trans hm
  have hy : 0 < 1-y^2 := by nlinarith
  have hn' : 0 < 2*(n:ℝ)+1 := by positivity
  have he : 0 ≤ errorCap n x y-diffLog n x := by
    have h₀ : errorCap n 0 y-diffLog n 0 = 0 := by simp [errorCap,diffLog,truncLog]
    apply h₀.ge.trans
    apply intervalRise (f:=fun t => errorCap n t y-diffLog n t) hl
    intro t ht
    have h₁ := ht.1
    have h₂ := ht.2.trans hm
    have h₃ := h₂.trans_lt hu
    have ht' : 0 < 1-t^2 := by nlinarith
    have hd := (((hasDerivAt_id' t).pow (2*n+1)).const_mul 2).div_const
      ((2*(n:ℝ)+1)*(1-y^2))
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at hd
    refine ⟨_,hd.sub (diffDeriv n h₁ h₃),sub_nonneg.mpr ?_⟩
    rw [show 2*((2*(n:ℝ)+1)*t^(2*n)*1)/((2*(n:ℝ)+1)*(1-y^2)) =
      2*t^(2*n)/(1-y^2) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) hy (by gcongr)
  apply (sub_nonneg.mp he).trans
  unfold errorCap
  gcongr

theorem series (hl : 1/33 ≤ y) (hu : y ≤ 1) :
    let t := (1-y)/(1+y)
    let l := 2*t*oddTerms (t*t) 0 128
    l ≤ -log y ∧ -log y ≤ l+2*(16/17)^257/(257*(1-(16/17)^2)) := by
  let t := (1-y)/(1+y)
  have hn : 0 < y := by linarith only [hl]
  have hp : 0 < 1+y := by positivity
  have h₁ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) hp.le
  have h₂ : t ≤ 16/17 := (div_le_iff₀ hp).mpr (by linarith only [hl])
  have h₃ : t < 1 := lt_of_le_of_lt h₂ (by norm_num)
  have hlog : log (1+t)-log (1-t) = -log y := by
    have he : (1-t)/(1+t) = y := by
      apply (div_eq_iff (by positivity : 1+t ≠ 0)).mpr
      unfold t
      field_simp
      ring
    have h := log_div (sub_pos.mpr h₃).ne' (by positivity : 1+t ≠ 0)
    rw [he] at h
    linarith only [h]
  have hi := diffHigh 128 h₁ h₂ (by norm_num)
  have hlo := diffLow 128 h₁ h₃
  rw [diffLog,hlog] at hi hlo
  have he : errorCap 128 (16/17) (16/17) = 2*(16/17)^257/(257*(1-(16/17)^2)) := by
    unfold errorCap
    rw [show 2*((128:ℕ):ℝ)+1 = 257 by norm_num]
  rw [he] at hi
  exact ⟨sub_nonneg.mp hlo,by
    change -log y ≤ truncLog 128 t+_
    rw [add_comm]
    exact sub_le_iff_le_add.mp hi⟩

end Cert.RealBridge
