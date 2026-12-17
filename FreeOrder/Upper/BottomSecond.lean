import FreeOrder.Upper.BottomLearn

/-! Large-mean branch at the exact prophet constant, uniformly in the
number of labels. Both training blocks have exactly m samples per law. -/
open MeasureTheory Set Filter FreeOrder.Model FreeOrder.Upper.Grouping FreeOrder.Upper.Bottom
open Cert.RealBridge Cert.Path FreeOrder.FullInfo
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots

variable {n m : ℕ} {α a K ρ : ℝ}

lemma second_of_coordinates (R : Learner n (m+m)) (hR : R.policy.TakesCap 1)
    (h : ∀ P : Instance n, domain P m → (4 ≤ P.totalFirstMoment ∨ ∃ i, a/4 ≤ means P i) →
      ∀ i, target P (γ α) i + ρ/(1+Real.log (m:ℝ)) - K/m ≤ achievement R P i) :
    secondTask (γ α) a ρ K m R :=
  ⟨hR,fun P hP hc => ⟨h P hP hc none,fun i => h P hP hc (some i)⟩⟩

lemma second_eventually (hα : Params α) (hload : loadEstimate α) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 5 ≤ K → ∀ n : ℕ,
      ∃ R : Learner n (m+m), secondTask (γ α) a (margin (a/4)/4) K m R := by
  have ha' : 0 < a/4 := by positivity
  have hmarg := margin_pos ha'
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [actual_score_transfer (show (0:ℝ) < 4 by norm_num),eventually_ge_atTop 2000,
    ht.eventually (eventually_ge_atTop 2000),ht.eventually (eventually_ge_atTop (2/(a/4))),
    ht.eventually (eventually_ge_atTop (20/margin (a/4)))] with m hst hm hl haL hmL
  change (2000:ℝ) ≤ Real.log m at hl
  change 2/(a/4) ≤ Real.log m at haL
  change 20/margin (a/4) ≤ Real.log m at hmL
  intro K hK n
  let L := 2*(1+Real.log (m:ℝ))
  have hL : 2 ≤ L := by unfold L; linarith
  have hlo : Real.log m < L := by unfold L; linarith
  have hhi : L ≤ 4 * Real.log m := by unfold L; linarith
  have hL1 : 1 ≤ L := by linarith
  have hpos : 0 < L := by linarith
  have hm2 : (2000:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  haveI : NeZero m := ⟨by omega⟩
  let N := ⌈L^8⌉₊
  have hN : L^8 ≤ (N:ℝ) := Nat.le_ceil _
  haveI : NeZero N := ⟨by
    have ht' : 0 < (N:ℝ) := (by positivity : 0 < L^8).trans_le hN
    exact (show 0 < N by exact_mod_cast ht').ne'⟩
  have hsmall : 2/L^4 < a/4 := by
    have hu : L ≤ L^4 := by simpa using pow_le_pow_right₀ hL1 (by decide : 1 ≤ 4)
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ ha').mp ((haL.trans_lt hlo).trans_le hu)
  have htop : 1/(m:ℝ)+1/L^2 ≤ 1/1000 := by
    have hs : (2000:ℝ) ≤ L^2 := (hl.trans hlo.le).trans
      (by simpa using pow_le_pow_right₀ hL1 (by decide : 1 ≤ 2))
    exact (add_le_add (div_le_div_of_nonneg_left zero_le_one (by norm_num) hm2)
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) hs)).trans (by norm_num)
  have hb : 10/L^2 ≤ margin (a/4)/2/L := by
    have hh := (div_le_iff₀ hmarg).mp (hmL.trans hlo.le)
    field_simp
    linarith only [hh]
  have hh : 0 < 1/(m:ℝ) := by positivity
  refine ⟨heavy N n m (1/m) L (γ α) (a/4),second_of_coordinates _ (heavy_cap _ hh) ?_⟩
  intro P hP hc i
  have hcount : (rounded P hh).positiveCount ≤ L := (up_count P hh).trans_le hP.2.2.2.2
  obtain ⟨F,hF,hprob,hgood⟩ := hst (rounded P hh) L (γ α) N hcount hL hhi hN
    ⟨(γpos hα).le,Cert.Order.γle hα⟩ (rounded_bounded P hh)
  have hM : P.expectedMaximum + 1/m + 1/L^2 ≤ 6/1000 := by
    linarith only [htop,hP.2.2.1]
  have hv := heavy_guarantee N P hα hload ha' hh hL hN hsmall hP.2.2.2.2 hP.1 hM hc F hF hprob hgood i
  have he : margin (a/4)/4/(1+Real.log m) = margin (a/4)/2/L := by
    unfold L
    have hlog : 0 < 1 + Real.log m := by linarith
    field_simp
    ring
  rw [he]
  refine le_trans ?_ hv
  have hke : 1/(m:ℝ)+4/m ≤ K/m := by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hm0.le
  have hm' : margin (a/4)/L = margin (a/4)/2/L + margin (a/4)/2/L := by ring
  linarith only [hke,hb,hm']

theorem second_rate (hα : Params α) (hload : loadEstimate α) (ha : 0 < a) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      ∃ R : Learner n (m+m), secondTask (γ α) a ρ K m R := by
  obtain ⟨m₀,h₀⟩ := eventually_atTop.1 (second_eventually hα hload ha)
  let ρ := margin (a/4)/4
  let K := 5 + 2*(m₀:ℝ)
  have hρ : 0 < ρ := div_pos (margin_pos (by positivity)) (by norm_num)
  have hK : 5 ≤ K := by unfold K; linarith [Nat.cast_nonneg (α:=ℝ) m₀]
  refine ⟨ρ,K,hρ,by linarith,?_⟩
  intro n m _ hm
  by_cases h : m₀ ≤ m
  · exact h₀ m h K hK n
  haveI : NeZero m := ⟨by omega⟩
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hlarge : 2 ≤ K/m := by
    rw [le_div_iff₀ hm0]
    have hle : (m:ℝ) < m₀ := by exact_mod_cast not_le.mp h
    unfold K
    linarith
  let R := heavy 1 n m 1 2 (γ α) (a/4)
  refine ⟨R,second_of_coordinates R (heavy_cap _ zero_lt_one) ?_⟩
  intro P hP _ i
  have ht : target P (γ α) i ≤ 1 := by
    cases i with
    | none =>
      exact (mul_le_of_le_one_left P.expectedMaximum_nonnegative (Cert.Order.γle hα)).trans
        (hP.2.2.1.trans (by norm_num))
    | some j => exact Cert.Order.γle hα
  have hr : ρ/(1+Real.log m) ≤ 1 := by
    refine (div_le_self hρ.le (le_add_of_nonneg_right (Real.log_nonneg hm1))).trans ?_
    unfold ρ
    linarith only [show margin (a/4) ≤ 1/100 from min_le_left _ _]
  exact (show target P (γ α) i + ρ/(1+Real.log m) - K/m ≤ 0 by linarith only [ht,hr,hlarge]).trans
    (result_nonneg R.policy P (dataLaw R P) i)

end FreeOrder.Upper.Slots
end
