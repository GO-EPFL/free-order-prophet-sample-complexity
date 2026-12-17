import FreeOrder.Upper.BottomDispatch

/-! The empirical optimizer does not use the true class of the instance
or the good event. Both are needed only to prove its guarantee. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Grouping FreeOrder.Upper.Bottom
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots

variable {n k N : ℕ} [NeZero N] {C L a α b : ℝ} (P : Instance n) (J : Finset (Fin n))

lemma mean_le_pos (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (i : Fin n) :
    means P i ≤ (P.law i).real (Ioi 0) := by
  rw [← integral_indicator_one measurableSet_Ioi]
  have hi := P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hb)
  apply integral_mono_ae (hi i) ((integrable_const _).indicator measurableSet_Ioi)
  filter_upwards [hb i] with x hx
  by_cases h : x ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem h]; exact hx
  rw [indicator_of_notMem h]; exact not_lt.mp h

lemma groupMaximum (hp : P.positiveCount ≤ L) (hL : 1 ≤ L)
    (hτ : ∀ i ∉ J, (P.law i).real (Ioi 0) ≤ 2/L^4)
    (hN : L^8 ≤ (N:ℝ)) (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (hv : groupMass P Jᶜ (Ioi 0) ≤ N) :
    |P.expectedMaximum-(grouped P J N hv).expectedMaximum| ≤ 1/L^2 := by
  obtain ⟨hi,he,hs⟩ := placement_exists J N
  have hlu : L ≤ ((common J N).card:ℝ) := by
    rw [common_size]
    exact (show L ≤ L^8 by simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 8)).trans hN
  obtain ⟨h₁,h₂⟩ := transfer_maximum J _ _ P hi he hs hp hlu (by positivity : 0 ≤ 2/L^4) hτ hb
  change (grouped P J N hv).expectedMaximum - P.expectedMaximum ≤ L^2 / (common J N).card / 2 at h₂
  rw [common_size] at h₂
  obtain ⟨_,_,h₃,h₄⟩ := numeric_losses hL hN
  exact abs_sub_le_iff.mpr ⟨h₁.trans h₄,h₂.trans h₃⟩

theorem deploy_transfer (hp : P.positiveCount ≤ L) (hL : 1 ≤ L)
    (hτ : ∀ i ∉ J, (P.law i).real (Ioi 0) ≤ 2/L^4)
    (hN : L^8 ≤ (N:ℝ)) (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (hv : groupMass P Jᶜ (Ioi 0) ≤ N) (M : Mix (J.card+N))
    (hC : C ∈ Icc (0:ℝ) 1) (h : winsAll (grouped P J N hv) C b M) (i : Option (Fin n)) :
    target P C i + b - 3/L^2 ≤ result (deploy J N M) P (seeds n N) i := by
  let Q := grouped P J N hv
  let μ := lottery J N
  let σ := fun t => (baseSchedule (M.rule t).val).plan
  let π := fun t => (schedule (n:=n) (M.rule t).val).plan
  obtain ⟨hi,he,hs⟩ := placement_exists J N
  have hlu : L ≤ ((common J N).card:ℝ) := by
    rw [common_size]
    exact (show L ≤ L^8 by simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 8)).trans hN
  obtain ⟨h₃,h₄,_⟩ := numeric_losses hL hN
  have ht (t : Fin M.size) :
      (σ t).payoff Q (Measure.dirac ()) - 2/L^2 ≤ (π t).payoff P (Measure.pi μ) ∧
      ∀ i, (∑ s, w μ i s * (σ t).reachProbability Q (Measure.dirac ()) s) - 2/L^2 ≤
        (π t).reachProbability P (Measure.pi μ) i := by
    obtain ⟨h₁,h₂⟩ := transfer_plan J _ _ P (M.rule t).val hi he hs hp hlu
      (by positivity : 0 ≤ 2/L^4) hτ hb
    change (σ t).payoff Q (Measure.dirac ()) - (2/L^4*L/2+L/(common J N).card)*L ≤
      (π t).payoff P (Measure.pi μ) at h₁
    change ∀ i, (∑ s, w μ i s * (σ t).reachProbability Q (Measure.dirac ()) s) -
      (2/L^4*L/2+L/(common J N).card) ≤ (π t).reachProbability P (Measure.pi μ) i at h₂
    rw [common_size] at h₁ h₂
    exact ⟨(sub_le_sub le_rfl h₃).trans h₁,fun i => (sub_le_sub le_rfl h₄).trans (h₂ i)⟩
  rw [deploy_eq J N M P (P.integrable_maximum_of_bounded hb)]
  cases i with
  | none =>
    have hs₁ : b ≤ ∑ t, M.prob t * ((σ t).payoff Q (Measure.dirac ()) - C*Q.expectedMaximum) := h none
    have hs₂ := Finset.sum_le_sum (s:=Finset.univ) fun t _ =>
      mul_le_mul_of_nonneg_left (ht t).1 (M.law.1 t)
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,M.law.2,one_mul] at hs₁ hs₂
    have hx : C * (P.expectedMaximum - Q.expectedMaximum) ≤ 1/L^2 :=
      (mul_le_mul_of_nonneg_left (abs_le.mp (groupMaximum P J hp hL hτ hN hb hv)).2 hC.1).trans
        (mul_le_of_le_one_left (by positivity) hC.2)
    change C*P.expectedMaximum + b - _ ≤ ∑ t, M.prob t * (π t).payoff P (Measure.pi μ)
    linarith only [hx,hs₁,hs₂,show 3/L^2 = 1/L^2+2/L^2 by ring]
  | some i =>
    have hr (s : Fin (J.card+N)) : b+C ≤ ∑ t, M.prob t * (σ t).reachProbability Q (Measure.dirac ()) s := by
      have hh : b ≤ ∑ t, M.prob t * ((σ t).reachProbability Q (Measure.dirac ()) s - C) := h (some s)
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,M.law.2,one_mul] at hh
      exact le_sub_iff_add_le.mp hh
    have hw := Finset.sum_le_sum (s:=Finset.univ) fun s _ =>
      mul_le_mul_of_nonneg_left (hr s) (w_nonneg μ i s)
    rw [← Finset.sum_mul,w_sum,one_mul] at hw
    simp only [Finset.mul_sum] at hw
    rw [Finset.sum_comm] at hw
    have hs₂ := Finset.sum_le_sum (s:=Finset.univ) fun t _ =>
      mul_le_mul_of_nonneg_left ((ht t).2 i) (M.law.1 t)
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,M.law.2,one_mul,Finset.mul_sum] at hs₂
    simp_rw [mul_left_comm (w μ i _) (M.prob _)] at hw
    change C + b - _ ≤ ∑ t, M.prob t * (π t).reachProbability P (Measure.pi μ) i
    linarith only [hw,hs₂,show 2/L^2 ≤ 3/L^2 from div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)]

def trained [NeZero k] (N : ℕ) [NeZero N] (L C a : ℝ)
    (y : Reservoir n k) : Mix (J.card+N) :=
  if hy : ∀ i j, 0 ≤ y i j then
    if hv : groupMass (empirical y hy) Jᶜ (Ioi 0) ≤ N then
      chooseMix (grouped (empirical y hy) J N hv) C (margin a/L-4/L^2) (defaultMix _)
    else defaultMix _
  else defaultMix _

open Cert.RealBridge Cert.Path FreeOrder.FullInfo

theorem trained_transfer [NeZero k] (y : Reservoir n k) (hα : Params α)
    (hload : loadEstimate α) (ha : 0 < a) (hL : 2 ≤ L) (hN : L^8 ≤ (N:ℝ))
    (hsmall : 2/L^4 < a) (hτ : ∀ i ∉ J, (P.law i).real (Ioi 0) ≤ 2/L^4)
    (hp : P.positiveCount ≤ L) (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (hM : P.expectedMaximum + 1/L^2 ≤ 6/1000)
    (hclass : 4 ≤ P.totalFirstMoment ∨ ∃ i, a ≤ means P i)
    (hvalid : ValidComparison P J N y L (γ α)) (i : Option (Fin n)) :
    target P (γ α) i + margin a/L - 10/L^2 ≤
      result (deploy J N (trained J N L (γ α) a y)) P (seeds n N) i := by
  obtain ⟨hy,hv,hq,_,_,herr⟩ := hvalid
  let Q := grouped P J N hv
  let W := grouped (empirical y hy) J N hq
  have hN2 : 2 ≤ N := by
    have hl := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 1 ≤ 8)
    rw [pow_one] at hl
    exact_mod_cast hL.trans (hl.trans hN)
  haveI : Nontrivial (Fin (J.card+N)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hqB : ∀ s, ∀ᵐ x ∂Q.law s, x ≤ 1 := auxiliary_bounded P _ (slots_feasible P J N hv) hb
  have hL' : 1 ≤ L := by linarith
  have hqM : Q.expectedMaximum ≤ 6/1000 := by
    have hh : -(1/L^2) ≤ P.expectedMaximum - Q.expectedMaximum :=
      (abs_le.mp (groupMaximum P J hp hL' hτ hN hb hv)).1
    linarith only [hh,hM]
  have hm : Q.totalFirstMoment = P.totalFirstMoment ∧ Q.positiveCount = P.positiveCount :=
    preserved_moments P (lottery J N) (slots_feasible P J N hv) hb
  have hc : 4 ≤ Q.totalFirstMoment ∨ ∃ s, a ≤ ∫ x, x ∂Q.law s := by
    rcases hclass with hl|⟨j,hj⟩
    · exact Or.inl (hl.trans_eq hm.1.symm)
    have hj' : j ∈ J := by
      by_contra h
      exact (not_le.mpr hsmall) ((hj.trans (mean_le_pos P hb j)).trans (hτ j h))
    obtain ⟨hi,he,_⟩ := placement_exists J N
    exact Or.inr ⟨privateIndex J N j,hj.trans_eq
      (private_mean J _ _ P hi he (slots_feasible P J N hv) hb j hj').symm⟩
  have he : ∀ R : UpperRule (J.card+N), ∀ j,
      |auxScore W (γ α) R j - auxScore Q (γ α) R j| ≤ 3/L^2 :=
    fun R => herr R.val (fun s => (R.property s).2)
  have hex := empirical_mix Q W hα hload ha hL' (hm.2.trans_le hp) hqB hqM hc he
  have hw : winsAll W (γ α) (margin a/L-4/L^2) (trained J N L (γ α) a y) := by
    rw [trained,dif_pos hy,dif_pos hq]
    exact chooseMix_spec W _ _ _ hex
  have h := deploy_transfer P J hp hL' hτ hN hb hv _ ⟨(γpos hα).le,Cert.Order.γle hα⟩
    (winsAll_transfer Q W _ _ _ he hw) i
  exact (le_of_eq (by ring)).trans h

end FreeOrder.Upper.Slots
end
