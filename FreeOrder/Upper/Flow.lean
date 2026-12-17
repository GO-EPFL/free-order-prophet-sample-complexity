import FreeOrder.Upper.PathTransfer
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! For positive time payment the elapsed-time integral has a global
inverse. The range estimate and the uniqueness proof use only the
monotonicity of the generator and its bounds. -/
noncomputable section
open MeasureTheory Set FreeOrder.Statistics
namespace FreeOrder.Upper

def elapsedTime (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, 1/g t

variable {g N : ℝ → ℝ} {b B : ℝ}

lemma elapsed_derivative (hg : Continuous g) (hp : ∀ x, 0 < g x) (x : ℝ) :
    HasDerivAt (elapsedTime g) (1/g x) x := by
  have h : Continuous (fun t => 1/g t) :=
    continuous_const.div hg (fun _ => (hp _).ne')
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma elapsed_onto (hg : Continuous g) (hp : ∀ x, 0 < g x) (hu : ∀ x, g x ≤ B) :
    Function.Surjective (elapsedTime g) := by
  have hB := (hp 0).trans_le (hu 0)
  have hc : Continuous (elapsedTime g) :=
    continuous_iff_continuousAt.mpr fun x => (elapsed_derivative hg hp x).continuousAt
  have hz : elapsedTime g 0 = 0 := by simp [elapsedTime]
  have hs (x y : ℝ) (hxy : x ≤ y) :
      (y-x)/B ≤ elapsedTime g y - elapsedTime g x := by
    rcases hxy.eq_or_lt with he|he
    · simp [he]
    obtain ⟨z,_,hd⟩ := exists_hasDerivAt_eq_slope (elapsedTime g) (fun z => 1/g z) he
      hc.continuousOn (fun t _ => elapsed_derivative hg hp t)
    have hl := (one_div_le_one_div_of_le (hp z) (hu z)).trans_eq hd
    have ht := (le_div_iff₀ (sub_pos.mpr he)).mp hl
    rwa [one_div, inv_mul_eq_div] at ht
  intro u
  rcases le_total 0 u with h|h
  · have hle := mul_nonneg h hB.le
    have hh := hs _ _ hle
    rw [sub_zero,hz,sub_zero,mul_div_cancel_right₀ _ hB.ne'] at hh
    exact (intermediate_value_Icc hle hc.continuousOn
      (show u ∈ Icc _ _ from ⟨hz.trans_le h,hh⟩)).imp fun _ h => h.2
  · have hle := mul_nonpos_of_nonpos_of_nonneg h hB.le
    have hh := hs _ _ hle
    rw [zero_sub,neg_div,mul_div_cancel_right₀ _ hB.ne',hz,zero_sub,neg_le_neg_iff] at hh
    exact (intermediate_value_Icc hle hc.continuousOn
      (show u ∈ Icc _ _ from ⟨hh,h.trans_eq hz.symm⟩)).imp fun _ h => h.2

theorem global_flow (hg : Continuous g) (hp : ∀ x, 0 < g x) (hu : ∀ x, g x ≤ B) :
    ∃ v : ℝ → ℝ, Continuous v ∧ StrictMono v ∧ v 0 = 0 ∧
      (∀ t, elapsedTime g (v t) = t) ∧ ∀ t, HasDerivAt v (g (v t)) t := by
  have hmono := strictMono_of_hasDerivAt_pos (elapsed_derivative hg hp)
    (fun x => one_div_pos.mpr (hp x))
  let e := StrictMono.orderIsoOfSurjective (elapsedTime g) hmono (elapsed_onto hg hp hu)
  have hr (u : ℝ) : elapsedTime g (e.symm u) = u := e.apply_symm_apply u
  refine ⟨e.symm,e.symm.continuous,e.symm.strictMono,?_,hr,?_⟩
  · apply hmono.injective
    rw [hr]
    simp [elapsedTime]
  intro t
  have hh := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
    (elapsed_derivative hg hp (e.symm t)) (one_div_pos.mpr (hp _)).ne'
    (Filter.Eventually.of_forall hr)
  simpa only [one_div,inv_inv] using hh

theorem positive_tail_flow (hN : Integrable N timeLaw) (hn : ∀ x, 0 ≤ N x) (hb : 0 < b) :
    ∃ v : ℝ → ℝ, Continuous v ∧ StrictMono v ∧ v 0 = 0 ∧
      (∀ t, elapsedTime (rateFromTail N b) (v t) = t) ∧
      (∀ t, HasDerivAt v (rateFromTail N b (v t)) t) ∧
      ∀ t ≥ 0, b*t ≤ v t ∧ v t ≤ (b+∫ u, N u ∂timeLaw)*t := by
  haveI : NullSingletonClass timeLaw := by unfold timeLaw; infer_instance
  have hcont : Continuous (rateFromTail N b) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hh : ContinuousOn (rateFromTail N b) (Ici (x-1)) :=
      continuousOn_const.add (hN.integrableOn.continuousOn_Ici_primitive_Ioi)
    exact hh.continuousAt (Ici_mem_nhds (by linarith))
  have hlo (x : ℝ) : b ≤ rateFromTail N b x :=
    le_add_of_nonneg_right (integral_nonneg hn)
  have hhi (x : ℝ) : rateFromTail N b x ≤ b+∫ u, N u ∂timeLaw :=
    add_le_add le_rfl (setIntegral_le_integral hN (Filter.Eventually.of_forall hn))
  obtain ⟨v,hv,hs,h0,he,hd⟩ := global_flow hcont (fun x => hb.trans_le (hlo x)) hhi
  refine ⟨v,hv,hs,h0,he,hd,?_⟩
  intro t ht
  rcases ht.eq_or_lt with rfl|ht
  · simp [h0]
  obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_slope v (fun t => rateFromTail N b (v t))
    ht hv.continuousOn (fun t _ => hd t)
  rw [h0,sub_zero,sub_zero] at hz
  exact ⟨(le_div_iff₀ ht).mp ((hlo _).trans_eq hz),
    (div_le_iff₀ ht).mp (hz.symm.trans_le (hhi _))⟩

end FreeOrder.Upper
end
