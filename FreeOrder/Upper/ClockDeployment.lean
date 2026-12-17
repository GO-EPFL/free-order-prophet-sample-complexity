import FreeOrder.Upper.ClockDeploy
import FreeOrder.Upper.ClockPerturbation

/-! These estimates use the initial cap probability and the actual main
rate of the independent clocks. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock.TimeLaw
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main
variable {n : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ}
    {ν : Fin n → Measure S} [∀ i, IsProbabilityMeasure (ν i)]
variable (B : TimeLaw T ν) (P : Instance n) (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1)
    (hT : ∀ i, Measurable (T i)) {a b K t : ℝ} {w X : ℝ → ℝ} (hw : Measurable w)

theorem cap_cost (hr : ∀ i, B.r i ≤ K*moment P i) (a : ℝ) (i : Fin n) :
    (B.run P hP hT a hw).c i ∈ Icc 0 (K*(moment P i)^2) := by
  refine ⟨((B.run P hP hT a hw).cap i).1,?_⟩
  have hi := P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hP) i
  have hc : (P.law i).real (Ici 1) ≤ moment P i := by
    have h := mul_meas_ge_le_integral_of_nonneg (f:=id) (P.nonnegative i) hi 1
    rwa [one_mul] at h
  have hh := (mul_le_of_le_one_left (B.reserve i).1 (sub_le_self _ B.split.1)).trans (hr i)
  rw [sq,← mul_assoc]
  exact mul_le_mul hh hc measureReal_nonneg ((B.reserve i).1.trans (hr i))

theorem run_rate (ha : 0 ≤ a) (hcap : 2*a < 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hwt : w t ∈ Ico (0:ℝ) 1) (i : Fin n) :
    (B.run P hP hT a hw).d i t = (1-B.r i)*B.ρ i t*tail (censored P a) (w t) i := by
  change (1-B.r i)*B.ρ i t*bill P i a w 1 t = _
  rw [bill_main P i ha hcap ht hwt 1 measurable_const,integral_indicator_one measurableSet_Ioi]
  rfl

theorem run_unit (a : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : Fin n) :
    let L := B.run P hP hT a hw
    L.c i+cumulative L.d i t ∈ Icc (0:ℝ) 1 := by
  intro L
  rw [← L.main_stop i i ht]
  exact Local.stop_unit _ _ _ _ _ _

theorem run_perturbation (ha : 0 ≤ a) (hcap : 2*a < 1)
    (hX : Measurable X) (hx : ∀ u ∈ Icc (0:ℝ) 1, b*u ≤ X u)
    (he : ∀ u ∈ Icc (0:ℝ) 1, w u = X (1-u))
    (hu : ∀ u ∈ Icc (0:ℝ) 1, w u ∈ Ico (0:ℝ) 1)
    (hb : 0 < b) (hK : 0 ≤ K) (hr : ∀ i, B.r i ≤ K*moment P i)
    (hρ : ∀ i, ∀ u ∈ Icc (0:ℝ) 1, |B.ρ i u-1| ≤ K*moment P i)
    (ht : t ∈ Icc (0:ℝ) 1) :
    let L := B.run P hP hT a hw
    |alive L.c L.d t - flowSurvival (censored P a).tailCount X (1-t)| ≤
      productError b K * squareMass P := by
  intro L
  refine clock_perturbation P L.c B.r L.d B.ρ hP hb hX hx ht hK
    (B.cap_cost P hP hT hw hr a) B.reserve hr hρ L.hd (B.run_unit P hP hT hw a ht) ?_
  intro i u h
  rw [← he u h]
  exact B.run_rate P hP hT hw ha hcap h (hu _ h) i

end FreeOrder.Upper.Clock.TimeLaw
end
