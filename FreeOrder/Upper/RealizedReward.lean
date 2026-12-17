import FreeOrder.Upper.DeployedRows
import FreeOrder.Upper.RowTransfer
import FreeOrder.Upper.DesignModel
import FreeOrder.Upper.IdealNet

/-! The conditional reward comparison reduces to an estimate on each
row over the tilted prefix. The tail interval is paid out of the
strict compactness margin. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Main FreeOrder.Upper.Pooling FreeOrder.Upper.Small.Far
open scoped Classical
namespace FreeOrder.Upper.Clock.TimeLaw

variable {n : ℕ} (P : Instance n) (i : Fin n)
def costAt (w v : ℝ → ℝ) (t : ℝ) :=
  ∫ x, actionLoss (v t) (w t) x ∂P.law i
lemma costAt_nonneg (w v : ℝ → ℝ) (t : ℝ) : 0 ≤ costAt P i w v t :=
  integral_nonneg fun x => actionLoss_nonneg _ _ x

lemma costAt_eq (hP : ∀ j, ∀ᵐ x ∂P.law j, x ≤ 1) (w v : ℝ → ℝ) (t : ℝ) :
    costAt P i w v t = benefit P v i t - net P w v i t :=
  (paid_loss P i (P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hP) i)
    (w t) (v t)).symm

lemma costAt_int (hP : ∀ j, ∀ᵐ x ∂P.law j, x ≤ 1) {w v : ℝ → ℝ} (hw : Measurable w)
    (hv : Measurable v) (hvu : ∀ t ∈ Icc (0:ℝ) 1, v t ∈ Ico (0:ℝ) 1) :
    IntegrableOn (costAt P i w v) (Icc 0 1) := by
  have hm : Measurable (fun z : ℝ × ℝ => actionLoss (v z.1) (w z.1) z.2) :=
    measurable_actionLoss (hv.comp measurable_fst) (hw.comp measurable_fst) measurable_snd
  have hc : Measurable (costAt P i w v) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν:=P.law i)).measurable
  apply Integrable.of_bound hc.aestronglyMeasurable 2
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (costAt_nonneg P i w v t)]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
    actionLoss_nonneg (v t) (w t) x) (integrable_const (2:ℝ)) ?_).trans (by simp)
  filter_upwards [hP i,P.nonnegative i] with x hx hx'
  have hh := hvu t ht
  unfold actionLoss
  split <;> rw [sub_le_iff_le_add] <;> apply max_le <;> linarith only [hh.1,hh.2,hx,hx']

lemma benefit_bounds (hP : ∀ j, ∀ᵐ x ∂P.law j, x ≤ 1) {a t : ℝ} {v : ℝ → ℝ}
    (ht : 0 ≤ v t) :
    benefit (censored P a) v i t ∈ Icc 0 (moment P i) := by
  let Y := censored P a
  have hY := censored_bounded P a hP
  have hi := Y.integrable_maximum_iff.mp (Y.integrable_maximum_of_bounded hY) i
  exact ⟨excess_nonneg _ _ _,(integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => le_max_right _ _) hi
    ((Y.nonnegative i).mono fun _ hx => max_le (sub_le_self _ ht) hx)).trans
    (moment_censored_le P a i hP)⟩

lemma omit_unit {c : Fin n → ℝ} {d : Fin n → ℝ → ℝ} {t : ℝ}
    (hp : ∀ j, c j + cumulative d j t ∈ Icc (0:ℝ) 1) :
    omitOne c d i t ∈ Icc (0:ℝ) 1 := by
  have h (j : Fin n) : 0 ≤ 1-c j-cumulative d j t := by linarith only [(hp j).2]
  unfold omitOne survival
  exact ⟨Finset.prod_nonneg (fun j _ => h j),
    Finset.prod_le_one (fun j _ => h j) (fun j _ => by linarith only [(hp j).1])⟩

variable {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ}
  {ν : Fin n → Measure S} [∀ j, IsProbabilityMeasure (ν j)]
  (B : TimeLaw T ν) (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hT : ∀ j, Measurable (T j))
  {a : ℝ} {w : ℝ → ℝ} (hw : Measurable w)

theorem exact_step (ha : 0 ≤ a) (hc : 2*a < 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (htw : w t ∈ Ico (0:ℝ) 1) (v : ℝ → ℝ) :
    let Z := B.run P hP hT a hw
    let Y := censored P a
    Z.pay i t - Z.d i t*v t =
      (1-B.r i)*B.ρ i t*(benefit Y v i t - costAt Y i w v t) := by
  intro Z Y
  rw [costAt_eq Y i (censored_bounded P a hP),sub_sub_cancel]
  exact B.payment_step P ha hc ht htw v i

theorem tail_income (ha : 0 ≤ a) (hc : 2*a < 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (htw : w t ∈ Ico (0:ℝ) 1) (v : ℝ → ℝ) (hv : 0 ≤ v t) (hρ : B.ρ i t = 1) :
    let Z := B.run P hP hT a hw
    let Y := censored P a;
    -(B.r i * moment P i) - 2*costAt Y i w v t ≤ rowIncome Z.c Z.d Z.pay (benefit Y v) v i t := by
  intro Z Y
  have hu := B.run_unit P hP hT hw a ht
  have he := exact_step P i B hP hT hw ha hc ht htw v
  dsimp only at he
  rw [hρ,mul_one] at he
  exact row_off_prefix (omit_unit i hu) (B.reserve i)
    (omitted_error Z.c Z.d t hu i).1 (benefit_bounds P i hP hv) (costAt_nonneg Y i w v t) he

end FreeOrder.Upper.Clock.TimeLaw
end
