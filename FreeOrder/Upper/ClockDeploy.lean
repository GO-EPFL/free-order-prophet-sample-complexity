import FreeOrder.Upper.ClockLaw

/-! Realizing the three-block hypotheses from a law of times and the
actual marginal distributions. The time law is independent of the live
offer and its censoring mark. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open scoped Classical
namespace FreeOrder.Upper.Clock.TimeLaw
open FreeOrder.Upper.Pooling
variable {n : ℕ} {S : Type} [MeasurableSpace S]
variable {T : Fin n → S → ℝ} {ν : Fin n → Measure S} [∀ i, IsProbabilityMeasure (ν i)]
variable (B : TimeLaw T ν) (P : Instance n) (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
variable (hT : ∀ i, Measurable (T i)) (a : ℝ) {w : ℝ → ℝ} (hw : Measurable w)

lemma bill_cap (i : Fin n) :
    bill P i a w 1 (-1) = (P.law i).real (Ici 1) := by
  rw [bill_early,integral_indicator_one measurableSet_Ici]

include hP in
lemma cap_pay (i : Fin n) :
    bill P i a w id (-1) = (P.law i).real (Ici 1) := by
  rw [bill_early,← integral_indicator_one measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [hP i] with x hx
  simp only [Set.indicator_apply,mem_Ici,Pi.one_apply,id_eq]
  split
  · exact le_antisymm hx (by assumption)
  rfl

lemma last_pay (i : Fin n) : bill P i a w id 2 = moment P i := by
  rw [bill_late]
  apply integral_congr_ae
  filter_upwards [P.nonnegative i] with x hx
  simp only [Set.indicator_apply,mem_Ioi,id_eq]
  split
  · rfl
  · exact le_antisymm hx (le_of_not_gt (by assumption))

def run : Local.Blocks (placement T hT a w hw) P (draw ν) where
  τ := B.τ
  r := B.r
  c i := (1-B.τ)*B.r i*(P.law i).real (Ici 1)
  last i := B.τ*B.r i*tail P 0 i
  mean := moment P
  d i := B.rate P i (a:=a) (w:=w) 1
  pay i := B.rate P i (a:=a) (w:=w) id
  ρ := B.ρ
  split := B.split
  reserve := B.reserve
  cap i := by
    have h := mul_nonneg (sub_nonneg.mpr B.split.2) (B.reserve i).1
    exact ⟨mul_nonneg h measureReal_nonneg,(mul_le_of_le_one_right h measureReal_le_one).trans
      (mul_le_of_le_one_left (B.reserve i).1 (sub_le_self _ B.split.1))⟩
  late i := by
    have h := mul_nonneg B.split.1 (B.reserve i).1
    exact ⟨mul_nonneg h measureReal_nonneg,(mul_le_of_le_one_right h measureReal_le_one).trans
      (mul_le_of_le_one_left (B.reserve i).1 B.split.2)⟩
  nonneg i := integral_nonneg_of_ae (P.nonnegative i)
  hd i := B.rate_int P i hw (f:=1) measurable_const
    (Filter.Eventually.of_forall fun _ => ⟨zero_le_one,le_rfl⟩)
  hp i := B.rate_int P i hw measurable_id ((P.nonnegative i).and (hP i))
  qualification i g hg hu := by
    have h := B.payment P i hT hw (a:=a) (f:=1) measurable_const
      (Filter.Eventually.of_forall fun _ => ⟨zero_le_one,le_rfl⟩) g hg hu
    have he (z : S × ℝ) :
        (∫ x, {x | live a w (T i z.1) z.2 x}.indicator (1 : ℝ → ℝ) x ∂P.law i) =
        (placement T hT a w hw).mass P i z := by
      exact integral_indicator_one ((placement T hT a w hw).mtake i |>.preimage
        (measurable_prodMk_left (x:=z)))
    simp_rw [he] at h
    rw [bill_cap,bill_late,integral_indicator_one measurableSet_Ioi] at h
    simp only [mul_assoc] at h ⊢
    exact h
  reward i g hg hu := by
    have h := B.payment P i hT hw (a:=a) measurable_id ((P.nonnegative i).and (hP i)) g hg hu
    rw [cap_pay P hP,last_pay] at h
    exact h
  clock i g hg hu := by
    change (∫ z, g (T i z.1) ∂(ν i).prod cutoffLaw) = _
    rw [integral_fun_fst (fun s => g (T i s)),probReal_univ,one_smul,B.test i g hg hu]
end FreeOrder.Upper.Clock.TimeLaw
end
