import FreeOrder.FullInfo.BonusPlan

/-! The large-sum and large-coordinate bounds imply a common positive
margin for all nonnegative inspection bonuses of total mass at most 1/9. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set FreeOrder.Model Cert.RealBridge Cert.Path Cert.Order
namespace FreeOrder.FullInfo

def heavyMargin (a : ℝ) := min (1/8) (a^3 * Real.exp (-32/a) / 64000)

lemma heavyMargin_pos {a : ℝ} (ha : 0 < a) : 0 < heavyMargin a := by
  unfold heavyMargin
  positivity

variable {n : ℕ} [Nontrivial (Fin n)] {a L α : ℝ} {c : Fin n → ℝ}

theorem weighted_heavy (P : Instance n) (hα : Params α) (hload : loadEstimate α)
    (ha : 0 < a) (hL : 1 ≤ L) (hcount : P.positiveCount ≤ L)
    (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (hM : P.expectedMaximum ≤ 6/1000)
    (hclass : 4 ≤ P.totalFirstMoment ∨ ∃ i, a ≤ ∫ x, x ∂P.law i)
    (hc : ∀ i, 0 ≤ c i) (hcost : (∑ i, c i) ≤ 1/9) :
    ∃ π : FreeOrder.Model.Plan n Unit, π.TakesCap 1 ∧
      (∀ s x i, x i = 0 → ¬π.accept s x i) ∧
      γ α*(P.expectedMaximum + ∑ i, c i) + heavyMargin a/L ≤ bonusPay P c π := by
  haveI : NeZero n := ⟨by
    intro he
    subst n
    exact Fin.elim0 (Classical.arbitrary (Fin 0))⟩
  have hn := P.integrable_maximum_of_bounded hb
  let X := fun i (x : Values n) => x i
  let μ := P.valuesLaw
  have hm (i : Fin n) : Measurable (X i) := measurable_pi_apply _
  have hi (i : Fin n) : Integrable (X i) μ := P.integrable_coordinate_of_maximum hn i
  have hnn (i : Fin n) : ∀ᵐ x ∂μ, 0 ≤ X i x := P.ae_nonnegative.mono fun _ h => h i
  have hind : iIndepFun X μ :=
    iIndepFun_pi (μ:=P.law) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hcap : P.expectedMaximum + ∑ i, c i < 1 := by linarith
  have hmean (i : Fin n) : (∫ x, X i x ∂μ) = ∫ x, x ∂P.law i := P.integral_coordinate i
  have hsum : (∑ i, ∫ x, X i x ∂μ) = P.totalFirstMoment :=
    Finset.sum_congr rfl fun i _ => hmean i
  have hprop : (∫ x, prophet X x ∂μ) = P.expectedMaximum := prophet_eq_expectation P
  have hp (i : Fin n) : Split.positive μ X i = (P.law i).real (Ioi 0) := by
    change P.valuesLaw.real ((fun x => x i) ⁻¹' Ioi 0) = _
    rw [← map_measureReal_apply (measurable_pi_apply i) measurableSet_Ioi,
      show P.valuesLaw.map (fun x => x i) = P.law i from (measurePreserving_eval P.law i).map_eq]
  have hcnt : (∑ i, Split.positive μ X i) ≤ L := by simp_rw [hp]; exact hcount
  have sufficient (o : List (Fin n)) (ho : Full o)
      (hv : γ α*(P.expectedMaximum + ∑ i, c i) + heavyMargin a/L ≤ evaluate (offerStep P c) o) :
      ∃ π : FreeOrder.Model.Plan n Unit, π.TakesCap 1 ∧
        (∀ s x i, x i = 0 → ¬π.accept s x i) ∧
        γ α*(P.expectedMaximum + ∑ i, c i) + heavyMargin a/L ≤ bonusPay P c π := by
    obtain ⟨π,hπ,hz,hpay⟩ := bonus_cap_compatible P hn hc o ho hcap
    exact ⟨π,hπ,hz,hv.trans_eq hpay.symm⟩
  rcases le_or_gt 4 P.totalFirstMoment with hhigh|hlow
  · obtain ⟨o,ho,hv⟩ := Split.large_sum hα hload hm hi hnn hind hc hL hcnt
    dsimp only [Split.mean] at hv
    rw [hprop,hsum] at hv
    apply sufficient o ho
    refine le_trans (add_le_add le_rfl ?_) hv
    have hγ : γ α ≤ 3/4 := (div_le_iff₀ (add_pos zero_lt_one hα.pos)).mpr
      (by linarith only [hα.lo])
    have h₀ := mul_le_mul_of_nonneg_left hhigh (sub_nonneg.mpr (γle hα))
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add hM hcost) (γpos hα).le
    have hL' := zero_lt_one.trans_le hL
    rw [div_le_div_iff₀ hL' (by positivity : 0 < 2*L)]
    have h₂ : 2*heavyMargin a ≤ (1-γ α)*P.totalFirstMoment/2 -
        γ α*(P.expectedMaximum + ∑ i, c i) := by
      linarith only [h₀,h₁,hγ,show heavyMargin a ≤ 1/8 from min_le_left _ _]
    linarith only [mul_le_mul_of_nonneg_right h₂ hL'.le]
  obtain ⟨i,hi'⟩ := hclass.resolve_left (not_le.mpr hlow)
  obtain ⟨o,ho,hv⟩ := bounded_large_mean hα hload hc hm hi hnn hind (hsum.trans_le hlow.le) i
    ((measurePreserving_eval P.law i).quasiMeasurePreserving.ae (hb i)) ha
    (hi'.trans_eq (hmean i).symm)
  rw [hprop,show -8*(4:ℝ) = -32 by norm_num] at hv
  exact sufficient o ho ((add_le_add le_rfl ((div_le_self (heavyMargin_pos ha).le hL).trans
    (min_le_right _ _))).trans hv)

end FreeOrder.FullInfo
end
