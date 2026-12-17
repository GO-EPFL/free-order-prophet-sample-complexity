import FreeOrder.Lower.HKWorld
import FreeOrder.Model.IID

/-! An explicit critical sequence, uniform in the hard budget. The
constant in this statement is the root of the i.i.d. integral equation.
No search results or full-information guarantees enter the proof. -/
noncomputable section
open FreeOrder.Model FreeOrder.FullInfo MeasureTheory Set
namespace FreeOrder.Lower.HillKertz

theorem finite_rate_of_root {c : ℝ} (hc : 0 < c) (h1 : c < 1)
    (hr : (∫ x in Ioo (0:ℝ) 1, 1/(c⁻¹-1+x*(1-Real.log x))) = 1) :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧
      ∀ n : ℕ, 1 ≤ n → ∃ P : Instance n, P.HasPositiveFiniteMaximum ∧
        (∀ i j, P.law i = P.law j) ∧
        (∀ i, ∀ᵐ x ∂P.law i, x ≤ D*n) ∧
        1/2 ≤ P.expectedMaximum ∧
        ∀ k, ∀ L : Learner n k, L.expectedReward P ≤ (c + K/n)*P.expectedMaximum := by
  let V := coordinate c 1
  let M := ∫ t in (0:ℝ)..V, 1-(curve hc h1).G t
  let J := ∫ t in Ioi 0, intensity hc h1 t ^ 2
  let g := generator hc h1 0
  let D := V + 2
  have hV : 0 < V := endpoint_pos hc h1
  have hD : 1 ≤ D := by unfold D; linarith only [hV]
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hg : 0 < g := generator_positive hc h1 _
  have hM : 0 ≤ M := by
    unfold M
    rw [intervalIntegral.integral_of_le hV.le]
    exact integral_nonneg fun t => sub_nonneg.mpr ((curve hc h1).range t).2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  let R := J/2 + V/D + g + c*((M+1/2)/D)
  have hR : 0 < R := by unfold R; positivity
  refine ⟨D,2*R,hD0,by positivity,?_⟩
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  let H := D*n
  have hDH : D ≤ H := le_mul_of_one_le_right hD0.le hn1
  have hHH := hD.trans hDH
  have hH := hD0.trans_le hDH
  have hVH : V ≤ H := le_trans (by unfold D; linarith) hDH
  let p := (1/(n:ℝ))/H
  have hatom : p * H = 1/n := div_mul_cancel₀ _ hH.ne'
  have hp : p ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold p; positivity, (div_le_one hH).mpr (((div_le_one hn0).mpr hn1).trans hHH)⟩
  let P := (curve hc h1).world n hp hH.le
  have hbound (i : Fin n) : ∀ᵐ x ∂P.law i, x ≤ H :=
    (curve hc h1).world_bounded n hp hH.le hVH i
  have hmax := P.integrable_maximum_of_bounded hbound
  have hnp : (n:ℝ)*p*H = 1 := by rw [mul_assoc,hatom]; field_simp
  have hlow : 1/2 ≤ P.expectedMaximum := by
    have he := ((curve hc h1).world_prophet n hp hH hVH hnp).1
    change M + 1 - (M*1+1^2/2)/H ≤ P.expectedMaximum at he
    have hdiv : (M*1+1^2/2)/H ≤ M + 1/2 := by
      rw [div_le_iff₀ hH]
      nlinarith only [mul_le_mul_of_nonneg_left hHH (by positivity : 0 ≤ M+1/2)]
    linarith only [hdiv,he]
  refine ⟨P,⟨hmax,lt_of_lt_of_le (by norm_num) hlow⟩,fun _ _ => rfl,hbound,hlow,?_⟩
  intro k L
  have he := first_world_gap hc h1 hr (n:=n) hp hVH hatom
  let μ := replaceLaw ((curve hc h1).ordinary n) p H
  change (bellman μ)^[n] 0 - c * P.expectedMaximum ≤
    J/(2*n) + n*p*V + g/n + c*((M+1/2)/H) at he
  have hscaled : J/(2*n) + n*p*V + g/n + c*((M+1/2)/H) = R/n := by
    unfold R p H
    field_simp
  rw [hscaled] at he
  have hup : L.expectedReward P ≤ (bellman μ)^[n] 0 :=
    L.policy.iid_payoff_le P ((P.reservoirLaw k).prod L.seedLaw) hmax μ (fun _ => rfl)
  have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2*R/(n:ℝ))
  rw [add_mul]
  have hhalf : 2*R/(n:ℝ)*(1/2) = R/n := by ring
  rw [hhalf] at hmul
  linarith only [he,hup,hmul]

theorem finite_iid_rate :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧
      ∀ n : ℕ, 1 ≤ n → ∃ P : Instance n, P.HasPositiveFiniteMaximum ∧
        (∀ i j, P.law i = P.law j) ∧
        (∀ i, ∀ᵐ x ∂P.law i, x ≤ D*n) ∧
        1/2 ≤ P.expectedMaximum ∧
        ∀ k, ∀ L : Learner n k,
          L.expectedReward P ≤ (Cert.IID.Scalar.fraction + K/n)*P.expectedMaximum := by
  obtain ⟨hl,hu⟩ := Cert.IID.Scalar.fractionBounds
  exact finite_rate_of_root (by linarith) (by linarith) iid_root_integral

end FreeOrder.Lower.HillKertz
end
