import FreeOrder.Lower.HKCost
import FreeOrder.Lower.HKEuler
import FreeOrder.Lower.Parameters

/-! All constants in the finite second-world comparisons are independent
of the choice of cutoff, perturbation, horizon, atom and sample budget. -/
open Set MeasureTheory
noncomputable section
namespace FreeOrder.Lower.HillKertz

variable {c : ℝ}

theorem second_world_uniform (hc : 0 < c) (h1 : c < 1)
    (hr : (∫ x in Ioo (0 : ℝ) 1, 1/(c⁻¹-1+x*(1-Real.log x))) = 1) :
    ∃ E : ℝ, 0 < E ∧ SecondEstimate hc h1 E := by
  let V := coordinate c 1
  let K := scaleConstant c
  let A := squareMoment hc h1 + V + 2*generator hc h1 0
  let D := 4*V + c*(2*V+2)
  have hV : 0 < V := endpoint_pos hc h1
  have hA : 0 < A := by
    have hj := squareMoment_nn hc h1
    have hg := generator_positive hc h1 0
    unfold A
    positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨A+D,by positivity,?_⟩
  intro n inst a θ δ q H B ha haV hθ ht hθV hK hq hH hVH hqH ν Q
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hθ' : 1+θ ∈ Icc (1:ℝ) 2 := ⟨by linarith,by linarith⟩
  have hs : (1+θ-1)*V ≤ a := by simpa only [add_sub_cancel_left] using hθV
  have hs' : K*(1+θ-1) ≤ 1 := by simpa only [add_sub_cancel_left] using hK
  obtain ⟨v,hv⟩ := B.flow_exists ha.le hθ'.1
  have hu (m : ℕ) (hm : m ≤ n) :
      |(bellman ν)^[m] 0 - v ((m:ℝ)/n)| ≤ A/n + 4*V/H :=
    hv.euler hr ha.le hθ' hm hq hH hVH hqH
  have hV' : V ≤ H := by change 2*V ≤ H at hVH; linarith
  have hbudget : A/n + 4*V/H + c*((2*V+2)/H) ≤ (A+D)*(1/n+1/H) := by
    have he : A/n + 4*V/H + c*((2*V+2)/H) = A*(1/n) + D*(1/H) := by
      unfold D
      ring
    rw [he]
    linarith only [show 0 ≤ A*(1/H) by positivity,show 0 ≤ D*(1/(n:ℝ)) by positivity]
  constructor
  · intro m hm
    have htime : (m:ℝ)/n ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one hn).mpr (by exact_mod_cast hm)⟩
    have hp := hv.close hr ha haV hθ'.1 hs htime
    rw [add_sub_cancel_left,← mul_assoc] at hp
    refine (abs_sub_le _ (v ((m:ℝ)/n)) _).trans ?_
    have hd : A/n + 4*V/H ≤ (A+D)*(1/n+1/H) :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ c*((2*V+2)/H))).trans hbudget
    rw [add_comm (5*a*scaleConstant c*θ)]
    exact add_le_add ((hu m hm).trans hd) hp
  let M := ∫ t in (0:ℝ)..V, 1-B.shifted.G t
  have hm : M ≤ V := by
    have hi : Continuous (fun x => 1-B.shifted.G x) := continuous_const.sub B.shifted.continuous
    have h := intervalIntegral.integral_mono_on hV.le (hi.intervalIntegrable (μ:=volume) _ _)
      (intervalIntegrable_const (c := (1:ℝ))) (fun x _ => sub_le_self _ (B.shifted.range x).1)
    simpa [M] using h
  have hmul : (n:ℝ)*q*H = 1+θ := by rw [mul_assoc,hqH,mul_div_cancel₀ _ hn.ne']
  have hl := (B.shifted.world_prophet n hq hH hV' hmul).1
  change M+(1+θ) - (M*(1+θ)+(1+θ)^2/2)/H ≤ Q.expectedMaximum at hl
  have hdef : M+(1+θ)-Q.expectedMaximum ≤ (2*V+2)/H := by
    apply le_trans (b := (M*(1+θ)+(1+θ)^2/2)/H) (by linarith only [hl])
    apply div_le_div_of_nonneg_right _ hH.le
    have hpos := zero_le_one.trans hθ'.1
    have hp := mul_le_mul hm hθ'.2 hpos hV.le
    linarith only [hp,pow_le_pow_left₀ hpos hθ'.2 2]
  have hterm := hv.gap hr ha haV hθ'.1 hs hs'
  rw [add_sub_cancel_left,mul_pow] at hterm
  have hup := (abs_le.mp (hu n le_rfl)).2
  rw [div_self hn.ne'] at hup
  change v 1 - c * (M + (1+θ)) ≤ _ at hterm
  linarith only [hterm,hup,hbudget,mul_le_mul_of_nonneg_left hdef hc.le]

end FreeOrder.Lower.HillKertz
end
