import FreeOrder.Lower.HKSplice
import FreeOrder.Lower.RatioTest

/-! Convert the analytic estimates for the two perturbed laws into
a test on the learner's full training and online transcript. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model
open scoped Classical
namespace FreeOrder.Lower

theorem MaximumCurve.world_size {V p H b : ℝ} (A : MaximumCurve V) (n : ℕ) [NeZero n]
    (hp : p ∈ Icc (0:ℝ) 1) (hV : 0 ≤ V) (hH : 4 ≤ H) (hVH : V ≤ H)
    (hb : (n:ℝ)*p*H = b) (hb' : b ∈ Icc (1:ℝ) 2) :
    let P := A.world n hp (hV.trans hVH)
    P.HasPositiveFiniteMaximum ∧ P.expectedMaximum ≤ V+2 := by
  have hH' : 0 < H := by linarith
  let M := ∫ x in (0:ℝ)..V, 1-A.G x
  have hm : 0 ≤ M := by
    unfold M
    rw [intervalIntegral.integral_of_le hV]
    exact integral_nonneg fun x => sub_nonneg.mpr (A.range x).2
  have hu : M ≤ V := by
    have hi := (continuous_const.sub A.continuous : Continuous (fun t => 1-A.G t))
    have h := intervalIntegral.integral_mono_on hV (hi.intervalIntegrable (μ:=volume) _ _)
      (intervalIntegrable_const (c := (1:ℝ))) (fun x _ => sub_le_self _ (A.range x).1)
    simpa [M] using h
  obtain ⟨hl,hup⟩ := A.world_prophet n hp hH' hVH hb
  have hd : (M*b+b^2/2)/H ≤ M + 1/2 := by
    rw [div_le_iff₀ hH']
    have h2 := pow_le_pow_left₀ (zero_le_one.trans hb'.1) hb'.2 2
    nlinarith only [h2,mul_le_mul_of_nonneg_left hb'.2 hm,
      mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ M+1/2),hm]
  refine ⟨⟨Instance.integrable_maximum_of_bounded _
    (A.world_bounded n hp hH'.le hVH),lt_of_lt_of_le ?_ hl⟩,hup.trans (add_le_add hu hb'.2)⟩
  change 0 < M + b - (M*b+b^2/2)/H
  linarith only [hb'.1,hd]

theorem atom_cost {p q θ : ℝ} {n : ℕ} (hp : 0 < p) (hq : q ≤ 1/2)
    (ht : 0 ≤ θ) (he : q = (1+θ)*p) (hn : 0 < (n:ℝ)) (hl : (n:ℝ)*p ≤ 1) :
    (p-q)^2/(q*(1-q)) ≤ 2*θ^2/n := by
  have hpq : p ≤ q := by rw [he]; nlinarith
  have hden : p/2 ≤ q*(1-q) := by nlinarith
  have hh : 0 < q*(1-q) := by linarith
  rw [div_le_div_iff₀ hh hn, show p-q = -θ*p by rw [he];ring, mul_pow,neg_sq]
  have hh' := mul_le_mul_of_nonneg_left hl (show 0 ≤ θ^2*p by positivity)
  linarith only [hh',mul_le_mul_of_nonneg_left hden (sq_nonneg θ)]

theorem actual_window_test {n k : ℕ} (P Q : Instance n)
    (hP : P.HasPositiveFiniteMaximum) (hQ : Q.HasPositiveFiniteMaximum)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ i, P.law i = μ) (hν : ∀ i, Q.law i = ν)
    {V ρ d C r a M l u α : ℝ} {v : ℝ → ℝ}
    (hV : 0 < V) (hρ : 0 < ρ) (hd : 0 < d) (hα : 0 < α) (ha : 0 < a)
    (hl : 0 < l) (hlu : l < u) (hu : u < 1)
    (hv : ∀ t ∈ Icc l u, v t ∈ Icc (V/4) (V/2))
    (hn : 4 ≤ (u-l)*n)
    (hθ : α / Real.sqrt (k+1) ≤ 1/4)
    (hlow : ρ ≤ P.valuesLaw.real {x | ∀ i, x i ≤ V/16})
    (hdens : ∀ m ∈ ({μ,ν} : Set (Measure ℝ)),
      ENNReal.ofReal (d/n) • volume.restrict (Ioc 0 V) ≤ m)
    (hw₀ : ∀ m : ℕ, m ≤ n → |(bellman μ)^[m] 0 - v (m/n)| ≤ V*(α/Real.sqrt (k+1))/16)
    (hw₁ : ∀ m : ℕ, m ≤ n → |(bellman ν)^[m] 0 - (1+α/Real.sqrt (k+1))*v (m/n)| ≤
      V*(α/Real.sqrt (k+1))/16)
    (L : Likelihood μ ν r) (hinfo : Real.exp ((n:ℝ)*(k+1)*r) ≤ 1+(ρ/4)^2)
    (hM : P.expectedMaximum + Q.expectedMaximum ≤ M)
    (hdef : ((bellman μ)^[n] 0 - C*P.expectedMaximum) +
      ((bellman ν)^[n] 0 - C*Q.expectedMaximum) + a/(k+1)*M ≤
       min ((V/16)*(ρ/2)) (((u-l)/2)*d*ρ*(V/8)^2*α^2/16) / (k+1)) :
    ∀ A : Learner n k, A.expectedReward P ≤ (C - a / (k+1)) * P.expectedMaximum ∨
      A.expectedReward Q ≤ (C - a / (k+1)) * Q.expectedMaximum := by
  obtain ⟨J,hJ,hwin⟩ := ranks_in_window hl hlu hu hn
  have hn' : 0 < (n:ℝ) := pos_of_mul_pos_right (by linarith : 0 < (u-l)*n)
    (sub_nonneg.mpr hlu.le)
  have hsep (j : Fin n) (hj : j ∈ J) :=
    separated_decisions hV (hv _ (hwin j hj)) ⟨by positivity,hθ⟩
      (hw₀ _ (Nat.sub_le n (j.val+1))) (hw₁ _ (Nat.sub_le n (j.val+1)))
  have hsum := triangle_sum_floor (k:=k) hn' (by positivity : 0 < V/16) hρ
    (half_pos (sub_pos.mpr hlu)) hd (by positivity : 0 < V/8) hα J hJ
  refine pair_ratio_test P Q hP hQ hμ hν J (by positivity) hρ (by positivity)
    (by positivity) hlow ?_ (fun j hj => (hsep j hj).2.1) ?_ L hinfo ha hM (hdef.trans hsum)
  · intro j hj
    exact le_trans (by linarith : 2*(V/16) ≤ V/8) (hsep j hj).1
  intro j hj m hm
  have hs := hsep j hj
  have hset : Ioc (Plan.iidSchedule μ n (j.val+1)) (Plan.iidSchedule ν n (j.val+1)) ⊆ Ioc 0 V :=
    Ioc_subset_Ioc ((by positivity : 0 ≤ V/8).trans hs.1) (hs.2.2.trans (by linarith))
  apply le_trans _ (hdens m hm)
  intro E
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_mono_set volume hset E) _

end FreeOrder.Lower
end
