import FreeOrder.Upper.RewardPoint
import FreeOrder.Upper.RewardTarget

/-! Integrate the true row correction over both portions of the clock.
The bound at zero mean is separate and never normalizes by that mean. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main FreeOrder.Upper.Small.Far
namespace FreeOrder.Upper.Clock.Design
open TimeLaw
variable {l a b θ ε t : ℝ} (D : Design l)

lemma ideal_int (m r A : ℝ) (z : ProfileScale) (hb : 0 < z.2) :
    IntegrableOn (D.idealPayment m r A z) (Icc D.η 1) := by
  let z' : ProfileScale := (z.1,(1+D.δ)*z.2)
  have hd : 0 < z'.2 := mul_pos (by linarith only [D.hδ.1]) hb
  have hη : D.η ∈ Ioc (0:ℝ) 1 := ⟨D.hη.1,D.prefix_mem.2.le⟩
  have ht : IntegrableOn (idealTilt z' D.η A) (Icc D.η 1) :=
    (((integrated_time z' hd hη).sub continuousOn_const).integrableOn_Icc.const_mul _).add
      ((prefix_adjustment_integrable (observed_time z' hd D.hη.1).integrableOn_Icc).const_mul _)
  have hi : IntegrableOn (fun u => m*integratedTail z u + m*idealTilt z' D.η A u - r)
      (Icc D.η 1) := ((((integrated_time z hb hη).integrableOn_Icc).const_mul m).add
        (ht.const_mul m)).sub (integrable_const r)
  exact IntegrableOn.continuousOn_mul (continuousOn_const.mul (observed_time z hb D.hη.1))
    hi isCompact_Icc

lemma reversed_int {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 1)) :
    IntegrableOn (fun t => f (1-t)) (Icc 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at hf ⊢
  simpa only [sub_self,sub_zero] using (hf.comp_sub_left 1).symm

lemma rev_int_eq (f : ℝ → ℝ) :
    (∫ u in Icc (0:ℝ) 1, f (1-u)) = ∫ u in Icc (0:ℝ) 1, f u := by
  rw [reverse_integral f zero_le_one,sub_zero,intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

variable {n k : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ}
  {ν : Fin n → Measure S} [∀ j, IsProbabilityMeasure (ν j)]
  {B : TimeLaw T ν} {P : Instance n} {y : Reservoir n k}
  (H : InspectionBounds B P y a b l θ D.δ D.η D.K (D.amplitude P))
  (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hT : ∀ j, Measurable (T j))

include H hP hT in
theorem integrated_income (i : Fin n) (hp : 0 < moment P i)
    (he : ε ∈ Icc 0 D.precision) (hm : moment P i ≤ ε) (hm' : moment P i ≤ D.τ)
    (ha : 2*a ≤ D.floor) (hr : B.r i = reserveChance P i a D.x D.p D.q)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, exactValue P a b t ∈ Ico (0:ℝ) 1)
    (hpath : ∀ t ∈ Icc D.η 1,
      |threshold (censored P a).tailCount b t-referencePath b t| ≤ ε ∧
      |empiricalPath y a b θ t-referencePath b t| ≤ ε ∧
      |empiricalPath y a b (1+D.δ) t-referencePath ((1+D.δ)*b) t| ≤ ε ∧
      |alive (B.run P hP hT a H.meas).c (B.run P hP hT a H.meas).d (1-t)-referenceSurvival t| ≤ ε) :
    let Z := B.run P hP hT a H.meas
    let Y := censored P a
    let v := exactValue P a b
    let w := inspectionPath y a b θ
    (moment P i)^2*idealNet D.η D.p D.q (D.amplitude P i) D.δ (rowState P i hP hp a D.x b) -
        D.κ/4*(moment P i)^2 - 2*(∫ t in Icc (0:ℝ) 1, costAt Y i w v t) ≤
      ∫ t in (0:ℝ)..1, rowIncome Z.c Z.d Z.pay (benefit Y v) v i t := by
  intro Z Y v w
  let f := rowIncome Z.c Z.d Z.pay (benefit Y v) v i
  let G := D.idealPayment (moment P i) (B.r i) (D.amplitude P i) (actualProfile P i hP hp,b)
  have hY := censored_bounded P a hP
  have hi := tail_supported Y hY
  have hv' := curve_meas hi Y.tailCount_nonnegative H.positive
  have hR : IntegrableOn f (Icc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact row_integrable _ _ _ _ _ Z.hd Z.hp (benefit_int Y v hv' (fun _ ht => (hv _ ht).1))
      (curve_ac hi Y.tailCount_nonnegative H.positive).continuousOn i
  have hL := costAt_int Y i hY H.meas hv' hv
  have hG : IntegrableOn G (Icc D.η 1) := D.ideal_int _ _ _ _ H.positive
  have hh := integrate_row (R:=fun t => f (1-t)) (L:=fun t => costAt Y i w v (1-t))
    (Ico_subset_Icc_self D.prefix_mem) (E:=D.κ/8*(moment P i)^2)
    (mul_nonneg (div_nonneg D.hκ.1.le (by norm_num)) (sq_nonneg _))
    (reversed_int hR) (reversed_int hL) hG
    (fun t ht => D.prefix_income H hP hT i hp he hm hm' ha ht (hpath t ht).1
      (fun _ hu => (hpath _ hu).2.1) (fun _ hu => (hpath _ hu).2.2.1) (hpath t ht).2.2.2)
    (F:=B.r i * moment P i) (fun t ht => by
      have ht' : 1-t ∈ Icc (0:ℝ) 1 :=
        ⟨sub_nonneg.mpr (ht.2.trans D.prefix_mem.2).le,sub_le_self _ ht.1⟩
      exact tail_income P i B hP hT H.meas H.ha H.cap ht' (H.relevant ht') v (hv _ ht').1
        (H.outside i _ ⟨sub_lt_sub_left ht.2 _,ht'.2⟩))
  rw [rev_int_eq f,rev_int_eq (costAt Y i w v)] at hh
  have hq := (reserveChance_bound P i hP a D.x_pos.le D.hp.1.le D.hp.2).1
  have htail : D.η*(B.r i*moment P i) ≤ D.κ/8*(moment P i)^2 := by
    rw [hr]
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hp.le) D.hη.1.le
    linarith only [h,mul_le_mul_of_nonneg_right D.hηq (sq_nonneg (moment P i))]
  have hnet : (∫ t in Icc D.η 1, G t) =
      (moment P i)^2*idealNet D.η D.p D.q (D.amplitude P i) D.δ (rowState P i hP hp a D.x b) := by
    unfold G
    rw [hr]
    exact (row_net_integral P i hP hp ⟨D.hη.1,D.prefix_mem.2⟩ H.positive
      (by linarith only [D.hδ.1] : 0 < 1+D.δ) a D.x D.p D.q (D.amplitude P i)).symm
  rw [← hnet,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  exact le_trans (by linarith only [htail]) hh

end FreeOrder.Upper.Clock.Design
end
