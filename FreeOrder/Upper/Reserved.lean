import FreeOrder.Upper.ThreeBlocks
import FreeOrder.Upper.BottomSlots

/-! Guaranteed reach and reward from the two reserve blocks. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model
open scoped Classical
namespace FreeOrder.Upper.Clock.Local.Blocks
open FreeOrder.Upper.Main
variable {n : ℕ} {S : Type} [MeasurableSpace S]
variable {D : Local n S} {P : Instance n} {μ : Fin n → Measure S} [∀ j, IsProbabilityMeasure (μ j)]
variable (B : Blocks D P μ)

omit [∀ j, IsProbabilityMeasure (μ j)] in
theorem early_bound (i : Fin n) : 1 - ∑ j, B.c j ≤ D.through P μ i (-1) := by
  rw [B.early_reach]
  have h := Pooling.product_deficit (Finset.univ.filter (fun j => j < i)) B.c
    (fun j _ => (B.cap j).1) (fun j _ => (B.cap j).2.trans (B.reserve j).2)
  have hl := h.2.2.1.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun j _ _ => (B.cap j).1))
  exact sub_le_comm.mp hl

theorem late_bound (i : Fin n) :
    alive B.c B.d 1 - ∑ j, B.r j ≤ D.through P μ i 2 := by
  have hm (j : Fin n) : B.c j + cumulative B.d j 1 ∈ Icc (0:ℝ) 1 :=
    (B.main_stop i j (right_mem_Icc.mpr zero_le_one)) ▸ D.stop_unit P μ i j 1
  have h := Slots.product_error (Finset.univ.erase i)
    (fun j => 1-B.c j-cumulative B.d j 1) (fun j => 1-D.stop P μ i j 2) B.r
    (fun j _ => by linarith only [(hm j).2]) (fun j _ => by linarith only [(hm j).1])
    (fun j _ => sub_nonneg.mpr (D.stop_unit P μ i j 2).2)
    (fun j _ => sub_le_self _ (D.stop_unit P μ i j 2).1)
    (fun j _ => (B.reserve j).1) (fun j _ => by
      rw [B.late_stop i j]
      split
      · linarith only [(B.late j).2]
      · linarith only [(B.reserve j).1])
  have h' : omitOne B.c B.d i 1 - D.through P μ i 2 ≤ ∑ j, B.r j :=
    h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ =>
      (B.reserve j).1))
  exact sub_le_comm.mp ((sub_le_sub_right (omitted_error B.c B.d 1 hm i).1 _).trans h')

theorem terminal_lower {z : ℝ} (hz : z ≤ alive B.c B.d 1 - ∑ j, B.r j) :
    B.τ * z * ∑ i, B.r i * B.mean i ≤ B.terminal := by
  unfold terminal
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc, mul_comm B.τ z]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hz.trans (B.late_bound i)) B.split.1) (B.reserve i).1)
    (B.nonneg i)

theorem reserve_bound {C ξ : ℝ} (hC : C ∈ Icc (0:ℝ) 1) (hξ : 0 < ξ)
    (hτ : B.τ = (1-C)/(C+ξ)) (he : (∑ j, B.c j) ≤ B.τ*ξ/2)
    (hz : 1-C-ξ/2 ≤ alive B.c B.d 1 - ∑ j, B.r j) (i : Fin n) :
    C ≤ (1-B.τ)*D.through P μ i (-1) + B.τ*D.through P μ i 2 := by
  rw [hτ] at he ⊢
  exact reserve_reach_margin hC.1 hC.2 hξ (hτ ▸ B.split.2) (B.early_bound i)
    (hz.trans (B.late_bound i)) he (Finset.sum_nonneg (fun j _ => (B.cap j).1))

theorem reach_exact (i : Fin n) :
    D.schedule.plan.reachProbability P (Measure.pi μ) i =
      B.r i*((1-B.τ)*D.through P μ i (-1)+B.τ*D.through P μ i 2)+
      (1-B.r i)*(∫ t in (0:ℝ)..1, omitOne B.c B.d i t*B.ρ i t) := by
  rw [D.reach_formula,B.clock i _ (D.through_antitone P μ i).measurable (D.through_unit P μ i)]
  congr 2
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact congrArg (· * B.ρ i t) (B.main_reach i ht)

theorem payoff_bellman (hP : Integrable Instance.maximum P.valuesLaw)
    (U h : Fin n → ℝ → ℝ) (b : ℝ) (v : ℝ → ℝ)
    (hv : AbsolutelyContinuousOnInterval v 0 1)
    (hv' : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt v (-(b + ∑ i, h i t)) t)
    (hend : v 1 = 0)
    (he : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, B.pay i t - B.d i t * v t = (1-B.r i) * B.ρ i t * U i t) :
    D.schedule.plan.payoff P (Measure.pi μ) + b * (∫ t in (0:ℝ)..1, alive B.c B.d t) =
      v 0 + (1-v 0)*(1-∏ i, (1-B.c i)) + B.terminal +
        ∫ t in (0:ℝ)..1, correction B.c B.r B.d B.ρ U h t := by
  rw [B.payoff hP]
  exact sharp_bellman B.c B.r B.d B.pay B.ρ U h b B.terminal v B.hd B.hp hv hv' hend he
end FreeOrder.Upper.Clock.Local.Blocks
end
