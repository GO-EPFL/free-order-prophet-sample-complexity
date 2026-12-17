import FreeOrder.Upper.ClockFactors
import FreeOrder.Upper.MainBellman
import FreeOrder.Upper.MainSurvival

/-! Three blocks of independent local clocks. The initial and terminal
blocks have tied clocks at −1 and 2. The middle law has a density.
Only three first-moment identities per label are used. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model
open scoped Classical
namespace FreeOrder.Upper.Clock.Local
open FreeOrder.Upper.Main
variable {n : ℕ} {S : Type} [MeasurableSpace S]
variable {D : Local n S} {P : Instance n} {μ : Fin n → Measure S}

structure Blocks (D : Local n S) (P : Instance n) (μ : Fin n → Measure S) where
  τ : ℝ
  r : Fin n → ℝ
  c : Fin n → ℝ
  last : Fin n → ℝ
  mean : Fin n → ℝ
  d : Fin n → ℝ → ℝ
  pay : Fin n → ℝ → ℝ
  ρ : Fin n → ℝ → ℝ
  split : τ ∈ Icc (0:ℝ) 1
  reserve : ∀ i, r i ∈ Icc (0:ℝ) 1
  cap : ∀ i, c i ∈ Icc 0 (r i)
  late : ∀ i, last i ∈ Icc 0 (r i)
  nonneg : ∀ i, 0 ≤ mean i
  hd : ∀ i, IntervalIntegrable (d i) volume 0 1
  hp : ∀ i, IntervalIntegrable (pay i) volume 0 1
  qualification : ∀ i (f : ℝ → ℝ), Measurable f → (∀ t, f t ∈ Icc (0:ℝ) 1) →
    (∫ s, f (D.time i s) * D.mass P i s ∂μ i) =
      f (-1)*c i + (∫ t in (0:ℝ)..1, f t*d i t) + f 2*last i
  reward : ∀ i (f : ℝ → ℝ), Measurable f → (∀ t, f t ∈ Icc (0:ℝ) 1) →
    (∫ s, f (D.time i s) * D.earn P i s ∂μ i) =
      f (-1)*c i + (∫ t in (0:ℝ)..1, f t*pay i t) + f 2*τ*r i*mean i
  clock : ∀ i (f : ℝ → ℝ), Measurable f → (∀ t, f t ∈ Icc (0:ℝ) 1) →
    (∫ s, f (D.time i s) ∂μ i) =
      r i*((1-τ)*f (-1)+τ*f 2)+(1-r i)*(∫ t in (0:ℝ)..1, f t*ρ i t)

namespace Blocks
variable (B : Blocks D P μ)



theorem stop_eq (i j : Fin n) (t : ℝ) :
    D.stop P μ i j t =
      (earlier i j t).indicator (1 : ℝ → ℝ) (-1)*B.c j +
      (∫ u in (0:ℝ)..1, (earlier i j t).indicator (1 : ℝ → ℝ) u*B.d j u) +
      (earlier i j t).indicator (1 : ℝ → ℝ) 2*B.last j := by
  apply B.qualification j _ (measurable_const.indicator (measurable_earlier i j t))
  intro u
  simp only [Set.indicator_apply]
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem main_stop (i j : Fin n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    D.stop P μ i j t = B.c j + cumulative B.d j t := by
  have hl : (-1:ℝ) ∈ earlier i j t := Or.inl (by linarith only [ht.1])
  have hu : (2:ℝ) ∉ earlier i j t := by
    rintro (h|⟨h,_⟩) <;> linarith only [h,ht.2]
  rw [B.stop_eq,indicator_of_mem hl,indicator_of_notMem hu,Pi.one_apply,one_mul,zero_mul,add_zero]
  congr 1
  rw [cumulative,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le ht.1,
    ← Set.Iic_inter_Ioc_of_le ht.2,← Measure.restrict_restrict measurableSet_Iic,
    ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume.restrict (Ioc (0:ℝ) 1)) t] with u hu
  have h : u ∈ earlier i j t ↔ u ∈ Iic t := by simp [earlier,hu,le_iff_lt_or_eq]
  simp only [Set.indicator_apply,h,Pi.one_apply]
  split <;> simp

theorem main_reach (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    D.through P μ i t = omitOne B.c B.d i t := by
  unfold through omitOne survival
  simp only [B.main_stop _ _ ht,sub_add_eq_sub_sub]

theorem early_stop (i j : Fin n) :
    D.stop P μ i j (-1) = if j < i then B.c j else 0 := by
  have hu : (2:ℝ) ∉ earlier i j (-1) := by simp [earlier]; norm_num
  have hz : (∫ u in (0:ℝ)..1, (earlier i j (-1)).indicator (1 : ℝ → ℝ) u*B.d j u) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h : u ∉ earlier i j (-1) := by
      rintro (h|⟨h,_⟩) <;> linarith only [h,hu.1]
    simp [h]
  rw [B.stop_eq,hz,indicator_of_notMem hu]
  by_cases h : j < i <;> simp [earlier,h]

theorem late_stop (i j : Fin n) :
    D.stop P μ i j 2 = B.c j + cumulative B.d j 1 + if j < i then B.last j else 0 := by
  have hl : (-1:ℝ) ∈ earlier i j 2 := Or.inl (by norm_num)
  have he : (∫ u in (0:ℝ)..1, (earlier i j 2).indicator (1 : ℝ → ℝ) u*B.d j u) =
      cumulative B.d j 1 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have h : u ∈ earlier i j 2 := Or.inl (by linarith only [hu.2])
    simp [h]
  rw [B.stop_eq,he,indicator_of_mem hl]
  by_cases h : j < i <;> simp [earlier,h]

theorem early_reach (i : Fin n) :
    D.through P μ i (-1) = ∏ j ∈ Finset.univ with j < i, (1-B.c j) := by
  unfold through
  simp_rw [B.early_stop]
  rw [← show (Finset.univ.erase i).filter (fun j => j < i) =
      Finset.univ.filter (fun j => j < i) by
    ext j; simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,true_and]
    exact and_iff_right_of_imp (fun h => h.ne)]
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  split <;> simp

theorem total_early :
    (∑ i, D.through P μ i (-1)*B.c i) = 1 - ∏ i, (1-B.c i) := by
  rw [Finset.prod_one_sub_ordered,sub_sub_cancel]
  exact Finset.sum_congr rfl fun i _ => by rw [B.early_reach,mul_comm]

def terminal := ∑ i, D.through P μ i 2*B.τ*B.r i*B.mean i

variable [∀ j, IsProbabilityMeasure (μ j)]

theorem payoff (hP : Integrable Instance.maximum P.valuesLaw) :
    D.schedule.plan.payoff P (Measure.pi μ) = (1-∏ i, (1-B.c i)) + B.terminal +
      ∫ t in (0:ℝ)..1, income B.c B.d B.pay t := by
  have he (i : Fin n) : (∫ s, D.through P μ i (D.time i s) * D.earn P i s ∂μ i) =
      D.through P μ i (-1)*B.c i + (∫ t in (0:ℝ)..1, omitOne B.c B.d i t*B.pay i t) +
        D.through P μ i 2*B.τ*B.r i*B.mean i := by
    rw [B.reward i _ (D.through_antitone P μ i).measurable (D.through_unit P μ i)]
    congr 2
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    exact congrArg (· * B.pay i u) (B.main_reach i hu)
  rw [D.payoff_formula P μ hP]
  simp_rw [he]
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :=
    (B.hp i).continuousOn_mul (ac_survival B.c B.d B.hd (Finset.univ.erase i)).continuousOn
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,B.total_early,add_right_comm]
  unfold income omitOne terminal
  rw [intervalIntegral.integral_finsetSum hi]

end Blocks
end FreeOrder.Upper.Clock.Local
end
