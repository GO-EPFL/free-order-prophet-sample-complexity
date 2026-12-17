import FreeOrder.Upper.BottomAverage
import FreeOrder.Statistics.IntegratedRisk

/-! Good pilot inequalities and the two levels of averaging. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small
variable {n m q : ℕ} {A : Type} [MeasurableSpace A]
variable {C η c K κ a δ : ℝ}

def energy (P : Instance n) := ∑ i, (means P i)^2

def premium (P : Instance n) (κ : ℝ) (i : Option (Fin n)) :=
  i.elim (κ*energy P) (fun _ => 0)

def penalty (K : ℝ) (i : Option (Fin n)) := i.elim K (fun _ => 0)

def fee (η c K : ℝ) := biasCost η c K + 2*(K/c^2)
def sensitivity (c K : ℝ) := K + 2*(K/c^2)*K

lemma energy_nonneg (P : Instance n) : 0 ≤ energy P :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma energy_le (P : Instance n) (hP : P.totalFirstMoment ≤ 6) (ha : 0 ≤ a)
    (hs : ∀ i, means P i ≤ a) : energy P ≤ 6*a := by
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hs i) (means_nonneg P i)
  simp_rw [← sq] at he
  rw [← Finset.sum_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right hP ha)

namespace Experiment
variable (E : Experiment n m q A) (ν : Measure A) (P : Instance n)

def GoodPilot (C η c K κ : ℝ) (y : Reservoir n m) : Prop :=
  (∀ i s, target P C i + premium P κ i - K*(pilotError P y)^2 ≤ E.value ν P i y s) ∨
  ∃ d : ℝ, d^2 ≤ K*((pilotError P y)^2 + (energy P)^2) ∧
    Calibrates (E.scoreLaw ν P y) C η c d ∧
    ∀ i, ∃ b : ℝ, |b| ≤ K ∧ ∀ s ∈ Icc (1-η) (1+η),
      target P C i + premium P κ i - K*(pilotError P y)^2 +
        b*(orderCDF (E.scoreLaw ν P y) s-C) - penalty K i*(s-1)^2 ≤ E.value ν P i y s

variable [IsProbabilityMeasure ν]

lemma value_nonneg (i : Option (Fin n)) (y : Reservoir n m) (s : ℝ) :
    0 ≤ E.value ν P i y s := result_nonneg _ _ _ _

lemma conditional_nonneg (r : Index m C) (i : Option (Fin n)) (y : Reservoir n m) :
    0 ≤ E.conditionalValue ν r P i y := result_nonneg _ _ _ _

lemma good_lower (hP : Integrable Instance.maximum P.valuesLaw) (r : Index m C) (hm : 1 ≤ m)
    (hC : C ∈ Icc (0:ℝ) 1) (hη : 0 < η) (hc : 0 < c) (hK : 0 < K) (hκ : 0 < κ)
    (hs : 2*(K/c^2)*K*energy P ≤ κ/2)
    (y : Reservoir n m) (hy : E.GoodPilot ν P C η c K κ y) (i : Option (Fin n))
    (ht : target P C i + premium P κ i ≤ 2) :
    target P C i + premium P (κ/2) i - sensitivity c K*(pilotError P y)^2 - fee η c K/m ≤
      E.conditionalValue ν r P i y := by
  obtain ⟨hi,he⟩ := E.conditional_eq ν r P hP i y
  rw [he]
  have hE := energy_nonneg P
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  rcases hy with hu|⟨d,hd,hcal,hv⟩
  · have h := integral_mono (integrable_const _) hi (fun z => hu i (r.scale z))
    rw [integral_const,probReal_univ,one_smul] at h
    have hcost : 0 ≤ fee η c K/m := by unfold fee biasCost; positivity
    have hh : K*(pilotError P y)^2 ≤ sensitivity c K*(pilotError P y)^2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
    have hp : premium P (κ/2) i ≤ premium P κ i := by
      cases i with
      | none => exact mul_le_mul_of_nonneg_right (half_le_self hκ.le) hE
      | some i => exact le_rfl
    exact le_trans (by linarith only [hh,hp,hcost]) h
  obtain ⟨b,hb,hl⟩ := hv i
  have hpen : 0 ≤ penalty K i := by cases i <;> simp [penalty,hK.le]
  have hh := average_calibrated (E.scoreLaw ν P y) r hm hC hη hc hcal (E.value ν P i y)
    hi (E.value_nonneg ν P i y) ht (mul_nonneg hK.le (sq_nonneg _)) hpen hb hl
  refine le_trans ?_ hh
  unfold fee sensitivity
  have hsq := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*(K/c^2) by positivity)
  have hsave := mul_le_mul_of_nonneg_right hs hE
  have ht₁ : 0 ≤ 2*(K/c^2)*K*(pilotError P y)^2 := by positivity
  have ht₂ : 0 ≤ 2*(K/c^2)/m := by positivity
  cases i with
  | none =>
    simp only [premium,penalty,Option.elim_none]
    rw [add_div,show 2*(K/c^2)/m = (K/c^2)*(2/m) by ring]
    linarith only [hsq,hsave]
  | some j =>
    simp only [premium,penalty,Option.elim_some,zero_div,zero_mul,sub_zero,add_div]
    linarith only [ht₁,ht₂]

end Experiment
end FreeOrder.Upper.Small
end
