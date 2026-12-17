import FreeOrder.Upper.BottomDeploy
import FreeOrder.Upper.BottomRound

/-! A fixed two-block learner. The policy is specified on every
training array, including arrays outside the model's support. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Grouping FreeOrder.Upper.Bottom
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots

variable {n k N : ℕ} {C L a h α b : ℝ}
abbrev Code (n k : ℕ) := Fin n → Fin k → ℕ

def encode (h : ℝ) (y : Reservoir n k) : Code n k := fun i j => ⌈y i j/h⌉₊

def decode (h : ℝ) (y : Code n k) : Reservoir n k := fun i j => min ((y i j:ℝ)*h) 1

lemma encode_meas (h : ℝ) : Measurable (encode (n:=n) (k:=k) h) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => by
    have hm : Measurable (fun y : Reservoir n k => y i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact (hm.div_const h).nat_ceil

def blocks (h : ℝ) (y : Reservoir n (k+k)) : Code n k × Code n k :=
  (encode h (splitArray k k y).1,encode h (splitArray k k y).2)

lemma blocks_meas (h : ℝ) : Measurable (blocks (n:=n) (k:=k) h) := by
  have hm (i : Fin n) : Measurable (fun y : Reservoir n (k+k) => splitRow k k (y i)) :=
    (splitRow k k).measurable.comp (measurable_pi_apply i)
  exact ((encode_meas h).comp (measurable_pi_lambda _ fun i => (hm i).fst)).prodMk
    ((encode_meas h).comp (measurable_pi_lambda _ fun i => (hm i).snd))

def readBlocks (h : ℝ) (y : Reservoir n (k+k)) : Reservoir n k × Reservoir n k :=
  (decode h (blocks h y).1,decode h (blocks h y).2)

lemma read_preserving (P : Instance n) (hh : 0 < h) :
    MeasurePreserving (readBlocks (n:=n) (k:=k) h) (P.reservoirLaw (k+k))
      (((rounded P hh).reservoirLaw k).prod ((rounded P hh).reservoirLaw k)) := by
  have he : MeasurePreserving (fun y : Reservoir n k => fun i j => up h (y i j))
      (P.reservoirLaw k) ((rounded P hh).reservoirLaw k) :=
    measurePreserving_pi (fun i => Measure.pi fun _ : Fin k => P.law i)
      (fun i => Measure.pi fun _ : Fin k => (rounded P hh).law i)
      (f := fun _ y j => up h (y j)) (fun i =>
        measurePreserving_pi (fun _ : Fin k => P.law i) (fun _ => (rounded P hh).law i)
          (f:=fun _ => up h) (fun _ => ⟨up_meas _,rfl⟩))
  exact (he.prod he).comp (splitArray_preserves P k k)

variable (N : ℕ) [NeZero N] [NeZero k]

def fitted (L C a : ℝ) (z : Reservoir n k × Reservoir n k) : Plan n (AllSeeds n N) :=
  let J := chosen L z.1
  deploy J N (trained J N L C a z.2)

def heavy (n k : ℕ) [NeZero k] (h L C a : ℝ) : Learner n (k+k) where
  Seed := AllSeeds n N
  seedLaw := seeds n N
  policy := dispatch (blocks h)
    (fun t => (measurableSet_singleton t).preimage (blocks_meas h))
    (fun t => upPlan (fitted N L C a (decode h t.1,decode h t.2)) h)

lemma heavy_cap (hh : 0 < h) : (heavy N n k h L C a).policy.TakesCap 1 :=
  fun _ _ _ hi => upPlan_cap _ hh (deploy_cap _ _ _) _ _ _ hi

lemma heavy_frozen (y : Reservoir n (k+k)) :
    freezePilot (heavy N n k h L C a).policy y =
      upPlan (fitted N L C a (readBlocks h y)) h := rfl

open Cert.RealBridge Cert.Path FreeOrder.FullInfo
variable (P : Instance n)

theorem heavy_guarantee (hα : Params α) (hload : loadEstimate α)
    (ha : 0 < a) (hh : 0 < h) (hL : 2 ≤ L) (hN : L^8 ≤ (N:ℝ)) (hsmall : 2/L^4 < a)
    (hp : P.positiveCount ≤ L) (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (hM : P.expectedMaximum + h + 1/L^2 ≤ 6/1000)
    (hclass : 4 ≤ P.totalFirstMoment ∨ ∃ i, a ≤ means P i)
    (F : Set (Reservoir n k × Reservoir n k)) (hF : MeasurableSet F)
    (hprob : (((rounded P hh).reservoirLaw k).prod ((rounded P hh).reservoirLaw k)).real F ≤ 2/k)
    (hgood : ∀ z ∉ F, let J := chosen L z.1;
      (J.card:ℝ) ≤ 2*L^5 ∧ (∀ i ∉ J, ((rounded P hh).law i).real (Ioi 0) ≤ 2/L^4) ∧
        ValidComparison (rounded P hh) J N z.2 L (γ α)) (i : Option (Fin n)) :
    target P (γ α) i + margin a/L - 10/L^2 - h - 4/k ≤
      achievement (heavy N n k h L (γ α) a) P i := by
  let Q := rounded P hh
  let R := heavy N n k h L (γ α) a
  let A := readBlocks h ⁻¹' F
  let B := target P (γ α) i + margin a/L - 10/L^2 - h
  let μ := P.reservoirLaw (k+k)
  have hmp := read_preserving (k:=k) P hh
  have hA := hF.preimage hmp.measurable
  have hpA : μ.real A ≤ 2/k := by
    have he := map_measureReal_apply (μ:=μ) hmp.measurable hF
    rw [hmp.map_eq] at he
    exact he.symm.trans_le hprob
  have hQ := up_max P hb hh
  have hqM : Q.expectedMaximum + 1/L^2 ≤ 6/1000 :=
    (add_le_add hQ.2 le_rfl).trans hM
  have hqC : 4 ≤ Q.totalFirstMoment ∨ ∃ j, a ≤ means Q j := by
    rcases hclass with hhi|⟨j,hj⟩
    · exact Or.inl (hhi.trans (Finset.sum_le_sum fun j _ => up_mean P hb hh j))
    exact Or.inr ⟨j,hj.trans (up_mean P hb hh j)⟩
  have htarget : target P (γ α) i ≤ target Q (γ α) i := by
    cases i with
    | none => exact mul_le_mul_of_nonneg_left hQ.1 (γpos hα).le
    | some j => exact le_rfl
  have hB : B ≤ 2 := by
    have hT : target P (γ α) i ≤ 1 := by
      cases i with
      | none =>
        refine (mul_le_of_le_one_left P.expectedMaximum_nonnegative (Cert.Order.γle hα)).trans ?_
        linarith only [hM,hh,show 0 ≤ 1/L^2 by positivity]
      | some j => exact Cert.Order.γle hα
    have hm : margin a/L ≤ 1/100 :=
      (div_le_self (margin_pos ha).le (by linarith : 1 ≤ L)).trans (min_le_left _ _)
    unfold B
    linarith only [hm,hT,hh,show 0 ≤ 10/L^2 by positivity]
  let π : Plan n (Reservoir n (k+k) × AllSeeds n N) := R.policy
  obtain ⟨hi,he⟩ := result_freeze π P (P.integrable_maximum_of_bounded hb) μ (seeds n N) i
  have hl (y : Reservoir n (k+k)) : B - A.indicator (fun _ => (2:ℝ)) y ≤
      result (freezePilot π y) P (seeds n N) i := by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      exact (sub_nonpos.mpr hB).trans (result_nonneg (S:=AllSeeds n N) _ _ _ _)
    rw [indicator_of_notMem hy,sub_zero]
    obtain ⟨_,hτ,hv⟩ := hgood (readBlocks h y) hy
    have hx := trained_transfer Q _ _ hα hload ha hL hN hsmall hτ ((up_count P hh).trans_le hp)
      (rounded_bounded P hh) hqM hqC hv i
    have ht := hx.trans (upPlan_result P hb (fitted N L (γ α) a (readBlocks h y)) hh (seeds n N) i)
    have htf : freezePilot π y = upPlan (fitted N L (γ α) a (readBlocks h y)) h := rfl
    rw [htf]
    exact sub_le_iff_le_add.mpr ((sub_le_sub (add_le_add htarget le_rfl) le_rfl).trans ht)
  have hu := integral_mono ((integrable_const B).sub ((integrable_const _).indicator hA)) hi hl
  simp only [Pi.sub_apply] at hu
  rw [integral_sub (integrable_const B) ((integrable_const _).indicator hA),integral_const,
      probReal_univ,one_smul,integral_indicator_const _ hA,smul_eq_mul] at hu
  refine le_trans ?_ (hu.trans_eq he.symm)
  change B - 4/k ≤ B - μ.real A * 2
  exact sub_le_sub le_rfl ((mul_le_mul_of_nonneg_right hpA (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end FreeOrder.Upper.Slots
end
