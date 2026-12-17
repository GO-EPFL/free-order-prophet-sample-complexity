import FreeOrder.Upper.ClockPayoff
import FreeOrder.Upper.PoissonProduct
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Pi

/-! Slot transfer by direct products. Each cell represents a label and
its possible slot. The fully independent product lies above both the
row and the column survival probabilities. -/
noncomputable section
open Finset MeasureTheory ProbabilityTheory FreeOrder.Model
open scoped Classical
namespace FreeOrder.Upper.Slots

variable {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem product_error (s : Finset ι) (f g c : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hu : ∀ i ∈ s, f i ≤ 1)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hv : ∀ i ∈ s, g i ≤ 1)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hd : ∀ i ∈ s, f i - g i ≤ c i) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) ≤ ∑ i ∈ s, c i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [forall_mem_insert] at hf hu hg hv hc hd
    have h := ih hf.2 hu.2 hg.2 hv.2 hc.2 hd.2
    have ha := mul_le_mul_of_nonneg_left h hf.1
    have hb := mul_le_of_le_one_left (sum_nonneg hc.2) hu.1
    have hc' := mul_le_mul_of_nonneg_right hd.1 (prod_nonneg hg.2)
    have hd' := mul_le_of_le_one_right hc.1 (prod_le_one hg.2 hv.2)
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    linarith only [ha,hb,hc',hd']

def sparse (p : σ → ℝ) : Prop := ∀ x y, p x ≠ 0 → p y ≠ 0 → x = y

def defect (p : σ → ℝ) : ℝ := if sparse p then 0 else (∑ j, p j)^2 / 2

lemma defect_nn (p : σ → ℝ) : 0 ≤ defect p := by unfold defect; split <;> positivity

lemma defect_upper (p : σ → ℝ) {b : ℝ} (h : (∑ j, p j) ≤ b) (hn : ∀ j, 0 ≤ p j) :
    defect p ≤ b^2 / 2 := by
  unfold defect
  split
  · positivity
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => hn _) h _) (by norm_num)

lemma prod_sparse (p : σ → ℝ) (hs : sparse p) :
    (∏ j, (1-p j)) = 1 - ∑ j, p j := by
  by_cases h : ∀ j, p j = 0
  · simp [h]
  obtain ⟨j,hj⟩ := not_forall.mp h
  have hz (i : σ) (_ : i ∈ univ) (hne : i ≠ j) : p i = 0 :=
    Classical.byContradiction fun hi => hne (hs i j hi hj)
  rw [sum_eq_single j hz (by simp),prod_eq_single j (fun i hi hne => by rw [hz i hi hne,sub_zero])
    (by simp)]

lemma cell_bounds (p : σ → ℝ) (hn : ∀ j, 0 ≤ p j) (hu : ∑ j, p j ≤ 1) :
    1 - ∑ j, p j ≤ ∏ j, (1-p j) ∧
      (∏ j, (1-p j)) - (1 - ∑ j, p j) ≤ defect p := by
  have hp (j : σ) : p j ≤ 1 := (single_le_sum (fun i _ => hn i) (mem_univ j)).trans hu
  have h := Pooling.product_deficit univ p (fun _ _ => hn _) (fun _ _ => hp _)
  refine ⟨by linarith only [h.2.2.1],?_⟩
  unfold defect
  split
  · rename_i hs
    rw [prod_sparse p hs,sub_self]
  linarith only [h.2.2.2]

def survive (p : ι → ℝ) := ∏ i, (1-p i)
def row (u : ι → σ → ℝ) (i : ι) := ∑ j, u i j
def col (u : ι → σ → ℝ) (j : σ) := ∑ i, u i j
def rowError (u : ι → σ → ℝ) := ∑ i, defect (u i)

lemma survival_bounds (p : ι → ℝ) (hn : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) :
    survive p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg (fun i _ => sub_nonneg.mpr (hu i)),
    prod_le_one (fun i _ => sub_nonneg.mpr (hu i)) (fun i _ => sub_le_self _ (hn i))⟩

theorem row_survival (u : ι → σ → ℝ) (hn : ∀ i j, 0 ≤ u i j)
    (hu : ∀ i, row u i ≤ 1) :
    survive (row u) ≤ ∏ i, survive (u i) ∧
    (∏ i, survive (u i)) - survive (row u) ≤ rowError u := by
  have hp (i : ι) (j : σ) : u i j ≤ 1 :=
    (single_le_sum (fun t _ => hn i t) (mem_univ j)).trans (hu i)
  have hm (i : ι) := survival_bounds (u i) (hn i) (hp i)
  have hx (i : ι) := cell_bounds (u i) (hn i) (hu i)
  have hnn (i : ι) : 0 ≤ row u i := sum_nonneg fun _ _ => hn i _
  exact ⟨prod_le_prod (fun i _ => sub_nonneg.mpr (hu i)) (fun i _ => (hx i).1),
    product_error univ (fun i => survive (u i)) (fun i => 1-row u i) (fun i => defect (u i))
      (fun i _ => (hm i).1) (fun i _ => (hm i).2)
      (fun i _ => sub_nonneg.mpr (hu i)) (fun i _ => sub_le_self _ (hnn i))
      (fun i _ => defect_nn _) (fun i _ => (hx i).2)⟩

theorem survival_transfer (u : ι → σ → ℝ) (hn : ∀ i j, 0 ≤ u i j)
    (hr : ∀ i, row u i ≤ 1) (hc : ∀ j, col u j ≤ 1) :
    survive (col u) - survive (row u) ≤ rowError u ∧
    survive (row u) - survive (col u) ≤ rowError (Function.swap u) := by
  obtain ⟨h1,h2⟩ := row_survival u hn hr
  obtain ⟨h3,h4⟩ := row_survival (Function.swap u) (fun i j => hn j i) hc
  have he : (∏ j, survive (Function.swap u j)) = ∏ i, survive (u i) :=
    Finset.prod_comm
  rw [he] at h3 h4
  exact ⟨(sub_le_sub h3 le_rfl).trans h2,(sub_le_sub h1 le_rfl).trans h4⟩

end FreeOrder.Upper.Slots
end
