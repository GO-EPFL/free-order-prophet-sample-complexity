import FreeOrder.Upper.RandomMix
import FreeOrder.Upper.BottomOracle
import FreeOrder.Upper.BottomTwoBlocks
import FreeOrder.Upper.BottomCombine

/-! A positive slack in the weighted inequalities lets us take a
finite subcover of the weight simplex before applying finite minimax.
The selected actions need not be measurable in the weights. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Grouping FreeOrder.Upper.Bottom
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots

theorem finite_response {I J : Type} [Fintype J] [Nonempty J] (a : I → J → ℝ)
    {b c : ℝ} (hbc : b < c)
    (h : ∀ w : J → ℝ, (∀ j, 0 ≤ w j) →
      ∃ i, (∑ j, w j)*c ≤ ∑ j, w j*a i j) :
    ∃ m : ℕ, ∃ _ : NeZero m, ∃ f : Fin m → I, ∃ p ∈ stdSimplex ℝ (Fin m),
      ∀ j, b ≤ ∑ t, p t * a (f t) j := by
  let U := fun i => {w : J → ℝ | b < ∑ j, w j * a i j}
  have ho (i : I) : IsOpen (U i) :=
    isOpen_lt continuous_const (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const)
  have hu : stdSimplex ℝ J ⊆ ⋃ i, U i := by
    intro w hw
    obtain ⟨i,hi⟩ := h w hw.1
    rw [hw.2,one_mul] at hi
    exact mem_iUnion.mpr ⟨i,hbc.trans_le hi⟩
  obtain ⟨s,hs⟩ := (isCompact_stdSimplex ℝ J).elim_finite_subcover U ho hu
  have hex (w : J → ℝ) (hw : w ∈ stdSimplex ℝ J) : ∃ i : s, b < ∑ j, w j*a i.val j := by
    obtain ⟨i,hi,hh⟩ := mem_iUnion₂.mp (hs hw)
    exact ⟨⟨i,hi⟩,hh⟩
  obtain ⟨i,_⟩ := hex _ (single_mem_stdSimplex ℝ (Classical.arbitrary J))
  let m := Fintype.card s
  let e := (Fintype.equivFin s).symm
  have im : NeZero m := ⟨(Fintype.card_pos_iff.mpr (show Nonempty (↥s) from ⟨i⟩)).ne'⟩
  let f := fun t : Fin m => (e t).val
  refine ⟨m,im,f,simultaneous (fun t => a (f t)) (fun _ => b) ?_⟩
  intro w hw
  let v := ∑ j, w j
  rcases (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hw i)).eq_or_lt with hzero|hp
  · have hz (j : J) : w j = 0 := le_antisymm ((Finset.single_le_sum (fun i _ => hw i)
      (Finset.mem_univ j)).trans_eq hzero.symm) (hw j)
    exact ⟨e.symm i,by simp [hz]⟩
  have hwp : (fun j => w j / v) ∈ stdSimplex ℝ J :=
    ⟨fun j => div_nonneg (hw j) hp.le,by rw [← Finset.sum_div]; exact div_self hp.ne'⟩
  obtain ⟨q,hq⟩ := hex _ hwp
  refine ⟨e.symm q,?_⟩
  simp only [f,Equiv.apply_symm_apply,← Finset.sum_mul]
  simp only [div_mul_eq_mul_div,← Finset.sum_div] at hq
  rw [mul_comm]
  exact ((lt_div_iff₀ hp).mp hq).le

variable {n m : ℕ}

def UpperRule (m : ℕ) := {R : Rule m // ∀ i, PositiveCut (R.take i)}

structure Mix (m : ℕ) where
  size : ℕ
  ne : NeZero size
  rule : Fin size → UpperRule m
  prob : Fin size → ℝ
  law : prob ∈ stdSimplex ℝ (Fin size)

attribute [instance] Mix.ne

def auxScore (P : Instance m) (C : ℝ) (R : UpperRule m) :=
  score P C (baseSchedule R.val).plan

def winsAll (P : Instance m) (C b : ℝ) (M : Mix m) : Prop :=
  ∀ j, b ≤ ∑ t, M.prob t * auxScore P C (M.rule t) j

def chooseMix (P : Instance m) (C b : ℝ) (M₀ : Mix m) : Mix m :=
  if h : ∃ M, winsAll P C b M then h.choose else M₀

lemma chooseMix_spec (P : Instance m) (C b : ℝ) (M₀ : Mix m) (h : ∃ M, winsAll P C b M) :
    winsAll P C b (chooseMix P C b M₀) := by
  rw [chooseMix,dif_pos h]
  exact h.choose_spec

variable {α a L : ℝ}
open Cert.RealBridge Cert.Path FreeOrder.FullInfo

theorem empirical_mix [Nontrivial (Fin m)] (Q W : Instance m)
    (hα : Params α) (hload : loadEstimate α)
    (ha : 0 < a) (hL : 1 ≤ L) (hcount : Q.positiveCount ≤ L)
    (hb : ∀ i, ∀ᵐ x ∂Q.law i, x ≤ 1) (hM : Q.expectedMaximum ≤ 6/1000)
    (hclass : 4 ≤ Q.totalFirstMoment ∨ ∃ i, a ≤ ∫ x, x ∂Q.law i)
    (herr : ∀ R : UpperRule m, ∀ j,
      |auxScore W (γ α) R j - auxScore Q (γ α) R j| ≤ 3/L^2) :
    ∃ M : Mix m, winsAll W (γ α) (margin a/L - 4/L^2) M := by
  have hpos : 0 < L := by linarith
  have hsep (w : Option (Fin m) → ℝ) (hw : ∀ j, 0 ≤ w j) :
      ∃ R : UpperRule m, (∑ j, w j)*(margin a/L-3/L^2) ≤ ∑ j, w j*auxScore W (γ α) R j := by
    obtain ⟨π,_,hu,hv⟩ := weighted_scores_cut Q hα hload ha hL hcount hb hM hclass w hw
    obtain ⟨R,hr,he⟩ := upper_realization hu
    let r : UpperRule m := ⟨R,hr⟩
    have h (j : Option (Fin m)) : score Q (γ α) π j - 3/L^2 ≤ auxScore W (γ α) r j := by
      have eq : auxScore Q (γ α) r j = score Q (γ α) π j := congrFun (he Q (γ α)) j
      linarith only [(abs_le.mp (herr r j)).1,eq]
    refine ⟨r,?_⟩
    rw [mul_sub]
    refine (sub_le_sub hv le_rfl).trans ?_
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (h j) (hw j)
  have hlt : margin a/L - 4/L^2 < margin a/L - 3/L^2 :=
    sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num) (by positivity)) _
  obtain ⟨d,hd,f,p,hp,h⟩ := finite_response (auxScore W (γ α)) hlt hsep
  exact ⟨⟨d,hd,f,p,hp⟩,h⟩

lemma winsAll_transfer (Q W : Instance m) (C b : ℝ) (M : Mix m)
    (herr : ∀ R : UpperRule m, ∀ j, |auxScore W C R j - auxScore Q C R j| ≤ 3/L^2)
    (h : winsAll W C b M) : winsAll Q C (b-3/L^2) M := by
  intro j
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun t _ =>
    mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (abs_le.mp (herr (M.rule t) j)).2) (M.law.1 t)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,M.law.2,one_mul] at ht
  linarith only [h j,ht]

end FreeOrder.Upper.Slots
end
