import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith

/-! Simultaneous score guarantees from weighted guarantees. We allow an
arbitrary finite set of plans and an arbitrary finite set of tests. -/
open Set Finset
open scoped Classical
noncomputable section
namespace FreeOrder.Upper

variable {I J : Type*} [Fintype I] [Fintype J]

def payoffMap (a : I → J → ℝ) : (I → ℝ) →ₗ[ℝ] (J → ℝ) :=
  ∑ i, (LinearMap.proj i).smulRight (a i)

omit [Fintype J] in
lemma payoffMap_apply (a : I → J → ℝ) (p : I → ℝ) (j : J) :
    payoffMap a p j = ∑ i, p i * a i j := by
  simp [payoffMap, LinearMap.sum_apply,Finset.sum_apply]

theorem simultaneous (a : I → J → ℝ) (b : J → ℝ)
    (h : ∀ w : J → ℝ, (∀ j, 0 ≤ w j) → ∃ i, (∑ j, w j*b j) ≤ ∑ j, w j*a i j) :
    ∃ p ∈ stdSimplex ℝ I, ∀ j, b j ≤ ∑ i, p i * a i j := by
  let S := payoffMap a '' stdSimplex ℝ I
  have hc : Convex ℝ S := (convex_stdSimplex ℝ I).linear_image (payoffMap a)
  have hk : IsCompact S := (isCompact_stdSimplex ℝ I).image (LinearMap.continuous_on_pi _)
  by_cases hd : Disjoint S (Ici b)
  · obtain ⟨f,u,v,hlo,hu,hhi⟩ := geometric_hahn_banach_compact_closed hc hk
      (convex_Ici _) isClosed_Ici hd
    let e : J → J → ℝ := fun j => Pi.single j 1
    let w := fun j => f (e j)
    have hw (j : J) : 0 ≤ w j := by
      by_contra! hw
      have hb := hhi b self_mem_Ici
      let t := (f b-v)/(-w j)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hb.le) (neg_nonneg.mpr hw.le)
      have ht' : b+t • e j ∈ Ici b := by
        change b ≤ b + t • e j
        apply le_add_of_nonneg_right
        intro i
        change 0 ≤ t * (Pi.single j 1 : J → ℝ) i
        exact mul_nonneg ht (by by_cases h : i = j <;> simp [h])
      have hx := hhi _ ht'
      rw [map_add,map_smul,smul_eq_mul] at hx
      have he : t*(-w j) = f b-v := div_mul_cancel₀ _ (neg_pos.mpr hw).ne'
      change v < f b + t*w j at hx
      linarith only [hx,he]
    have he (x : J → ℝ) : f x = ∑ j, w j * x j := by
      have hx : ∑ j, x j • e j = x := by
        ext i
        simp [Finset.sum_apply,e,Pi.single_apply]
      calc
        _ = f (∑ j, x j • e j) := congrArg f hx.symm
        _ = _ := by simp [map_sum,map_smul,w,mul_comm]
    obtain ⟨i,hi⟩ := h w hw
    have ha : a i ∈ S := by
      refine ⟨(Pi.single i 1 : I → ℝ),single_mem_stdSimplex _ _,?_⟩
      ext j
      simp [payoffMap_apply,Pi.single_apply]
    have hl := hlo _ ha
    have hh := hhi b self_mem_Ici
    rw [he] at hl hh
    exact (not_le_of_gt (hl.trans (hu.trans hh)) hi).elim
  obtain ⟨x,⟨p,hp,rfl⟩,hx⟩ := Set.not_disjoint_iff.mp hd
  exact ⟨p,hp,fun j => (hx j).trans_eq (payoffMap_apply a p j)⟩

open TopologicalSpace

/-- For a measurable random score table, choose a mixture measurably.
On any data set where all weighted tests have value at least η, the
chosen mixture attains every score strictly above η-δ. No assumption
on bad data sets is needed. -/
theorem measurable_simultaneous [Nonempty I] {Y : Type*} [MeasurableSpace Y]
    (a : Y → I → J → ℝ) (hm : ∀ i j, Measurable (fun y => a y i j))
    (η : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : Y → I → ℝ, Measurable p ∧ (∀ y, p y ∈ stdSimplex ℝ I) ∧
      ∀ y, (∀ w : J → ℝ, (∀ j, 0 ≤ w j) →
        ∃ i, (∑ j, w j*η) ≤ ∑ j, w j*a y i j) →
        ∀ j, η-δ < ∑ i, p y i*a y i j := by
  letI : Nonempty (stdSimplex ℝ I) :=
    ⟨⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary I)⟩⟩
  let d := denseSeq (stdSimplex ℝ I)
  let good := fun y n => ∀ j, η-δ < ∑ i, (d n).val i * a y i j
  have hgood (n : ℕ) : MeasurableSet {y | good y n} := by
    unfold good
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const
      (Finset.measurable_fun_sum _ fun i _ => (hm i j).const_mul _)
  have hnone : MeasurableSet {y | ¬ ∃ n, good y n} := by
    change MeasurableSet {y | ∃ n, good y n}ᶜ
    rw [setOf_exists]
    exact (MeasurableSet.iUnion hgood).compl
  let pick := fun y n => good y n ∨ ¬ ∃ m, good y m
  have hp (y : Y) : ∃ n, pick y n := by
    by_cases h : ∃ m, good y m
    · exact h.imp fun _ hn => Or.inl hn
    exact ⟨0,Or.inr h⟩
  have hf : Measurable (fun y => Nat.find (hp y)) :=
    measurable_find hp (fun n => (hgood n).union hnone)
  refine ⟨fun y => (d (Nat.find (hp y))).val,
    (measurable_of_countable (fun n => (d n).val)).comp hf,fun y => (d _).property,?_⟩
  intro y hy
  obtain ⟨q,hq,hq'⟩ := simultaneous (a y) (fun _ => η) hy
  let U := {p : stdSimplex ℝ I | ∀ j, η-δ < ∑ i, p.val i * a y i j}
  have ho : IsOpen U := by
    unfold U
    rw [setOf_forall]
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt continuous_const (continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const))
  have hu : U.Nonempty := ⟨⟨q,hq⟩,fun j => (sub_lt_self _ hδ).trans_le (hq' j)⟩
  have hex : ∃ m, good y m := (denseRange_denseSeq _).exists_mem_open ho hu
  exact (Nat.find_spec (hp y)).resolve_right (not_not.mpr hex)

end FreeOrder.Upper
end
