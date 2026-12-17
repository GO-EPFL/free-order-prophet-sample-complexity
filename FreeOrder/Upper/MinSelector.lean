import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic.Linarith

/-! A measurable least minimizer on any nonempty compact real set. The
construction takes infima over countable dense families. No measurable
selection theorem or uniqueness of the minimum is assumed. -/
noncomputable section
open Set TopologicalSpace
open scoped Classical
namespace FreeOrder.Upper.Selector

def minimum (s : Set ℝ) (f : ℝ → ℝ) := sInf (f '' s)
def leftmost (s : Set ℝ) (f : ℝ → ℝ) :=
  sInf {x | x ∈ s ∧ f x = minimum s f}

variable {s : Set ℝ} {f : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]

theorem minimum_isLeast (hs : IsCompact s) (hne : s.Nonempty) (hc : ContinuousOn f s) :
    IsLeast (f '' s) (minimum s f) :=
  (hs.image_of_continuousOn hc).isLeast_sInf (hne.image _)

theorem leftmost_spec (hs : IsCompact s) (hne : s.Nonempty) (hc : ContinuousOn f s) :
    IsLeast {x | x ∈ s ∧ f x = minimum s f} (leftmost s f) := by
  have hf : IsClosed {x | x ∈ s ∧ f x = minimum s f} :=
    hs.isClosed.isClosed_eq hc continuousOn_const
  obtain ⟨x,hx,he⟩ := (minimum_isLeast hs hne hc).1
  exact (hs.of_isClosed_subset hf (fun _ h => h.1)).isLeast_sInf ⟨x,hx,he⟩

theorem minimum_countable (hs : IsCompact s) (hne : s.Nonempty) (hc : ContinuousOn f s)
    [Nonempty s] : minimum s f = ⨅ n : ℕ, f (denseSeq s n) := by
  have hlow (t : s) : minimum s f ≤ f t :=
    (minimum_isLeast hs hne hc).2 (mem_image_of_mem _ t.property)
  have hbd : BddBelow (range (fun n => f (denseSeq s n))) := by
    refine ⟨minimum s f,?_⟩
    rintro _ ⟨n,rfl⟩
    exact hlow _
  apply le_antisymm (le_ciInf fun _ => hlow _)
  obtain ⟨x,hx,he⟩ := (minimum_isLeast hs hne hc).1
  rw [← he]
  exact (denseRange_denseSeq s).induction_on
    (p := fun y => (⨅ n : ℕ, f (denseSeq s n)) ≤ f y) ⟨x,hx⟩
    (isClosed_le continuous_const hc.restrict) (fun n => ciInf_le hbd n)

variable {F : Ω → ℝ → ℝ}

theorem minimum_measurable (hs : IsCompact s) (hne : s.Nonempty)
    (hc : ∀ ω, ContinuousOn (F ω) s) (hm : ∀ x ∈ s, Measurable (fun ω => F ω x)) :
    Measurable (fun ω => minimum s (F ω)) := by
  haveI : Nonempty s := hne.to_subtype
  have he : (fun ω => minimum s (F ω)) = fun ω => ⨅ n : ℕ, F ω (denseSeq s n) :=
    funext fun ω => minimum_countable hs hne (hc ω)
  rw [he]
  exact Measurable.iInf (fun n => hm _ (denseSeq s n).property)

theorem leftmost_measurable (hs : IsCompact s) (hne : s.Nonempty)
    (hc : ∀ ω, ContinuousOn (F ω) s) (hm : ∀ x ∈ s, Measurable (fun ω => F ω x)) :
    Measurable (fun ω => leftmost s (F ω)) := by
  apply measurable_of_Iic
  intro a
  let u := s ∩ Iic a
  have hu : IsCompact u := hs.inter_right isClosed_Iic
  have hsub : u ⊆ s := inter_subset_left
  by_cases h : u.Nonempty
  · have he : (fun ω => leftmost s (F ω)) ⁻¹' Iic a =
        {ω | minimum u (F ω) = minimum s (F ω)} := by
      ext ω
      have hl := leftmost_spec hs hne (hc ω)
      have hmin := minimum_isLeast hu h ((hc ω).mono hsub)
      change leftmost s (F ω) ≤ a ↔ _
      constructor
      · intro hω
        have hmem : leftmost s (F ω) ∈ u := ⟨hl.1.1,hω⟩
        apply le_antisymm ((hmin.2 (mem_image_of_mem _ hmem)).trans_eq hl.1.2)
        exact (minimum_isLeast hs hne (hc ω)).2 (image_mono hsub hmin.1)
      · intro hω
        obtain ⟨x,hx,he⟩ := hmin.1
        exact le_trans (hl.2 (show x ∈ {x | x ∈ s ∧ F ω x = minimum s (F ω)}
          from ⟨hx.1,he.trans hω⟩)) hx.2
    rw [he]
    exact measurableSet_eq_fun (minimum_measurable hu h (fun ω => (hc ω).mono hsub)
      (fun x hx => hm x hx.1)) (minimum_measurable hs hne hc hm)
  · have he : (fun ω => leftmost s (F ω)) ⁻¹' Iic a = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun ω hω => h ⟨_,(leftmost_spec hs hne (hc ω)).1.1,hω⟩
    rw [he]
    exact MeasurableSet.empty

/-- On inputs with a zero in the compact interval, the returned measurable
point is exactly the smallest zero. On other inputs it minimizes the residual. -/
theorem first_zero (hs : IsCompact s) (hne : s.Nonempty)
    (hc : ∀ ω, ContinuousOn (F ω) s) (hm : ∀ x ∈ s, Measurable (fun ω => F ω x)) :
    ∃ r : Ω → ℝ, Measurable r ∧ ∀ ω, r ω ∈ s ∧
      ((∃ x ∈ s, F ω x = 0) → IsLeast {x | x ∈ s ∧ F ω x = 0} (r ω)) := by
  let G := fun ω x => |F ω x|
  have hg (ω : Ω) : ContinuousOn (G ω) s := (hc ω).abs
  refine ⟨fun ω => leftmost s (G ω),leftmost_measurable hs hne hg
    (fun x hx => continuous_abs.measurable.comp (hm x hx)),?_⟩
  intro ω
  have h := leftmost_spec hs hne (hg ω)
  refine ⟨h.1.1,?_⟩
  rintro ⟨x,hx,he⟩
  have hz : minimum s (G ω) = 0 := by
    apply le_antisymm
    · exact ((minimum_isLeast hs hne (hg ω)).2 (mem_image_of_mem _ hx)).trans_eq
        (show G ω x = 0 by simp [G,he])
    exact h.1.2 ▸ (show 0 ≤ G ω (leftmost s (G ω)) from abs_nonneg _)
  simpa only [hz,G,abs_eq_zero] using h

end FreeOrder.Upper.Selector
end
