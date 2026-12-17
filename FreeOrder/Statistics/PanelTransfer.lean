import FreeOrder.Statistics.MiddleCover

/-! Use one polynomial on a consecutive group of weight intervals.
A caller may supply an independent analytic bound on the whole group,
or any combination of the three verified search roots. -/
namespace FreeOrder.FullInfo
open Cert Cert.Large

def regions (ps : List Panel) : List (Panel × Kind) :=
  ps.flatMap (fun f => [(f,.small),(f,.long),(f,.post)])

abbrev Covers (rs : List (Panel × Kind)) : Prop :=
  ∀ r ∈ rs, Resolved r

theorem covers_append {l r : List (Panel × Kind)} :
    Covers (l ++ r) ↔ Covers l ∧ Covers r := by
  constructor
  · exact fun h => ⟨fun x hx => h x (List.mem_append_left _ hx),
      fun x hx => h x (List.mem_append_right _ hx)⟩
  rintro ⟨h₁,h₂⟩ x hx
  exact (List.mem_append.mp hx).elim (h₁ x) (h₂ x)

theorem covers_cases {ps : List Panel} :
    Covers (regions ps) ↔ ∀ f ∈ ps, ∀ j, Resolved (f,j) := by
  constructor
  · intro h f hf j
    apply h
    apply List.mem_flatMap.mpr
    refine ⟨f,hf,?_⟩
    cases j <;> simp
  intro h x hx
  obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> exact h f hf _

theorem close_panel {f : Panel} (hv : f.valid = true) (ha : xy f.a = true)
    (hr : ∀ j, Resolved (f,j)) : SlabBound Cert.Scalar.root f := by
  by_cases h : SlabBound Cert.Scalar.root f
  · exact h
  exact Middle.slab_from_replacement Cert.Scalar.calibrated Cert.Scalar.calibratedMean
    hv ha fun j => (hr j).resolve_left h

theorem transfer_panel {ps qs : List Panel} {f : Panel}
    (hc : qs.all (fun g => decide (f.low ≤ g.low) && decide (g.high ≤ f.high)) = true)
    (hs : SlabBound Cert.Scalar.root f) (h : Covers (regions ps)) :
    Covers (regions (ps ++ qs)) := by
  apply covers_cases.mpr
  intro g hg j
  rcases List.mem_append.mp hg with hg|hg
  · exact covers_cases.mp h g hg j
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc g hg)
  exact Or.inl (Middle.subslab (of_decide_eq_true hl) (of_decide_eq_true hu) hs)

theorem transfer_except {ps qs : List Panel} {f : Panel} {js : List Kind}
    (hv : f.valid = true) (ha : xy f.a = true)
    (hc : qs.all (fun g => decide (f.low ≤ g.low) && decide (g.high ≤ f.high)) = true)
    (hclosed : ∀ j, j ∉ js → CheckedPanel f j)
    (h : Covers (regions ps ++ js.map (fun j => (f,j)))) :
    Covers (regions (ps ++ qs)) := by
  obtain ⟨hl,hr⟩ := covers_append.mp h
  refine transfer_panel hc (close_panel hv ha ?_) hl
  intro j
  by_cases hj : j ∈ js
  · exact hr _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
  exact Or.inr (hclosed j hj)

end FreeOrder.FullInfo
