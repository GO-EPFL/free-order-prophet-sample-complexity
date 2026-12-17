import FreeOrder.FullInfo.LocalPanel

/-! A certificate can be reused on every contained interval. Validity
and arity are checked on the replacement itself. -/
noncomputable section
open Cert Cert.RealBridge Cert.Path Cert.Large Set Filter Real MeasureTheory intervalIntegral
open scoped Topology
namespace FreeOrder.FullInfo.Middle
open Cert.Path.Profile

theorem slab_from_replacement {α : ℝ} (ha : Params α) (h : Mean α) {f : Panel}
    (hf : f.valid = true) (hxy : xy f.a = true) (ok : ∀ j, CheckedPanel f j) : SlabBound α f := by
  intro p hw hlo hhi
  have hh : doneWith make f = true := by
    simp only [doneWith,checked,Bool.and_eq_true,Option.isNone_iff_eq_none]
    exact ⟨⟨⟨hf,ok .small⟩,ok .long⟩,ok .post⟩
  obtain ⟨hg,_,_,hs⟩ := panelSound ha.smooth (cacheSound ha.smooth large_cache_valid) hlo hhi hh
  have har : Arity f := fun t => aritySound f.a t (hxy)
  have hb (r : ℝ) (hr : 0 < r) (hr' : r ≤ 24) :
      p.raw α r (p.kind r) ≤ (p.big f r).bound (model α) (p.st r) (p.kind r) (p.l r) := by
    have hm := p.mode hr.le
    rw [p.bigEq α f hm.cap]
    have hw' := (p.reach α hr).large hw hr'
    exact ((hs _ _ _ _ rfl hw' hm (p.alive ha h hm.cap hr) (p.Js ha hr)).pointwise
      (hw'.rank ha.smooth)).all (hw'.rank ha.smooth) (p.lp _ hr.le).le (p.lu _ hr.le).le
  obtain ⟨e,k,he⟩ := p.control_of_local_panel ha h hw f hg har hb
  exact p.controlled ha h he


theorem subslab {α : ℝ} {f g : Panel} (hl : f.low ≤ g.low) (hu : g.high ≤ f.high)
    (h : SlabBound α f) : SlabBound α g := by
  intro p h₀ hlo hhi
  exact h p h₀ ((div_le_div_of_nonneg_right (Int.cast_le.mpr hl) (by norm_num)).trans hlo)
    (hhi.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hu) (by norm_num)))

theorem split_slab {α : ℝ} {f g h : Panel}
    (hl : f.low ≤ h.low) (hu : h.high ≤ g.high) (hm : g.low ≤ f.high)
    (h₁ : SlabBound α f) (h₂ : SlabBound α g) : SlabBound α h := by
  intro p h₀ hlo hhi
  rcases le_total p.a ((f.high : ℝ)/1000) with ha|ha
  · exact h₁ p h₀ ((div_le_div_of_nonneg_right (Int.cast_le.mpr hl) (by norm_num)).trans hlo) ha
  exact h₂ p h₀ ((div_le_div_of_nonneg_right (Int.cast_le.mpr hm) (by norm_num)).trans ha)
    (hhi.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr hu) (by norm_num)))


/-- A batch of weight intervals may share a single checked potential. -/
theorem cover_many {f : Panel} {gs : List Panel}
    (hf : f.valid = true) (hxy : xy f.a = true)
    (hcover : gs.all (fun g => decide (f.low ≤ g.low) && decide (g.high ≤ f.high)) = true)
    (hs : ∀ j, CheckedPanel f j) :
    ∀ g ∈ gs, SlabBound Cert.Scalar.root g := by
  have h := slab_from_replacement Cert.Scalar.calibrated Cert.Scalar.calibratedMean hf hxy hs
  intro g hg
  have hc := List.all_eq_true.mp hcover g hg
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  exact subslab hc.1 hc.2 h

/-- The list need only contain one covering replacement per original interval. -/
theorem load_of_cover {fs : List Panel}
    (hc : panels.all (fun g => fs.any (fun f =>
      decide (f.low ≤ g.low) && decide (g.high ≤ f.high))) = true)
    (hs : ∀ f ∈ fs, SlabBound Cert.Scalar.root f) :
    loadEstimate Cert.Scalar.root := by
  apply load_by_slabs
  intro g hg
  obtain ⟨f,hf,hfg⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc g hg)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hfg
  exact subslab hfg.1 hfg.2 (hs f hf)

end FreeOrder.FullInfo.Middle
end
