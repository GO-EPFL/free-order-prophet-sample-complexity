import FreeOrder.FullInfo.FreeSplit
import FreeOrder.FullInfo.MiddlePanels

/-! Soundness of adaptive splits. The numerical witness supplies only
the axis and the boxes, while this proof preserves all reachable states. -/
noncomputable section
namespace FreeOrder.FullInfo.Packed
open Cert Cert.Large Cert.RealBridge Cert.Path Oracle Real
open Cert.Path.Profile

variable {p : Panel} {j : Kind} {b : Cube} {α σ J : ℝ} {s : Cert.Large.State ℝ}

theorem Certified.sound (h : Certified p j b) (ha : Params α)
    (hs : Admissible (model α) s) (hm : Mode j s) (hv : Alive (model α) j s σ)
    (hj : Saving (model α) s J) (hb : Within j b s) :
    Bounds p (model α) log s j σ J := by
  have hc := cacheSound ha.smooth large_cache_valid
  induction h with
  | leaf ht => exact exhaustive ha.smooth hc hs hm hv hj _ hb ht
  | @branch b trim d _ _ il ir =>
    have hw : Within j (beforeSplit j b trim) s := by
      cases trim
      · exact hb
      · simp only [beforeSplit,if_true,exactTable,region_eq]
        exact (regionSound ha.smooth hc hs hm hb).box
    exact (splitSound hw d).elim il ir

theorem adaptive_slab (ha : Params α) (hm : Mean α)
    (hv : p.valid = true) (hxy : xy p.a = true)
    (hc : ∀ j, Certified p j (start p j)) : SlabBound α p := by
  intro q hw hlo hhi
  have har : Arity p := fun t => aritySound p.a t hxy
  have hb (r : ℝ) (hr : 0 < r) (hr' : r ≤ 24) :
      q.raw α r (q.kind r) ≤ (q.big p r).bound (model α) (q.st r) (q.kind r) (q.l r) := by
    have hmode := q.mode hr.le
    rw [q.bigEq α p hmode.cap]
    have hw' := (q.reach α hr).large hw hr'
    have ht := (hc _).sound ha hw' hmode (q.alive ha hm hmode.cap hr) (q.Js ha hr)
      (startSound ha.smooth hw' hmode hv hlo hhi)
    exact (ht.pointwise (hw'.rank ha.smooth)).all (hw'.rank ha.smooth)
      (q.lp _ hr.le).le (q.lu _ hr.le).le
  obtain ⟨e,k,he⟩ := q.control_of_local_panel ha hm hw p (Panel.good hv) har hb
  exact q.controlled ha hm he

end FreeOrder.FullInfo.Packed
end
