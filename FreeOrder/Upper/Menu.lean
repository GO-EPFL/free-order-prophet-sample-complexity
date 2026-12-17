import FreeOrder.Statistics.Padding
import FreeOrder.Upper.HeavyScore
import FreeOrder.FullInfo.Purification
import FreeOrder.Upper.RandomMix

/-! Randomize a finite menu after training. A single uniform draw,
independent of the training data and of the online product, is enough. -/
open FreeOrder.Model FreeOrder.FullInfo MeasureTheory Set
open scoped Classical
noncomputable section
namespace FreeOrder.Upper
variable {n m : ℕ} {Y : Type} [MeasurableSpace Y]

def choosePlan (p : Fin m → Plan n Y) (s : Y → Fin m) (hs : Measurable s) : Plan n Y where
  rank y := (p (s y)).rank y
  earlier i j := by
    have he : {y | (p (s y)).rank y i < (p (s y)).rank y j} =
        ⋃ l, (s ⁻¹' {l}) ∩ {y | (p l).rank y i < (p l).rank y j} := by
      ext y; simp
    rw [he]
    exact MeasurableSet.iUnion fun l => ((measurableSet_singleton _).preimage hs).inter
      ((p l).earlier i j)
  accept y := (p (s y)).accept y
  observable y := (p (s y)).observable y
  measurable i := by
    have he : {z : Values n × Y | (p (s z.2)).accept z.2 z.1 i} =
        ⋃ l, ((s ∘ Prod.snd) ⁻¹' {l}) ∩ {z : Values n × Y | (p l).accept z.2 z.1 i} := by
      ext z; simp
    rw [he]
    exact MeasurableSet.iUnion fun l =>
      ((measurableSet_singleton _).preimage (hs.comp measurable_snd)).inter ((p l).measurable i)

def menuPlan (p : Fin m → Plan n Y) (s : Y × ℝ → Fin m) (hs : Measurable s) :
    Plan n (Y × ℝ) := choosePlan (fun i => (p i).changeSeed Prod.fst measurable_fst) s hs

theorem menu_freeze (p : Fin m → Plan n Y) (s : Y × ℝ → Fin m) (hs : Measurable s)
    (y : Y) (u : ℝ) :
    freeze (menuPlan p s hs) (y,u) = freeze (p (s (y,u))) y := by
  rfl

theorem menu_compatible (p : Fin m → Plan n Y) (s : Y × ℝ → Fin m) (hs : Measurable s)
    (hc : ∀ i y, compatible (freeze (p i) y)) (z : Y × ℝ) :
    compatible (freeze (menuPlan p s hs) z) := hc _ _

theorem learn_menu [NeZero m] {J : Type*} [Fintype J]
    (p : Fin m → Plan n Y) (hc : ∀ i y, compatible (freeze (p i) y))
    (a : Y → Plan n Unit → J → ℝ)
    (hm : ∀ i j, Measurable (fun y => a y (freeze (p i) y) j))
    (η : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ π : Plan n (Y × ℝ), (∀ z, compatible (freeze π z)) ∧
      ∀ y, (∀ w : J → ℝ, (∀ j, 0 ≤ w j) →
        ∃ i, (∑ j, w j*η) ≤ ∑ j, w j*a y (freeze (p i) y) j) →
        ∀ j, η-δ < ∫ u, a y (freeze π (y,u)) j ∂Ranks.Sample.uniformClock := by
  obtain ⟨s,hs,h⟩ := Ranks.learn_mixture (fun y i => a y (freeze (p i) y)) hm η hδ
  exact ⟨menuPlan p s hs,menu_compatible p s hs hc,h⟩

end FreeOrder.Upper
end
