import FreeOrder.Upper.BottomFar

/-! The empirical minimum is observable. It selects the calibration
and deployment rule before any online rewards are observed. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small
variable {n m q : ℕ} {A : Type} [MeasurableSpace A] {l t₀ : ℝ}
local notation "C" => Cert.IID.Scalar.fraction

namespace Experiment
variable (G : Set (Reservoir n m)) (hG : MeasurableSet G) (E F : Experiment n m q A)

def select : Experiment n m q A where
  score z := if z.1 ∈ G then E.score z else F.score z
  meas := E.meas.ite (hG.preimage measurable_fst) F.meas
  policy := {
    rank z := (if z.1.1 ∈ G then E else F).policy.rank z
    accept z := (if z.1.1 ∈ G then E else F).policy.accept z
    observable z := (if z.1.1 ∈ G then E else F).policy.observable z
    earlier i j := by
      have he := E.policy.earlier i j
      have hf := F.policy.earlier i j
      have hs : MeasurableSet {z : (Reservoir n m × ℝ) × Deployment n q A | z.1.1 ∈ G} :=
        hG.preimage (measurable_fst.comp measurable_fst)
      convert (hs.inter he).union (hs.compl.inter hf) using 1
      ext z
      by_cases hz : z.1.1 ∈ G <;> simp [hz]
    measurable i := by
      have he := E.policy.measurable i
      have hf := F.policy.measurable i
      have hs : MeasurableSet {z : Values n × ((Reservoir n m × ℝ) × Deployment n q A) | z.2.1.1 ∈ G} :=
        hG.preimage (measurable_fst.comp (measurable_fst.comp measurable_snd))
      convert (hs.inter he).union (hs.compl.inter hf) using 1
      ext z
      by_cases hz : z.2.1.1 ∈ G <;> simp [hz]
  }
  cap := fun z x i hi => (if z.1.1 ∈ G then E else F).cap z x i hi

lemma select_good (ν : Measure A) (P : Instance n) (η c K κ : ℝ) (y : Reservoir n m) :
    (select G hG E F).GoodPilot ν P C η c K κ y ↔
      (if y ∈ G then E else F).GoodPilot ν P C η c K κ y := by
  have hs : (select G hG E F).scoreLaw ν P y = (if y ∈ G then E else F).scoreLaw ν P y := by
    by_cases h : y ∈ G <;> simp [scoreLaw,select,h]
  have hv (i : Option (Fin n)) (s : ℝ) :
      (select G hG E F).value ν P i y s = (if y ∈ G then E else F).value ν P i y s := by
    unfold value
    congr 1
  unfold GoodPilot
  simp_rw [hs,hv]

end Experiment

def NearEstimate (l : ℝ) : Prop :=
  ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ q : ℕ, ∃ a κ K c η δ : ℝ, 0 < a ∧ 0 < κ ∧ κ ≤ 1 ∧
    0 < K ∧ 0 < c ∧ 0 < η ∧ 0 < δ ∧
    ∀ᶠ m : ℕ in Filter.atTop, ∀ n : ℕ, 1 ≤ n →
      ∃ (A : Type) (_ : MeasurableSpace A) (ν : Measure A) (_ : IsProbabilityMeasure ν)
          (_ : ∃ u, MeasurePreserving u ν Sample.uniformClock) (E : Experiment n m q A),
        ∀ P : Instance n, domain P m → P.totalFirstMoment ≤ 6 → (∀ i, means P i ≤ a) →
          ∀ᵐ y ∂P.reservoirLaw m, pilotError P y ≤ δ → Far.distance l y < t₀ →
            E.GoodPilot ν P C η c K κ y

theorem estimate_of_near (hl : Far.RateFloor l) (h : NearEstimate l) : LocalEstimate C := by
  obtain ⟨t₀,ht,q,a,κ,K,c,η,δ,ha,hκ,hκ₁,hK,hc,hη,hδ,hE⟩ := h
  obtain ⟨p,d,z,_,hd,hz,hfar⟩ := Far.far_estimate hl ht
  refine ⟨q,min a z,κ,K,c,η,min δ d,lt_min ha hz,hκ,hK,hc,hη,lt_min hδ hd,?_⟩
  filter_upwards [hE] with m hm
  intro n hn
  obtain ⟨A,inst,ν,hν,⟨u,hu⟩,E,hnear⟩ := hm n hn
  have hl' : l ≤ 1/4 := by linarith only [hl.2.1]
  let G := {y : Reservoir n m | Far.distance l y < t₀}
  have hG : MeasurableSet G := measurableSet_lt (Far.rate_meas hl.1 hl').2 measurable_const
  let F : Experiment n m q A := Far.experiment q hu.measurable hl.1 hl' p
  refine ⟨A,inst,ν,hν,Experiment.select G hG E F,?_⟩
  intro P hP ht' hs
  have hy : ∀ᵐ y ∂P.reservoirLaw m, ∀ i j, y i j ≤ 1 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (P.reservoir_coordinate m i j).quasiMeasurePreserving.ae (hP.1 i)
  filter_upwards [hy,hnear P hP ht' (fun i => (hs i).trans (min_le_left _ _))] with y hy' hnear'
  intro hD
  rw [Experiment.select_good]
  split
  · rename_i h
    exact hnear' (hD.trans (min_le_left _ _)) h
  rename_i h
  exact hfar ν hu η c K κ hK.le hκ₁ P hP ht' (fun i => (hs i).trans (min_le_right _ _))
    y hy' (hD.trans (min_le_right _ _)) (not_lt.mp h)

theorem rate_of_near (hl : Far.RateFloor l) (h : NearEstimate l) : FirstRate C :=
  first_rate ⟨by linarith only [Cert.IID.Scalar.fractionBounds.1],
    by linarith only [Cert.IID.Scalar.fractionBounds.2]⟩ (estimate_of_near hl h)

end FreeOrder.Upper.Small
end
