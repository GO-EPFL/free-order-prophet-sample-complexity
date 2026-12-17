import FreeOrder.Upper.ScoreLaw
import Mathlib.MeasureTheory.Order.Lattice

/-!
# One independent validation round

A round has one independent component per distribution, containing its
placement, clock and live observation. All components are compared at the
same independent checkpoint. Each contributes zero, a positive ratio or a
fixed sentinel above the working interval. Taking their maximum incorporates
both the empty-score and initial-cap conventions.
-/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Checkpoint

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

abbrev Round (Ω : Type*) (n : ℕ) := ℝ × (Fin n → Ω)

def law (τ : Measure ℝ) (P : Fin n → Measure Ω) : Measure (Round Ω n) :=
  τ.prod (Measure.pi P)

instance probability (τ : Measure ℝ) [IsProbabilityMeasure τ] (P : Fin n → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] : IsProbabilityMeasure (law τ P) := by
  unfold law
  infer_instance

def maximum (g : Fin n → ℝ × Ω → ℝ) (z : Round Ω n) : ℝ :=
  (Finset.univ : Finset (Option (Fin n))).sup' ⟨none,Finset.mem_univ _⟩
    (fun j ↦ j.elim 0 (fun i ↦ g i (z.1,z.2 i)))

theorem measurable_maximum (g : Fin n → ℝ × Ω → ℝ) (hg : ∀ i, Measurable (g i)) :
    Measurable (maximum g) := by
  have hm : Measurable ((Finset.univ : Finset (Option (Fin n))).sup'
      (by exact ⟨none, Finset.mem_univ _⟩)
      (fun j : Option (Fin n) ↦ fun z : Round Ω n ↦
        j.elim 0 (fun i ↦ g i (z.1,z.2 i)))) := by
    apply Finset.measurable_sup'
    intro j _
    cases j with
    | none => exact measurable_const
    | some i => exact (hg i).comp (measurable_fst.prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  convert hm using 1
  funext z
  exact (Finset.sup'_apply (C := fun _ : Round Ω n ↦ ℝ)
    (s := (Finset.univ : Finset (Option (Fin n)))) ⟨none,Finset.mem_univ _⟩
    (fun j : Option (Fin n) ↦ fun z : Round Ω n ↦
      j.elim 0 (fun i ↦ g i (z.1,z.2 i))) z).symm

omit [MeasurableSpace Ω] in
theorem maximum_le_iff (g : Fin n → ℝ × Ω → ℝ) (z : Round Ω n) {s : ℝ} (hs : 0 ≤ s) :
    maximum g z ≤ s ↔ ∀ i, g i (z.1,z.2 i) ≤ s := by
  constructor
  · intro h i
    exact (Finset.le_sup' (fun j : Option (Fin n) ↦
      j.elim 0 (fun l ↦ g l (z.1,z.2 l))) (Finset.mem_univ (some i))).trans h
  · intro h
    apply Finset.sup'_le
    intro j _
    cases j with
    | none => exact hs
    | some i => exact h i

omit [MeasurableSpace Ω] in
theorem maximum_attained (g : Fin n → ℝ × Ω → ℝ) (z : Round Ω n)
    {s : ℝ} (hs : 0 < s) (he : maximum g z = s) :
    ∃ i, g i (z.1,z.2 i) = s := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Option (Fin n)))) ⟨none,Finset.mem_univ _⟩
    (fun j ↦ j.elim 0 (fun i ↦ g i (z.1,z.2 i)))
  change maximum g z = _ at hj
  rw [he] at hj
  cases j with
  | none => exact False.elim (hs.ne hj.symm)
  | some i => exact ⟨i,hj.symm⟩

variable (τ : Measure ℝ) [IsProbabilityMeasure τ]
  (P : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]

/-- For each checkpoint, a label survives iff its individual score is at
most s. The measure of this event is a marginal probability. -/
def factor (P : Fin n → Measure Ω) (g : Fin n → ℝ × Ω → ℝ)
    (s : ℝ) (i : Fin n) (t : ℝ) : ℝ := (P i).real {x | g i (t,x) ≤ s}

theorem cdf_eq_integrated_survival (g : Fin n → ℝ × Ω → ℝ) (hg : ∀ i, Measurable (g i))
    {s : ℝ} (hs : 0 ≤ s) :
    ((law τ P).map (maximum g)).real (Iic s) =
      ∫ t, ∏ i, factor P g s i t ∂τ := by
  let E := maximum g ⁻¹' Iic s
  have hE : MeasurableSet E := (measurable_maximum g hg) measurableSet_Iic
  have hi : Integrable (E.indicator (1 : Round Ω n → ℝ)) (law τ P) :=
    (integrable_const (1 : ℝ)).indicator hE
  rw [map_measureReal_apply (measurable_maximum g hg) measurableSet_Iic,
    ← integral_indicator_one hE, law, integral_prod _ hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  let A : Fin n → Set Ω := fun i ↦ {x | g i (t,x) ≤ s}
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦
    measurableSet_le ((hg i).comp (measurable_const.prodMk measurable_id)) measurable_const
  have he : (fun x : Fin n → Ω ↦ E.indicator (1 : Round Ω n → ℝ) (t,x)) =
      (Set.univ.pi A).indicator 1 := by
    funext x
    have hmem : (t,x) ∈ E ↔ x ∈ Set.univ.pi A := by
      change maximum g (t,x) ≤ s ↔ _
      simp only [maximum_le_iff _ _ hs, Set.mem_univ_pi, A, Set.mem_setOf_eq]
    simp only [Set.indicator_apply, hmem, Pi.one_apply]
  change (∫ x, E.indicator (1 : Round Ω n → ℝ) (t,x) ∂Measure.pi P) = ∏ i, factor P g s i t
  rw [he, integral_indicator_one (MeasurableSet.univ_pi hA), Measure.real,
    Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- Local absence of atoms of the actual maximum score follows from the
independent assignment and the strict decrease of the threshold on the clock. -/
theorem maximum_atom_zero (g : Fin n → ℝ × Ω → ℝ) (hg : ∀ i, Measurable (g i))
    (x t : Fin n → Ω → ℝ) (ν ρ : Fin n → Measure ℝ)
    [∀ i, IsFiniteMeasure (ρ i)] [∀ i, NullSingletonClass (ρ i)]
    (hρ : ∀ i, ∀ᵐ u ∂ρ i, u ∈ Icc (0:ℝ) 1)
    (hpair : ∀ i, MeasurePreserving (fun ω ↦ (x i ω, t i ω)) (P i) ((ν i).prod (ρ i)))
    {v : ℝ → ℝ} (hv : Measurable v) (hmono : StrictAntiOn v (Icc (0:ℝ) 1))
    {s : ℝ} (hs : 0 < s)
    (hgatt : ∀ i w z, g i (w,z) = s → x i z / v (t i z) = s) :
    ((law τ P).map (maximum g)).real {s} = 0 := by
  apply score_atom_zero (law τ P) (maximum g) (measurable_maximum g hg)
    (fun i z ↦ x i (z.2 i)) (fun i z ↦ t i (z.2 i)) ν ρ hρ _ hv hmono hs
  · apply Filter.Eventually.of_forall
    intro z he
    obtain ⟨i,hi⟩ := maximum_attained g z hs he
    exact ⟨i,hgatt i _ _ hi⟩
  · intro i
    exact (hpair i).comp ((measurePreserving_eval P i).comp measurePreserving_snd)

end FreeOrder.Upper.Checkpoint
