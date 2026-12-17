import FreeOrder.Upper.ClockReserve
import FreeOrder.Upper.ClockSampler

/-! Independent implementation of the reserve and terminal split. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Ranks FreeOrder.Upper.Pooling
open scoped Classical
namespace FreeOrder.Upper.Clock

variable {Y : Type} [MeasurableSpace Y]
def splitTime (τ u : ℝ) := if u ≤ τ then (2:ℝ) else -1
lemma split_meas (τ : ℝ) : Measurable (splitTime τ) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

def reservedTime (a x p q τ : ℝ) (y : Y → ℝ) :=
  chooseTime (fun z : (ℝ × ℝ) × ℝ => bias a x p q z.1)
    (fun z => splitTime τ z.2) y

theorem reserved_meas (a x p q τ : ℝ) {y : Y → ℝ} (hy : Measurable y) :
    Measurable (reservedTime a x p q τ y) :=
  measurable_chooseTime ((measurable_bias _ _ _ _).comp measurable_fst)
    ((split_meas τ).comp measurable_snd) hy

variable {n : ℕ} (P : Instance n) (i : Fin n) {a x p q τ : ℝ}

def timeDraw (ν : Measure Y) :=
  ((cutoffLaw.prod (P.law i)).prod Sample.uniformClock).prod (Sample.uniformClock.prod ν)

instance timeDraw_prob (ν : Measure Y) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (timeDraw P i ν) := by unfold timeDraw; infer_instance

theorem reserved_average (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1)
    (ha : 0 ≤ a) (hax : 2*a ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q*x ≤ 1) (hτ : τ ∈ Icc (0:ℝ) 1)
    (ν : Measure Y) [IsProbabilityMeasure ν] {y : Y → ℝ} (hy : Measurable y)
    {g : ℝ → ℝ} (hg : Measurable g) (hgu : ∀ t, g t ∈ Icc (0:ℝ) 1) :
    (∫ z, g (reservedTime a x p q τ y z) ∂timeDraw P i ν) =
      reserveChance P i a x p q*((1-τ)*g (-1)+τ*g 2) +
        (1-reserveChance P i a x p q)*(∫ s, g (y s) ∂ν) := by
  have hh := bias_average P i hP a (show 0 ≤ x by linarith only [ha,hax]) p q
  have he : (∫ z, bias a x p q z.1 ∂(cutoffLaw.prod (P.law i)).prod Sample.uniformClock) =
      reserveChance P i a x p q := by
    rw [integral_fun_fst,probReal_univ,one_smul,hh]
  have hu : ∀ᵐ z ∂(cutoffLaw.prod (P.law i)).prod Sample.uniformClock,
      bias a x p q z.1 ∈ Icc (0:ℝ) 1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae (bias_range P i ha hax hp hpq hq)
  have hsplit : (∫ u, g (splitTime τ u) ∂Sample.uniformClock) =
      (1-τ)*g (-1)+τ*g 2 := by
    simp only [splitTime,apply_ite g]
    rw [coin_average hτ,add_comm]
  have hm := independent_mix _ ν ((measurable_bias a x p q).comp measurable_fst)
    ((split_meas τ).comp measurable_snd) hy hu _ he hg hgu
  change (∫ z, g (chooseTime (fun z : (ℝ × ℝ) × ℝ => bias a x p q z.1)
    (fun z => splitTime τ z.2) y z) ∂timeDraw P i ν) = _
  have hmul : (∫ z, bias a x p q z.1 * g (splitTime τ z.2)
      ∂(cutoffLaw.prod (P.law i)).prod Sample.uniformClock) =
      reserveChance P i a x p q*((1-τ)*g (-1)+τ*g 2) := by
    rw [integral_prod_mul (bias a x p q) (fun z => g (splitTime τ z)),hh,hsplit]
  exact hm.trans (congrArg (· + (1-reserveChance P i a x p q)*(∫ s, g (y s) ∂ν)) hmul)

theorem reserve_unit (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1)
    (ha : 0 ≤ a) (hax : 2*a ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q*x ≤ 1) : reserveChance P i a x p q ∈ Icc (0:ℝ) 1 := by
  rw [← bias_average P i hP a (by linarith only [ha,hax] : 0 ≤ x) p q]
  have h := bias_range P i ha hax hp hpq hq
  exact ⟨integral_nonneg_of_ae (h.mono fun _ z => z.1),
    (integral_mono_of_nonneg (h.mono fun _ z => z.1) (integrable_const (1:ℝ))
      (h.mono fun _ z => z.2)).trans (by simp)⟩

def timeModel (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1)
    (ha : 0 ≤ a) (hax : 2*a ≤ x) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q*x ≤ 1) (hτ : τ ∈ Icc (0:ℝ) 1)
    (ν : Fin n → Measure Y) [∀ j, IsProbabilityMeasure (ν j)]
    (y : Fin n → Y → ℝ) (hy : ∀ j, Measurable (y j))
    (ρ : Fin n → ℝ → ℝ) (hρ : ∀ j, IntervalIntegrable (ρ j) volume 0 1)
    (havg : ∀ j (g : ℝ → ℝ), Measurable g → (∀ t, g t ∈ Icc (0:ℝ) 1) →
        (∫ s, g (y j s) ∂ν j) = ∫ t in (0:ℝ)..1, g t * ρ j t) :
    TimeLaw (fun j => reservedTime a x p q τ (y j)) (fun j => timeDraw P j (ν j)) where
  τ := τ
  r j := reserveChance P j a x p q
  ρ := ρ
  split := hτ
  reserve j := reserve_unit P j hP ha hax hp hpq hq
  density := hρ
  test j g hg hu := by
    rw [reserved_average P j hP ha hax hp hpq hq hτ _ (hy j) hg hu,havg j g hg hu]

end FreeOrder.Upper.Clock
end
