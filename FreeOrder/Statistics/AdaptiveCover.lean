import FreeOrder.Statistics.AdaptivePanel
import FreeOrder.Statistics.TenthSlab

/-! The ten remaining intervals may use an arbitrary collection of
replacement panels, each with its own subdivision tree. -/
namespace FreeOrder.FullInfo
open Cert Cert.Large Packed

def Checks (f : Panel) : Prop :=
  f.valid = true ∧ xy f.a = true ∧ ∀ j, Certified f j (start f j)

theorem Checks.bound {f : Panel} (h : Checks f) :
    SlabBound Cert.Scalar.root f :=
  adaptive_slab Cert.Scalar.calibrated Cert.Scalar.calibratedMean h.1 h.2.1 h.2.2

theorem close_first_ten {fs : List Panel}
    (hcover : firstTen.all (fun g => fs.any (fun f =>
      decide (f.low ≤ g.low) && decide (g.high ≤ f.high))) = true)
    (h : ∀ f ∈ fs, Checks f) : Covers remaining30 := by
  apply covers_cases.mpr
  intro g hg j
  obtain ⟨f,hf,hfg⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcover g hg)
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp hfg
  exact Or.inl (Middle.subslab (of_decide_eq_true hl) (of_decide_eq_true hu) (h f hf).bound)

end FreeOrder.FullInfo

open FreeOrder.Model FreeOrder.Statistics FreeOrder.FullInfo FreeOrder.Upper.Bottom
namespace FreeOrder

theorem sample_bounds_of_cover {fs : List Cert.Panel}
    (hcover : firstTen.all (fun g => fs.any (fun f =>
      decide (f.low ≤ g.low) && decide (g.high ≤ f.high))) = true)
    (h : ∀ f ∈ fs, Checks f) :
    optimalCompetitiveRatio = Cert.IID.Scalar.fraction ∧
    (∃ c K ε₀ : ℝ, ∃ n₀ : ℕ, 0 < c ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ n ≥ n₀, ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
        sampleComplexityAt ε n < ⊤ ∧
        c * horizonScale ε n ≤ ((sampleComplexityAt ε n).toNat : ℝ) ∧
        ((sampleComplexityAt ε n).toNat : ℝ) ≤ K * horizonScale ε n) ∧
    (∃ c K ε₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        sampleComplexity ε < ⊤ ∧
        c / ε ≤ ((sampleComplexity ε).toNat : ℝ) ∧
        ((sampleComplexity ε).toNat : ℝ) ≤ K / ε) :=
  sample_bounds_of_30 (close_first_ten hcover h)

end FreeOrder
