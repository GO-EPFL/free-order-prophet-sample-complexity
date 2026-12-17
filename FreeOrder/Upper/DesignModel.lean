import FreeOrder.Upper.DesignCost

/-! Direct consequences of the chosen parameters for a time law with
the trained density and the reserve probabilities. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock.Design
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main TimeLaw
local notation "C₀" => Cert.IID.Scalar.fraction
variable {l a b θ : ℝ} (D : Design l)
variable {n k : ℕ} {S : Type} [MeasurableSpace S]
    {T : Fin n → S → ℝ} {ν : Fin n → Measure S}
    (B : TimeLaw T ν) (P : Instance n) (y : Reservoir n k)

def amplitude (i : Fin n) := D.ζ*amplification D.m (moment P i)

theorem model_bounds (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (ha : 0 ≤ a) (hb : b ∈ Icc l (1/4))
    (hroot : a = D.A*objective (empiricalTail y a) b) (hobj : objective (empiricalTail y a) b ≤ D.τ)
    (hM : poissonValue (pilotTail y) ≤ 1/100)
    (hD : pilotError P y ≤ D.τ) (hθ : |θ-1| ≤ D.τ) (hδ : θ ≤ 1+D.δ)
    (hpilot : ∀ u ∈ Icc (0:ℝ) 1, |threshold (empiricalTail y a) b u -
      threshold (censored P a).tailCount b u| ≤ 3*pilotError P y*u)
    (hr : ∀ i, B.r i = reserveChance P i a D.x D.p D.q)
    (hρ : ∀ i, B.ρ i = meanDensity P i D.m D.η a D.ζ (empiricalPath y a b (1+D.δ))) :
    InspectionBounds B P y a b l θ D.δ D.η D.K (D.amplitude P) := by
  have hcut := D.cutoff_size (hb.1.trans (hb.2.trans (by norm_num))) hroot hobj
  have hm : θ ∈ Icc (1/2) (1+D.δ) :=
    ⟨by linarith only [(abs_le.mp hθ).1,D.limits.small],hδ⟩
  exact B.trained_bounds hP D.limits ha hcut.2.2 D.hl hb (Ioc_subset_Icc_self D.hδ)
    (Ioc_subset_Icc_self D.hη) hm hθ D.hp.1.le D.hp.2 D.x_pos.le D.hqK D.hK
    D.hζ hM hD hpilot hr hρ

theorem margin (hμ : ∀ i, moment P i ≤ D.τ) (i : Fin n) (z : State)
    (hz : z ∈ admissible l D.x) :
    D.κ ≤ elevatedScore D.η D.x D.p D.q D.e (K₂ l) (D.amplitude P i) D.δ z :=
  D.score _ ⟨integral_nonneg_of_ae (P.nonnegative i),hμ i⟩ _ hz

variable [∀ i, IsProbabilityMeasure (ν i)]

theorem guarantees (H : InspectionBounds B P y a b l θ D.δ D.η D.K (D.amplitude P))
    (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hT : ∀ i, Measurable (T i))
    (hM : P.totalFirstMoment ≤ 6)
    (hτ : B.τ = terminalSplit D.ξ)
    (hr : ∀ i, B.r i = reserveChance P i a D.x D.p D.q)
    (ha : 0 < a) (hroot : a = D.A*objective (empiricalTail y a) b)
    (hd : tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y)
    (hobj : objective (empiricalTail y a) b ≤ D.τ)
    (hpilot : pilotError P y ≤ D.τ) (hθ : |θ-1| ≤ D.τ) (hμ : ∀ i, moment P i ≤ D.τ) :
    let L := B.run P hP hT a H.meas
    (terminalCoefficient-D.e)*(∑ i, reserveChance P i a D.x D.p D.q * moment P i) ≤ L.terminal ∧
    ∀ i, B.r i*C₀ + (1-B.r i)*(∫ t in (0:ℝ)..1, alive L.c L.d t) ≤
      (placement T hT a (inspectionPath y a b θ) H.meas).schedule.plan.reachProbability P
        (Measure.pi (draw ν)) i := by
  have hh := H.uniform hP hT D.limits hM D.positive_K.le D.hp.1.le D.hp.2 D.hx D.hA D.hξ
    hτ D.split hr ha hroot hd hobj hpilot hθ hμ
  refine ⟨?_,hh.2⟩
  have h := hh.1
  simp_rw [hr] at h
  exact h

end FreeOrder.Upper.Clock.Design
end
