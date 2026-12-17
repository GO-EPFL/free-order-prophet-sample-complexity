import FreeOrder.Upper.DesignModel
import FreeOrder.Upper.BottomCombine

/-! A single neighborhood controls the CDF integral, the three paths
used in the payoff calculation and the realized survival. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Clock.Design
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main TimeLaw
variable {l ε τ : ℝ} (D : Design l)

private lemma choose_window (hε : 0 < ε) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ τ ∈ Ioc (0:ℝ) D.τ, τ ≤ ε ∧ 7*τ ≤ r ∧ 7*τ ≤ s ∧
      16*τ ≤ ε ∧ inspectionCost l D.K*τ ≤ ε/2 := by
  have hl := D.hl
  have hK := D.positive_K
  have hc : 0 < inspectionCost l D.K := by unfold inspectionCost productError intensityError; positivity
  let u := min (r/7) (s/7)
  let v := min (ε/16) (ε/2/inspectionCost l D.K)
  let t := min D.τ (min u v)
  have h₁ : t ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : t ≤ v := (min_le_right _ _).trans (min_le_right _ _)
  have h₃ : t ≤ ε/16 := h₂.trans (min_le_left _ _)
  have h₄ : t ≤ r/7 := h₁.trans (min_le_left _ _)
  have h₅ : t ≤ s/7 := h₁.trans (min_le_right _ _)
  have ht := D.hτ
  refine ⟨t,⟨by unfold t u v; positivity,min_le_left _ _⟩,
    by linarith only [h₃,hε],by linarith only [h₄],by linarith only [h₅],by linarith only [h₃],?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp (h₂.trans (min_le_right _ _))

private lemma scale_paths {f v r θ δ : ℝ}
    (hε : 0 < ε) (hτ : 16*τ ≤ ε)
    (hv : |v-r| ≤ ε/4) (hf : |f-v| ≤ 3*τ) (hu : |f| ≤ 8)
    (hθ : |θ-1| ≤ τ) (hδ : δ ∈ Icc (0:ℝ) 1) :
    |θ*f-r| ≤ ε ∧ |(1+δ)*f-(1+δ)*r| ≤ ε := by
  have h := (abs_sub_le f v r).trans (add_le_add hf hv)
  constructor
  · have hh := (abs_sub_le (θ*f) f r)
    rw [← sub_one_mul,abs_mul] at hh
    exact hh.trans ((add_le_add (mul_le_mul hθ hu (abs_nonneg _) ((abs_nonneg _).trans hθ)) h).trans
      (by linarith only [hτ,hε]))
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul (show |1+δ| ≤ 2 by
    rw [abs_of_nonneg (add_nonneg zero_le_one hδ.1)]; linarith only [hδ.2])
    h (abs_nonneg _) (by norm_num)).trans (by linarith only [hτ,hε])

theorem reward_window (hε : 0 < ε) :
    ∃ τ ∈ Ioc (0:ℝ) D.τ, τ ≤ ε ∧
    ∀ {n m : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ} {ν : Fin n → Measure S}
      [∀ i, IsProbabilityMeasure (ν i)] (B : TimeLaw T ν) (P : Instance n) (y : Reservoir n m)
      {a b θ : ℝ} (hP : Bottom.domain P m) (hT : ∀ i, Measurable (T i))
      (H : InspectionBounds B P y a b l θ D.δ D.η D.K (D.amplitude P)),
      P.totalFirstMoment ≤ 6 → (∀ i, moment P i ≤ τ) →
      pilotError P y ≤ τ → |θ-1| ≤ τ → objective (empiricalTail y a) b ≤ τ →
      tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y →
      let L := B.run P hP.1 hT a H.meas
      let Y := censored P a
      (∫ x in Ioc (0:ℝ) 1, |poissonCDF Y x-refCDF b x|) ≤ D.κ/8*D.x^2 ∧
      ∀ t ∈ Icc D.η 1,
        |threshold Y.tailCount b t-referencePath b t| ≤ ε ∧
        |empiricalPath y a b θ t-referencePath b t| ≤ ε ∧
        |empiricalPath y a b (1+D.δ) t-referencePath ((1+D.δ)*b) t| ≤ ε ∧
        |alive L.c L.d (1-t)-referenceSurvival t| ≤ ε := by
  have hx := D.x_pos
  have hκ := D.hκ.1
  obtain ⟨r,hr,hcdf⟩ := cdf_near_equality D.hl (by norm_num : (0:ℝ) < 8)
    (show 0 < D.κ/8*D.x^2 by positivity)
  obtain ⟨s,hs,hpath⟩ := near_equality D.hl (by norm_num : (0:ℝ) < 8)
    (show 0 < ε/4 by positivity) ⟨D.hη.1,D.prefix_mem.2.le⟩
  obtain ⟨τ,hτ,hτε,h₁,h₂,h₃,h₄⟩ := D.choose_window hε hr hs
  refine ⟨τ,hτ,hτε,?_⟩
  intro n m S _ T ν _ B P y a b θ hP hT H hM hμ hpilot hθ hobj hd L Y
  have hY := censored_bounded P a hP.1
  have hi := tail_supported Y hY
  have hn := Y.tailCount_nonnegative
  have hm := Y.tailCount_antitone.measurable
  have hz (x : ℝ) (hx : 1 < x) := tail_vanishes Y hY hx.le
  obtain ⟨hv,_,hzero,htime,hder⟩ := threshold_flow hi hn H.positive
  obtain ⟨hB,hB'⟩ := empirical_mass_bound P y hP.1 hM H.hb.2 hd
    (hpilot.trans (hτ.2.trans D.limits.small))
  have hu := objective_small P y hP.1 H.positive hd hpilot hobj
  refine ⟨hcdf _ _ b hi hn hm hz H.hb.1 hv hzero hder htime hB' (hu.trans h₁),?_⟩
  obtain ⟨hc,hq⟩ := hpath _ _ b hi hn hm hz H.hb.1 hv hzero hder htime hB' (hu.trans h₂)
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨D.hη.1.le.trans ht.1,ht.2⟩
  have hc' := hc t ht'
  rw [← reference_coordinate b ht'] at hc'
  have hpil := (H.pilot t ht').trans ((mul_le_of_le_one_right
    (show 0 ≤ 3*pilotError P y from mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _))
    ht.2).trans (mul_le_mul_of_nonneg_left hpilot (by norm_num)))
  have hN := empirical_integrable y a
  have hnn := empirical_nonneg y a
  obtain ⟨hv',_,hzero',_,hder'⟩ := threshold_flow hN hnn H.positive
  have htime' := path_time_bounds hN hnn hB hv' hzero' hder' ht'.1
  have hh : |threshold (empiricalTail y a) b t| ≤ 8 := by
    rw [abs_of_nonneg ((mul_nonneg H.positive.le ht'.1).trans htime'.1)]
    exact htime'.2.trans (mul_le_of_le_one_right (by norm_num) ht.2)
  obtain ⟨hθ',hδ'⟩ := scale_paths hε h₃ hc' hpil hh hθ H.elevation
  have he : referencePath ((1+D.δ)*b) t = (1+D.δ)*referencePath b t := by
    rw [reference_coordinate _ ht',reference_coordinate _ ht',mul_assoc]
  rw [he]
  refine ⟨hc'.trans (by linarith only [hε]),hθ',hδ',?_⟩
  have hab : |θ| ≤ 2 := abs_le.mpr ⟨by linarith only [H.mult.1],
    by linarith only [H.mult.2,H.elevation.2]⟩
  have hcost := (inspection_costs P y hP.1 hM D.hl H.hb.1 D.positive_K.le hab
    hpilot hθ hμ).2.1.trans h₄
  exact (abs_sub_le _ (flowSurvival Y.tailCount (threshold Y.tailCount b) t) _).trans
    ((add_le_add ((H.survival_bound hP.1 hT D.positive_K.le ht').trans hcost)
      (hq t ht).1).trans (by linarith only [hε]))

end FreeOrder.Upper.Clock.Design
end
