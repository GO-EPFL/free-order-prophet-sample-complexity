import FreeOrder.Upper.BottomNearCDF

/-! The retained reward and the inspection time are independent. The
time distribution has two reserve atoms. Its restriction to the main
interval has no atoms and dominates a fixed multiple of Lebesgue measure. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Near.Sampler

variable {n m q : ℕ} {A S : Type} [MeasurableSpace A] [MeasurableSpace S]
  (D : Sampler n m q A S) (y : Reservoir n m) (P : Instance n)
  (ν : Fin n → Measure S) [∀ i, IsProbabilityMeasure (ν i)]

def mark (_i : Fin n) (z : Sim S) := retain (D.cut y) (z.1.2,z.2)
def instant (i : Fin n) (z : Sim S) := D.time y i z.1.1
def timeLaw (i : Fin n) := (ν i).map (D.time y i)

instance time_prob (i : Fin n) : IsProbabilityMeasure (D.timeLaw y ν i) :=
  Measure.isProbabilityMeasure_map (D.meas y i).aemeasurable

lemma pair (i : Fin n) :
    MeasurePreserving (fun z => (D.mark y i z,D.instant y i z))
      (simLaw P ν i) (((censored P (D.cut y)).law i).prod (D.timeLaw y ν i)) := by
  have h₁ := measurePreserving_prodAssoc (ν i) cutoffLaw (P.law i)
  have h₂ := Measure.measurePreserving_swap (μ:=ν i) (ν:=cutoffLaw.prod (P.law i))
  have h₃ : MeasurePreserving (retain (D.cut y)) (cutoffLaw.prod (P.law i))
      ((censored P (D.cut y)).law i) := ⟨measurable_retain _,rfl⟩
  have h₄ : MeasurePreserving (D.time y i) (ν i) (D.timeLaw y ν i) := ⟨D.meas y i,rfl⟩
  exact (h₃.prod h₄).comp (h₂.comp h₁)

variable (B : TimeLaw (D.time y) ν)
include B in
omit [∀ i, IsProbabilityMeasure (ν i)] in
lemma time_mass (i : Fin n) {G : Set ℝ} (hG : MeasurableSet G) (hg : G ⊆ Icc 0 1) :
    (D.timeLaw y ν i).real G = (1-B.r i)*(∫ t in G, B.ρ i t) := by
  have h₁ : (-1:ℝ) ∉ G := fun h => by linarith only [(hg h).1]
  have h₂ : (2:ℝ) ∉ G := fun h => by linarith only [(hg h).2]
  have ht := B.test i (G.indicator 1) (measurable_const.indicator hG)
    (fun x => by simp only [Set.indicator_apply,Pi.one_apply]; split
                 · exact ⟨zero_le_one,le_rfl⟩
                 · exact ⟨le_rfl,zero_le_one⟩)
  rw [indicator_of_notMem h₁,indicator_of_notMem h₂,mul_zero,mul_zero,add_zero,mul_zero,zero_add] at ht
  have hm : (D.timeLaw y ν i).real G = ∫ s, G.indicator (1 : ℝ → ℝ) (D.time y i s) ∂ν i := by
    rw [timeLaw,← integral_indicator_one hG,integral_map (f:=G.indicator (1 : ℝ → ℝ)) (D.meas y i).aemeasurable
      (measurable_const.indicator hG).aestronglyMeasurable]
  rw [hm,ht]
  congr 1
  have he : (fun t => G.indicator (1 : ℝ → ℝ) t*B.ρ i t) = G.indicator (B.ρ i) := by
    funext t
    simp only [Set.indicator_apply,Pi.one_apply]
    split <;> simp
  rw [he,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_indicator hG,Measure.restrict_restrict hG,inter_eq_left.mpr hg]

include B in
lemma time_atom (i : Fin n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : D.timeLaw y ν i {x} = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [D.time_mass y ν B i (measurableSet_singleton x) (singleton_subset_iff.mpr hx)]
  simp

include B in
omit [∀ i, IsProbabilityMeasure (ν i)] in
lemma density (i : Fin n) (hr : B.r i ≤ 1/2)
    (hρ : ∀ t ∈ Icc (0:ℝ) 1, 2/5 ≤ B.ρ i t) :
    ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ 1 → 1/5*(z-x) ≤ (D.timeLaw y ν i).real (Ioo x z) := by
  intro x z hx hxz hz
  have hs : Ioo x z ⊆ Icc (0:ℝ) 1 := fun _ h => ⟨hx.trans h.1.le,h.2.le.trans hz⟩
  have hi : IntegrableOn (B.ρ i) (Icc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (B.density i)
  have h := setIntegral_mono_on (integrable_const (2/5:ℝ)) (hi.mono_set hs) measurableSet_Ioo
    (fun t ht => hρ t (hs ht))
  rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hxz),smul_eq_mul] at h
  rw [D.time_mass y ν B i measurableSet_Ioo hs]
  refine (le_of_eq (by ring : (1:ℝ)/5*(z-x) = 1/2*((z-x)*(2/5)))).trans ?_
  exact mul_le_mul (by linarith only [hr]) h (mul_nonneg (sub_nonneg.mpr hxz) (by norm_num))
    (sub_nonneg.mpr (B.reserve i).2)

end FreeOrder.Upper.Small.Near.Sampler
end
