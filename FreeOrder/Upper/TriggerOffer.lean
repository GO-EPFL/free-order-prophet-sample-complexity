import FreeOrder.Upper.Trigger
import FreeOrder.Upper.RaisedTilt
import FreeOrder.Upper.ClockReserve

/-! The acceptance profile used in the adjustment can be estimated
without a size-biased division. The conditional first-trigger weights
have a finite polynomial expression in the training observations. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Pooling
open scoped Classical
namespace FreeOrder.Upper.Clock
variable {n m : ℕ} (P : Instance n) (i : Fin n) {a x : ℝ}

def offer (a : ℝ) (z : ℝ × ℝ) := min 1 (max 0 (retain a z))
def chance (z : ℝ × ℝ) := min 1 (max 0 z.2)

lemma offer_meas (a : ℝ) : Measurable (offer a) :=
  measurable_const.min (measurable_const.max (measurable_retain a))

lemma chance_meas : Measurable chance := measurable_const.min (measurable_const.max measurable_snd)

lemma chance_unit (z : ℝ × ℝ) : chance z ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma offer_bounds (a : ℝ) (z : ℝ × ℝ) : offer a z ∈ Icc 0 (chance z) := by
  refine ⟨le_min zero_le_one (le_max_left _ _),min_le_min le_rfl ?_⟩
  unfold retain
  split
  · exact le_rfl
  · simp

def marks (P : Instance n) (i : Fin n) := cutoffLaw.prod (P.law i)
instance marks_prob : IsProbabilityMeasure (marks P i) := by unfold marks; infer_instance

lemma offer_law (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (a : ℝ) :
    MeasurePreserving (offer a) (marks P i) ((censored P a).law i) := by
  have he : offer a =ᵐ[marks P i] retain a := by
    have h₀ : ∀ᵐ z ∂marks P i, 0 ≤ z.2 :=
      measurePreserving_snd.quasiMeasurePreserving.ae (P.nonnegative i)
    have h₁ : ∀ᵐ z ∂marks P i, z.2 ≤ 1 :=
      measurePreserving_snd.quasiMeasurePreserving.ae (hP i)
    filter_upwards [h₀,h₁] with z hz hz'
    simp only [offer,retain]
    split
    · rw [max_eq_right hz,min_eq_right hz']
    · simp
  exact ⟨offer_meas a,Measure.map_congr he⟩

lemma chance_mean (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) :
    (∫ z, chance z ∂marks P i) = moment P i := by
  have he : chance =ᵐ[marks P i] Prod.snd := by
    have h₀ : ∀ᵐ z ∂marks P i, 0 ≤ z.2 :=
      measurePreserving_snd.quasiMeasurePreserving.ae (P.nonnegative i)
    have h₁ : ∀ᵐ z ∂marks P i, z.2 ≤ 1 :=
      measurePreserving_snd.quasiMeasurePreserving.ae (hP i)
    filter_upwards [h₀,h₁] with z hz hz'
    exact (congrArg (min 1) (max_eq_right hz)).trans (min_eq_right hz')
  rw [integral_congr_ae he,marks]
  exact (integral_fun_snd (μ:=cutoffLaw) (ν:=P.law i) (fun z => z)).trans (by
    rw [probReal_univ,one_smul]; rfl)

def sampleExcess (a x : ℝ) (z : ℝ × ℝ) := max (offer a z - x) 0
def sampleGain (a x : ℝ) (y : Fin m → ℝ × ℝ) := trigger chance (sampleExcess a x) y

lemma sample_bounds (a : ℝ) (hx : 0 ≤ x) (z : ℝ × ℝ) :
    sampleExcess a x z ∈ Icc 0 (chance z) :=
  ⟨le_max_right _ _,max_le ((sub_le_self _ hx).trans (offer_bounds a z).2) (chance_unit z).1⟩

lemma sample_unit (a : ℝ) (hx : 0 ≤ x) (y : Fin m → ℝ × ℝ) :
    sampleGain a x y ∈ Icc (0:ℝ) 1 :=
  trigger_unit (fun j => chance_unit (y j)) (fun j => sample_bounds a hx (y j))

theorem sample_mean (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (a : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    (∫ y, sampleGain a x y ∂Measure.pi (fun _ : Fin m => marks P i)) =
      amplification m (moment P i) * excess (censored P a) i x := by
  have hf : Measurable (sampleExcess a x) :=
    ((offer_meas a).sub measurable_const).max measurable_const
  have hm := offer_law P i hP a
  have he := integral_map (μ:=marks P i) hm.measurable.aemeasurable
    ((measurable_id.sub (measurable_const (a:=x))).max (measurable_const (a:=(0:ℝ)))).aestronglyMeasurable
  rw [hm.map_eq] at he
  unfold sampleGain
  rw [trigger_average _ chance_meas hf (Filter.Eventually.of_forall chance_unit)
    (Filter.Eventually.of_forall (sample_bounds a hx)),chance_mean P i hP]
  exact congrArg (_ * ·) he.symm

theorem amp_at_zero (m : ℕ) : amplification m 0 = m := by
  simp [amplification]

theorem amp_continuous (m : ℕ) : Continuous (amplification m) := by
  unfold amplification
  fun_prop

end FreeOrder.Upper.Clock
end
