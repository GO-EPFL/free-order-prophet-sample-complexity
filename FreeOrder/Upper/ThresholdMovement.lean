import FreeOrder.Upper.CheckpointCalibration
import Mathlib.Topology.Order.IntermediateValue

/-!
# A uniform lower bound on marginal CDF increments

Suppose a main inspection time has probability at least r times the
length of every open subinterval of the unit interval. For a mark x in
a fixed positive band, two multipliers a < b disagree for an interval
of length at least x (b-a)/(4B), where B bounds the threshold speed from
above. All those disagreements precede each checkpoint in a fixed late
window. Integration gives the hypothesis needed by calibrated_duration.
-/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Checkpoint

variable {B l u a b r w : ℝ} {v : ℝ → ℝ}

/-- Location and width of the crossing interval for a single mark. -/
theorem crossing_interval (hv : ContinuousOn v (Icc (0:ℝ) 1))
    (hm : StrictAntiOn v (Icc (0:ℝ) 1))
    (hb : 0 < B) (h0 : 2*u ≤ v 0) (h1 : v 1 = 0)
    (hspeed : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, t ≤ s → v t - v s ≤ B*(s-t))
    (hl : 0 < l) (ha : 1/2 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2)
    {x : ℝ} (hx : x ∈ Icc l u) :
    ∃ t s : ℝ, 0 ≤ t ∧ t ≤ s ∧ s ≤ 1-l/(2*B) ∧
      l/(4*B)*(b-a) ≤ s-t ∧
      ∀ y ∈ Ioo t s, a*v y < x ∧ x < b*v y := by
  have hx0 := hl.trans_le hx.1
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans_le hab
  have hxa : x/a ≤ v 0 := by
    rw [div_le_iff₀ ha0]
    have hxv : 2*x ≤ v 0 := by linarith [hx.2]
    nlinarith only [hxv,hx0,ha]
  have hxb : x/b ≤ x/a := div_le_div_of_nonneg_left hx0.le ha0 hab
  have hxp : v 1 ≤ x/b := by rw [h1]; exact (div_pos hx0 hb0).le
  obtain ⟨t,ht,het⟩ := intermediate_value_Icc' zero_le_one hv
    (show x/a ∈ Icc (v 1) (v 0) from ⟨hxp.trans hxb,hxa⟩)
  obtain ⟨s,hs,hes⟩ := intermediate_value_Icc' zero_le_one hv
    (show x/b ∈ Icc (v 1) (v 0) from ⟨hxp,hxb.trans hxa⟩)
  have hts : t ≤ s := le_of_not_gt (fun h ↦
    (not_lt_of_ge (show v s ≤ v t by rw [het,hes]; exact hxb)) (hm hs ht h))
  have htail : s ≤ 1-l/(2*B) := by
    have h := hspeed s hs 1 ⟨zero_le_one,le_rfl⟩ hs.2
    rw [hes,h1,sub_zero] at h
    have low : l/2 ≤ x/b := (div_le_div_of_nonneg_right hx.1 (by norm_num : (0:ℝ) ≤ 2)).trans
      (div_le_div_of_nonneg_left hx0.le hb0 hb2)
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith only [low,h]
  refine ⟨t,s,ht.1,hts,htail,?_,?_⟩
  · have h := hspeed t ht s hs hts
    rw [het,hes] at h
    have hprod : a*b ≤ 4 := by nlinarith only [hab,hb2,ha0,hb0]
    have hd : l/4*(b-a) ≤ x/a-x/b := by
      calc
        _ ≤ x/4*(b-a) := by
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx.1
            (by norm_num : (0:ℝ) ≤ 4)) (sub_nonneg.mpr hab)
        _ ≤ x/(a*b)*(b-a) := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hx0.le (mul_pos ha0 hb0) hprod) (sub_nonneg.mpr hab)
        _ = x/a-x/b := by field_simp
    apply (mul_le_mul_iff_right₀ hb).mp
    calc
      _ = l/4*(b-a) := by field_simp
      _ ≤ _ := hd.trans h
  · intro y hy
    have hy' : y ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans hy.1.le,hy.2.le.trans hs.2⟩
    have hlt := hm ht hy' hy.1
    have hgt := hm hy' hs hy.2
    rw [het] at hlt
    rw [hes] at hgt
    rw [mul_comm a, mul_comm b]
    exact ⟨(lt_div_iff₀ ha0).mp hlt,(div_lt_iff₀ hb0).mp hgt⟩

/-- A late checkpoint sees the whole crossing interval. This estimate
does not depend on any regularity of the distribution of the mark. -/
theorem clock_window (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hr : 0 ≤ r)
    (hdens : ∀ t s : ℝ, 0 ≤ t → t ≤ s → s ≤ 1 → r*(s-t) ≤ ρ.real (Ioo t s))
    (hv : ContinuousOn v (Icc (0:ℝ) 1)) (hm : StrictAntiOn v (Icc (0:ℝ) 1))
    (hb : 0 < B) (h0 : 2*u ≤ v 0) (h1 : v 1 = 0)
    (hspeed : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, t ≤ s → v t - v s ≤ B*(s-t))
    (hl : 0 < l) (ha : 1/2 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2)
    (hw : 1-l/(2*B) ≤ w) {x : ℝ} (hx : x ∈ Icc l u) :
    r*(l/(4*B)*(b-a)) ≤ ρ.real {t | t < w ∧ a*v t < x ∧ x < b*v t} := by
  obtain ⟨t,s,ht,hts,hs,hwidth,hcross⟩ :=
    crossing_interval hv hm hb h0 h1 hspeed hl ha hab hb2 hx
  have hs1 : s ≤ 1 := hs.trans (sub_le_self _ (by positivity))
  apply (mul_le_mul_of_nonneg_left hwidth hr).trans
  apply (hdens t s ht hts hs1).trans
  exact measureReal_mono (fun y hy ↦ ⟨hy.2.trans_le (hs.trans hw), hcross y hy⟩)

/-- For a single label, the score CDF increases by at least its band mass
times the common clock-window lower bound. The interval condition below
only specifies how the score behaves during strict crossings. -/
theorem component_movement {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → ℝ) (hg : Measurable g)
    (x t : Ω → ℝ) (ν ρ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hpair : MeasurePreserving (fun z ↦ (x z,t z)) P (ν.prod ρ))
    (hr : 0 ≤ r)
    (hdens : ∀ t s : ℝ, 0 ≤ t → t ≤ s → s ≤ 1 → r*(s-t) ≤ ρ.real (Ioo t s))
    (hvm : Measurable v) (hv : ContinuousOn v (Icc (0:ℝ) 1))
    (hm : StrictAntiOn v (Icc (0:ℝ) 1))
    (hb : 0 < B) (h0 : 2*u ≤ v 0) (h1 : v 1 = 0)
    (hspeed : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, t ≤ s → v t - v s ≤ B*(s-t))
    (hl : 0 < l) (ha : 1/2 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2)
    (hw : 1-l/(2*B) ≤ w)
    (hcross : ∀ z, t z < w → a*v (t z) < x z → x z < b*v (t z) →
      a < g z ∧ g z ≤ b) :
    ν.real (Icc l u) * (r*(l/(4*B)*(b-a))) ≤ P.real {z | g z ≤ b} - P.real {z | g z ≤ a} := by
  let D : Set (ℝ × ℝ) := {z | z.2 < w ∧ a*v z.2 < z.1 ∧ z.1 < b*v z.2}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_snd measurable_const).inter
      ((measurableSet_lt (measurable_const.mul (hvm.comp measurable_snd)) measurable_fst).inter
       (measurableSet_lt measurable_fst (measurable_const.mul (hvm.comp measurable_snd))))
  have hf : Integrable (D.indicator (1 : ℝ × ℝ → ℝ)) (ν.prod ρ) :=
    (integrable_const (1 : ℝ)).indicator hD
  have hprod : ν.real (Icc l u) * (r*(l/(4*B)*(b-a))) ≤ (ν.prod ρ).real D := by
    rw [← integral_indicator_one hD,integral_prod _ hf]
    let k := r*(l/(4*B)*(b-a))
    have hi : Integrable ((Icc l u).indicator (fun _ ↦ k)) ν :=
      (integrable_const k).indicator measurableSet_Icc
    have hc : (∫ y, (Icc l u).indicator (fun _ ↦ k) y ∂ν) = ν.real (Icc l u)*k := by
      rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul]
    change ν.real (Icc l u)*k ≤ _
    rw [← hc]
    apply integral_mono hi hf.integral_prod_left
    intro y
    have hdy : MeasurableSet (Prod.mk y ⁻¹' D) := measurable_prodMk_left hD
    have hfun : (fun s ↦ D.indicator (1 : ℝ × ℝ → ℝ) (y,s)) =
        (Prod.mk y ⁻¹' D).indicator 1 := by
      ext s
      simp only [indicator_apply,mem_preimage,Pi.one_apply]
    change (Icc l u).indicator (fun _ ↦ k) y ≤ ∫ s, D.indicator 1 (y,s) ∂ρ
    rw [hfun,integral_indicator_one hdy]
    by_cases hy : y ∈ Icc l u
    · rw [Set.indicator_of_mem hy]
      exact clock_window ρ hr hdens hv hm hb h0 h1 hspeed hl ha hab hb2 hw hy
    · rw [Set.indicator_of_notMem hy]
      exact measureReal_nonneg
  have hmab : MeasurableSet {z | g z ≤ a} := measurableSet_le hg measurable_const
  have hsub : {z | g z ≤ a} ⊆ {z | g z ≤ b} := fun _ h ↦ le_trans h hab
  rw [← measureReal_sdiff hsub hmab]
  have hpre : P.real ((fun z ↦ (x z,t z)) ⁻¹' D) = (ν.prod ρ).real D := by
    rw [← map_measureReal_apply hpair.measurable hD,hpair.map_eq]
  rw [← hpre] at hprod
  apply hprod.trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  obtain ⟨hs,hx⟩ := hcross z hz.1 hz.2.1 hz.2.2
  exact ⟨hx,not_le.mpr hs⟩



/-- Summing the mark-window bounds produces the coefficient in the
calibration theorem. Inactive labels can be encoded by an effective mark
of zero and a clock sampled independently even for those labels. -/
theorem aggregate_movement {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (P i)]
    (g : Fin n → ℝ × Ω → ℝ) (hg : ∀ i, Measurable (g i))
    (x t : Fin n → Ω → ℝ) (ν ρ : Fin n → Measure ℝ)
    [∀ i, IsFiniteMeasure (ν i)] [∀ i, IsFiniteMeasure (ρ i)]
    (hpair : ∀ i, MeasurePreserving (fun z ↦ (x i z,t i z)) (P i) ((ν i).prod (ρ i)))
    (hr : 0 ≤ r)
    (hdens : ∀ i, ∀ y z : ℝ, 0 ≤ y → y ≤ z → z ≤ 1 → r*(z-y) ≤ (ρ i).real (Ioo y z))
    (hvm : Measurable v) (hv : ContinuousOn v (Icc (0:ℝ) 1))
    (hm : StrictAntiOn v (Icc (0:ℝ) 1))
    (hb : 0 < B) (h0 : 2*u ≤ v 0) (h1 : v 1 = 0)
    (hspeed : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, t ≤ s → v t - v s ≤ B*(s-t))
    (hl : 0 < l) (ha : 1/2 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2)
    (hw : 1-l/(2*B) ≤ w)
    (hcross : ∀ i z, t i z < w → a*v (t i z) < x i z → x i z < b*v (t i z) →
      a < g i (w,z) ∧ g i (w,z) ≤ b)
    {mass : ℝ} (hband : mass ≤ ∑ i, (ν i).real (Icc l u)) :
    (mass * r * (l / (4*B))) * (b-a) ≤
      ∑ i, (factor P g b i w - factor P g a i w) := by
  have hba : 0 ≤ b-a := sub_nonneg.mpr hab
  calc
    _ = mass * (r * (l / (4*B) * (b-a))) := by ring
    _ ≤ (∑ i, (ν i).real (Icc l u)) * (r * (l / (4*B) * (b-a))) :=
      mul_le_mul_of_nonneg_right hband (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      exact component_movement (P i) (fun z ↦ g i (w,z))
        ((hg i).comp (measurable_const.prodMk measurable_id)) (x i) (t i) (ν i) (ρ i)
        (hpair i) hr (hdens i) hvm hv hm hb h0 h1 hspeed hl ha hab hb2 hw (hcross i)

end FreeOrder.Upper.Checkpoint
