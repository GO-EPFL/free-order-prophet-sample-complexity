import FreeOrder.Upper.BottomNearAtom
import FreeOrder.Upper.BandMass

/-! Strict crossings in a fixed positive band move the CDF of the
realized score. A zero extension excludes the initial reserve atom
from the crossing argument. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Near.Sampler

variable {n m q : ℕ} {A S : Type} [MeasurableSpace A] [MeasurableSpace S]
  (D : Sampler n m q A S) (y : Reservoir n m) (P : Instance n)
  (ν : Fin n → Measure S) [∀ i, IsProbabilityMeasure (ν i)]
  (B : TimeLaw (D.time y) ν) {w θ x z l u M d : ℝ}

def extended (t : ℝ) := if 0 ≤ t then D.v y t else 0

lemma extended_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : D.extended y t = D.v y t :=
  if_pos ht.1

lemma crosses (hb : D.bonus y ≤ 1/4) (hM : poissonValue (empiricalTail y (D.cut y)) ≤ 1/100)
    (hx : 1/2 ≤ x) (hxz : x ≤ z) (hz : z ≤ 2) (hw : w ≤ 1)
    (i : Fin n) (s : Sim S) (hs : D.instant y i s < w)
    (h₁ : x*D.extended y (D.instant y i s) < D.mark y i s)
    (h₂ : D.mark y i s < z*D.extended y (D.instant y i s)) :
    x < D.eventScore y i (w,s) ∧ D.eventScore y i (w,s) ≤ z := by
  let t := D.instant y i s
  have ht : 0 ≤ t := by
    by_contra h
    have he : D.extended y (D.instant y i s) = 0 := if_neg h
    rw [he,mul_zero] at h₁ h₂
    exact (lt_asymm h₁ h₂).elim
  have ht' : t < 1 := hs.trans_le hw
  have he := D.extended_eq y (show t ∈ Icc (0:ℝ) 1 from ⟨ht,ht'.le⟩)
  change x * D.extended y t < D.mark y i s at h₁
  change D.mark y i s < z * D.extended y t at h₂
  rw [he] at h₁ h₂
  have hv := D.v_pos y ht'
  have hm : 0 < D.mark y i s := (mul_pos (by linarith only [hx] : 0 < x) hv).trans h₁
  have heq : D.mark y i s = s.2 := by
    unfold mark retain at hm ⊢
    split at hm
    · exact if_pos (by assumption)
    exact (lt_irrefl _ hm).elim
  have hu : z*D.v y t < 1 :=
    (inspection_range y ⟨D.positive y,hb⟩ (show z ∈ Icc (0:ℝ) 2 from
      ⟨by linarith only [hx,hxz],hz⟩) hM (show t ∈ Icc (0:ℝ) 1 from ⟨ht,ht'.le⟩)).2
  have hcap : s.2 < 1 := heq.symm.trans_lt (h₂.trans hu)
  change x < tally t w s.2 (D.mark y i s) (D.v y t) ∧
    tally t w s.2 (D.mark y i s) (D.v y t) ≤ z
  rw [tally,if_pos (show t < w from hs),if_neg (not_le.mpr hcap),if_pos ht]
  exact ⟨(lt_div_iff₀ hv).mpr h₁,((div_lt_iff₀ hv).mpr h₂).le⟩

lemma movement (hb : D.bonus y ≤ 1/4) (hM : poissonValue (empiricalTail y (D.cut y)) ≤ 1/100)
    (hm : D.bonus y + (∫ t in Ioi 0, empiricalTail y (D.cut y) t) ≤ M)
    (hr : ∀ i, B.r i ≤ 1/2) (hρ : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 2/5 ≤ B.ρ i t)
    (hl : 0 < l) (hu : 2*u ≤ D.bonus y)
    (hband : d ≤ ∑ i, ((censored P (D.cut y)).law i).real (Icc l u))
    (hx : 1/2 ≤ x) (hxz : x ≤ z) (hz : z ≤ 2) (hw : w ∈ Icc (1-l/(2*M)) 1) :
    (d * (1/5) * (l/(4*M))) * (z-x) ≤
      ∑ i, (Checkpoint.factor (simLaw P ν) (D.eventScore y) z i w -
        Checkpoint.factor (simLaw P ν) (D.eventScore y) x i w) := by
  have hi := empirical_integrable y (D.cut y)
  have hn := empirical_nonneg y (D.cut y)
  obtain ⟨_,hc,ha,h₀,h₁,hstep⟩ := reversed_threshold hi hn hm (D.positive y) hu
  have hv : Measurable (D.extended y) :=
    Measurable.ite measurableSet_Ici (D.meas_v y) measurable_const
  have hM₀ := (D.positive y).trans_le ((le_add_of_nonneg_right (integral_nonneg hn)).trans hm)
  have he : EqOn (D.extended y) (D.v y) (Icc 0 1) := fun _ h => D.extended_eq y h
  apply Checkpoint.aggregate_movement (simLaw P ν) (D.eventScore y) (D.score_meas y)
    (D.mark y) (D.instant y) (censored P (D.cut y)).law (D.timeLaw y ν) (D.pair y P ν)
    (by norm_num) (fun i => D.density y ν B i (hr i) (hρ i))
    hv (hc.congr he) _ hM₀ _ _ _ hl hx hxz hz hw.1
    (D.crosses y hb hM hx hxz hz hw.2) hband
  · intro s hs t ht hst
    rw [he hs,he ht]
    exact ha hs ht hst
  · rw [he (left_mem_Icc.mpr zero_le_one)]
    exact h₀
  · rw [he (right_mem_Icc.mpr zero_le_one)]
    exact h₁
  · intro s hs t ht hst
    rw [he hs,he ht]
    exact hstep s hs t ht hst

end FreeOrder.Upper.Small.Near.Sampler
end
