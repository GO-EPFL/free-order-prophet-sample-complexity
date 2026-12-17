import FreeOrder.Upper.BottomNearSlope

/-! Calibration for a sampler that is used both in the independent
training simulations and for the online deployment. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Near

def slope (l d : ℝ) := (l/(2*8))*(1/10)*(d*(1/5)*(l/(4*8)))

lemma slope_pos {l d : ℝ} (hl : 0 < l) (hd : 0 < d) : 0 < slope l d := by unfold slope; positivity

namespace Sampler
variable {n m q : ℕ} {A S : Type} [MeasurableSpace A] [MeasurableSpace S]
  (D : Sampler n m q A S) (y : Reservoir n m) (P : Instance n)
  (ν : Fin n → Measure S) [∀ i, IsProbabilityMeasure (ν i)]
  (B : TimeLaw (D.time y) ν) (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
  {w θ x z l u d C η ε : ℝ}

lemma base (hw : w ∈ Icc (0:ℝ) 1) (hθ : θ ∈ Ico (0:ℝ) 3)
    (hend : 1/10 ≤ D.survival y P ν B hP θ 1) :
    1/10 ≤ ∏ i, Checkpoint.factor (simLaw P ν) (D.eventScore y) θ i w := by
  refine hend.trans ?_
  rw [← D.product_eq y P ν B hP (right_mem_Icc.mpr zero_le_one) hθ]
  apply Finset.prod_le_prod (fun _ _ => measureReal_nonneg)
  intro i _
  change Checkpoint.factor (simLaw P ν) (D.eventScore y) θ i 1 ≤ _
  rw [D.factor_stop y P ν le_rfl hθ,D.factor_stop y P ν hw.2 hθ]
  exact sub_le_sub_left ((D.pure y θ).stop_mono P (TimeLaw.draw ν) i i hw.2) _

lemma slope_estimate (σ : Measure A) [IsProbabilityMeasure σ] (h : D.Access P σ ν)
    (hb : D.bonus y ≤ 1/4) (hM : poissonValue (empiricalTail y (D.cut y)) ≤ 1/100)
    (hm : D.bonus y + (∫ t in Ioi 0, empiricalTail y (D.cut y) t) ≤ 8)
    (hr : ∀ i, B.r i ≤ 1/2) (hρ : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 2/5 ≤ B.ρ i t)
    (hl : 0 < l) (hlu : l < u) (hu : 2*u ≤ D.bonus y)
    (hband : d ≤ ∑ i, ((censored P (D.cut y)).law i).real (Icc l u))
    (hx : 1/2 ≤ x) (hxz : x ≤ z) (hz : z ≤ 2) (hend : 1/10 ≤ D.survival y P ν B hP x 1) :
    slope l d*(z-x) ≤ orderCDF (D.experiment.scoreLaw σ P y) z -
      orderCDF (D.experiment.scoreLaw σ P y) x := by
  let J := Ioc (1-l/(2*8)) 1
  have hj (w : ℝ) (hw : w ∈ J) : w ∈ Icc (0:ℝ) 1 :=
    ⟨(by linarith only [hlu,hu,hb,hw.1]),hw.2⟩
  have hmass : Sample.uniformClock.real J = l/(2*8) := by
    rw [Sample.uniformClock,measureReal_restrict_apply measurableSet_Ioc,inter_eq_left.mpr (fun _ hw => hj _ hw)]
    unfold J
    rw [Real.volume_real_Ioc,sub_sub_cancel,max_eq_left (by positivity)]
  have hx' : x ∈ Ico (0:ℝ) 3 := ⟨by linarith only [hx],by linarith only [hxz,hz]⟩
  have ht := Checkpoint.duration_slope Sample.uniformClock (simLaw P ν) (D.eventScore y)
    (D.score_meas y) (J:=J) measurableSet_Ioc (p:=1/10) (by norm_num) hxz
    (fun _ hw => D.base y P ν B hP (hj _ hw) hx' hend)
    (fun _ hw => D.movement y P ν B hb hM hm hr hρ hl hu hband hx hxz hz (Ioc_subset_Icc_self hw))
  rw [hmass] at ht
  rw [orderCDF,orderCDF,D.score_eq y P σ ν h,Checkpoint.cdf_eq_integrated_survival _ _ _
    (D.score_meas y) (hx'.1.trans hxz),Checkpoint.cdf_eq_integrated_survival _ _ _ (D.score_meas y) hx'.1]
  exact ht

theorem calibrated (σ : Measure A) [IsProbabilityMeasure σ] (h : D.Access P σ ν)
    (hb : D.bonus y ≤ 1/4) (hM : poissonValue (empiricalTail y (D.cut y)) ≤ 1/100)
    (hm : D.bonus y + (∫ t in Ioi 0, empiricalTail y (D.cut y) t) ≤ 8)
    (hr : ∀ i, B.r i ≤ 1/2) (hρ : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, 2/5 ≤ B.ρ i t)
    (hl : 0 < l) (hlu : l < u) (hu : 2*u ≤ D.bonus y)
    (hband : d ≤ ∑ i, ((censored P (D.cut y)).law i).real (Icc l u))
    (hη : η ≤ 1/2) (hend : ∀ x ∈ Icc (1-η) (1+η), 1/10 ≤ D.survival y P ν B hP x 1)
    (hcenter : |D.duration y P ν B hP 1-C| ≤ ε) (hsmall : ε ≤ slope l d*η/2) :
    Calibrates (D.experiment.scoreLaw σ P y) C η (slope l d) ε := by
  refine ⟨?_,hsmall,?_,?_⟩
  · rwa [D.cdf_eq y P ν B hP σ h (by constructor <;> norm_num : (1:ℝ) ∈ Ico 0 3)]
  · intro x hx
    exact D.score_atom y P ν B σ h ⟨by linarith only [hx.1,hη],by linarith only [hx.2,hη]⟩
  intro x hx z hz hxz
  exact D.slope_estimate y P ν B hP σ h hb hM hm hr hρ hl hlu hu hband
    (by linarith only [hx.1,hη]) hxz (by linarith only [hz.2,hη]) (hend x hx)

end Sampler
end FreeOrder.Upper.Small.Near
end
