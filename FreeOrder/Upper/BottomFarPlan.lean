import FreeOrder.Upper.BottomFarPilot
import FreeOrder.Upper.ClockCoin

/-! A measurable uniform-clock rollout with a single shared cap-only
coin. The extra calibration multiplier is ignored in this branch. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Far
variable {n m q : ℕ} {A : Type} [MeasurableSpace A] {l p : ℝ}

def plain (hl : 0 < l) (hl' : l ≤ 1/4) : Schedule n (Reservoir n m × (Fin n → ℝ)) where
  time z := z.2
  measurable_time i := (measurable_pi_apply i).comp measurable_snd
  take i := {z | 1 ≤ z.2 ∨ curve (pilotTail z.1.1) (rate l z.1.1) (z.1.2 i) < z.2}
  measurable_take i := (measurableSet_le measurable_const measurable_snd).union
    (measurableSet_lt ((curve_joint hl hl').comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))) measurable_snd)

def coin (π : Plan n (Fin n → ℝ)) (p : ℝ) : Plan n (ℝ × (Fin n → ℝ)) :=
  Slots.dispatch (fun z : ℝ => decide (z ≤ p))
    (fun i => by
      cases i
      · simp only [decide_eq_false_iff_not,not_le]
        exact measurableSet_Ioi
      · simp only [decide_eq_true_eq]
        exact measurableSet_Iic)
    (fun b => if b then (capOnly n).changeSeed (fun _ => ()) measurable_const else π)

def mixed (hl : 0 < l) (hl' : l ≤ 1/4) (p : ℝ) :
    Plan n (Reservoir n m × (ℝ × (Fin n → ℝ))) where
  rank z := (coin (freezePilot (plain hl hl').plan z.1) p).rank z.2
  accept z := (coin (freezePilot (plain hl hl').plan z.1) p).accept z.2
  observable z := (coin (freezePilot (plain hl hl').plan z.1) p).observable z.2
  earlier i j := by
    let Ω := Reservoir n m × (ℝ × (Fin n → ℝ))
    have hc : MeasurableSet {z : Ω | z.2.1 ≤ p} :=
      measurableSet_le (measurable_fst.comp measurable_snd) measurable_const
    have hs := ((plain (n:=n) (m:=m) hl hl').plan.earlier i j).preimage
      ((measurable_fst : Measurable (Prod.fst : Ω → _)).prodMk (measurable_snd.comp measurable_snd))
    have ht := ((capOnly n).earlier i j).preimage (show Measurable (fun _ : Ω => ()) from measurable_const)
    convert (hc.inter ht).union (hc.compl.inter hs) using 1
    ext z
    by_cases h : z.2.1 ≤ p <;> simp [Ω,coin,Slots.dispatch,h,freezePilot,Plan.changeSeed]
  measurable i := by
    let Ω := Values n × (Reservoir n m × (ℝ × (Fin n → ℝ)))
    have hc : MeasurableSet {z : Ω | z.2.2.1 ≤ p} :=
      measurableSet_le (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurable_const
    have hs := ((plain (n:=n) (m:=m) hl hl').plan.measurable i).preimage
      ((measurable_fst : Measurable (Prod.fst : Ω → _)).prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have ht := ((capOnly n).measurable i).preimage
      ((measurable_fst : Measurable (Prod.fst : Ω → _)).prodMk (show Measurable (fun _ : Ω => ()) from measurable_const))
    convert (hc.inter ht).union (hc.compl.inter hs) using 1
    ext z
    by_cases h : z.2.2.1 ≤ p <;> simp [Ω,coin,Slots.dispatch,h,freezePilot,Plan.changeSeed]

variable (ν : Measure A) [IsProbabilityMeasure ν] {u : A → ℝ}

def extract (u : A → ℝ) (d : Deployment n q A) : ℝ × (Fin n → ℝ) :=
  (d.2,fun i => u (d.1 i).2)

lemma extract_meas (hu : Measurable u) : Measurable (extract (n:=n) (q:=q) u) :=
  measurable_snd.prodMk (measurable_pi_lambda _ fun i => hu.comp (measurable_snd.comp
    ((measurable_pi_apply i).comp measurable_fst)))

lemma extract_law (hν : MeasurePreserving u ν Sample.uniformClock) (P : Instance n) :
    MeasurePreserving (extract (n:=n) (q:=q) u) (deployLaw P q ν)
      (Sample.uniformClock.prod (Sample.clocksLaw n)) := by
  have h := measurePreserving_pi (fun i => (Measure.pi (fun _ : Fin q => P.law i)).prod ν)
    (fun _ => Sample.uniformClock) (f:=fun _ z => u z.2)
    (fun _ => hν.comp measurePreserving_snd)
  exact Measure.measurePreserving_swap.comp (h.prod (MeasurePreserving.id Sample.uniformClock))

def experiment (q : ℕ) (hu : Measurable u) (hl : 0 < l) (hl' : l ≤ 1/4) (p : ℝ) :
    Experiment n m q A where
  score _ := 0
  meas := measurable_const
  policy := (mixed hl hl' p).changeSeed (fun z => (z.1.1,extract u z.2))
      ((measurable_fst.comp measurable_fst).prodMk ((extract_meas hu).comp measurable_snd))
  cap := by
    intro z x i hi
    change (coin (freezePilot (plain hl hl').plan z.1.1) p).accept (extract u z.2) x i
    unfold coin Slots.dispatch
    simp only
    split
    · exact hi
    exact Or.inl hi

theorem deployed (hν : MeasurePreserving u ν Sample.uniformClock)
    (hl : 0 < l) (hl' : l ≤ 1/4) (hp : p ∈ Icc (0:ℝ) 1)
    (P : Instance n) (hP : Integrable Instance.maximum P.valuesLaw)
    (y : Reservoir n m) (s : ℝ) (i : Option (Fin n)) :
    let hw := curve_meas (pilot_integrable y) (pilot_nonneg y) (rate_pos y hl hl')
    (experiment q hν.measurable hl hl' p).value ν P i y s =
      p*result (capOnly n) P (Measure.dirac ()) i +
      (1-p)*result (uniform n hw).schedule.plan P (Sample.clocksLaw n) i := by
  intro hw
  let π := (uniform n hw).schedule.plan
  let σ := (capOnly n).changeSeed (fun _ : Fin n → ℝ => ()) measurable_const
  have hc : result σ P (Sample.clocksLaw n) i = result (capOnly n) P (Measure.dirac ()) i :=
    result_changeSeed _ _ _ (show MeasurePreserving (fun _ => ()) (Sample.clocksLaw n)
      (Measure.dirac ()) from ⟨measurable_const,by simp⟩) _
  have he : (experiment q hν.measurable hl hl' p).value ν P i y s =
      result (coin π p) P (Sample.uniformClock.prod (Sample.clocksLaw n)) i :=
    result_changeSeed (coin π p) P _ (extract_law ν hν P) i
  rw [he,(result_freeze (coin π p) P hP Sample.uniformClock (Sample.clocksLaw n) i).2]
  have heq (x : ℝ) : result (freezePilot (coin π p) x) P (Sample.clocksLaw n) i =
      if x ≤ p then result (capOnly n) P (Measure.dirac ()) i else result π P (Sample.clocksLaw n) i := by
    by_cases hx : x ≤ p
    · rw [if_pos hx,← hc]
      exact congrArg (fun R => result R P (Sample.clocksLaw n) i)
        (show freezePilot (coin π p) x = σ by simp [freezePilot,coin,Slots.dispatch,hx,σ,Plan.changeSeed])
    rw [if_neg hx]
    exact congrArg (fun R => result R P (Sample.clocksLaw n) i)
      (show freezePilot (coin π p) x = π by simp [freezePilot,coin,Slots.dispatch,hx,Plan.changeSeed])
  simp_rw [heq]
  exact coin_average hp _ _

end FreeOrder.Upper.Small.Far
end
