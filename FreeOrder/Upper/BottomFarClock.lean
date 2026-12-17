import FreeOrder.Upper.BottomFirst
import FreeOrder.Upper.LiveClock
import FreeOrder.Upper.RateChoice
import FreeOrder.Upper.PilotRisk

/-! Uniform clocks suffice away from the small-gap regime. We keep a
cap override for every pilot and every input, including off-support ones. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Far

variable {n : ℕ} {w : ℝ → ℝ} (hw : Measurable w)

def uniform (n : ℕ) {w : ℝ → ℝ} (hw : Measurable w) : Local n ℝ where
  time _ := id
  meas _ := measurable_id
  take _ := {z | 1 ≤ z.2 ∨ w z.1 < z.2}
  mtake _ := (measurableSet_le measurable_const measurable_snd).union
    (measurableSet_lt (hw.comp measurable_fst) measurable_snd)

variable (P : Instance n) (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)

lemma mass_eq (i : Fin n) {t : ℝ} (ht : w t < 1) :
    (uniform n hw).mass P i t = tail P (w t) i := by
  apply congrArg (P.law i).real
  ext x
  change (1 ≤ x ∨ w t < x) ↔ w t < x
  exact or_iff_right_of_imp (ht.trans_le ·)

lemma pay_eq (i : Fin n) {t : ℝ} (ht : w t < 1) :
    (uniform n hw).earn P i t = paid P i (w t) := by
  have he : Prod.mk t ⁻¹' (uniform n hw).take i = Ioi (w t) := by
    ext x
    change (1 ≤ x ∨ w t < x) ↔ w t < x
    exact or_iff_right_of_imp (ht.trans_le ·)
  rw [Local.earn,he,paid]

include hP in
lemma earn_int (D : Local n ℝ) (i : Fin n) :
    IntervalIntegrable (D.earn P i) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hm : Measurable (D.earn P i) :=
    ((measurable_snd.indicator (D.mtake i)).stronglyMeasurable.integral_prod_right'
      (ν:=P.law i)).measurable
  have hi := P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hP) i
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards with t
  have hj := hi.indicator ((D.mtake i).preimage (measurable_prodMk_left (x:=t)))
  have hh : ∀ᵐ x ∂P.law i, (Prod.mk t ⁻¹' D.take i).indicator id x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [P.nonnegative i,hP i] with x hx hu
    rw [Set.indicator_apply]
    split
    · exact ⟨hx,hu⟩
    exact ⟨le_rfl,zero_le_one⟩
  rw [Local.earn,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg_of_ae (hh.mono fun _ h => h.1))]
  exact (integral_mono_ae hj (integrable_const (1:ℝ)) (hh.mono fun _ h => h.2)).trans (by simp)

lemma uniform_integral (f : ℝ → ℝ) :
    (∫ t, f t ∂Sample.uniformClock) = ∫ t in (0:ℝ)..1, f t := by
  rw [Sample.uniformClock,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

def blocks : Local.Blocks (uniform n hw) P (fun _ => Sample.uniformClock) where
  τ := 0
  r _ := 0
  c _ := 0
  last _ := 0
  mean _ := 0
  d := (uniform n hw).mass P
  pay := (uniform n hw).earn P
  ρ _ _ := 1
  split := ⟨le_rfl,zero_le_one⟩
  reserve _ := ⟨le_rfl,zero_le_one⟩
  cap _ := ⟨le_rfl,le_rfl⟩
  late _ := ⟨le_rfl,le_rfl⟩
  nonneg _ := le_rfl
  hd i := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    apply Integrable.of_bound ((uniform n hw).measurable_mass P i).aestronglyMeasurable 1
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (uniform n hw).mass P i t from measureReal_nonneg)]
    exact measureReal_le_one
  hp := earn_int P hP _
  qualification i f _ _ := by simp only [mul_zero,zero_add,add_zero]; exact uniform_integral _
  reward i f _ _ := by simp only [mul_zero,zero_add,add_zero]; exact uniform_integral _
  clock i f _ _ := by simp only [zero_mul,sub_zero,mul_one,one_mul,zero_add]; exact uniform_integral _

def hazard := (uniform n hw).mass P
def stay := alive (fun _ => 0) (hazard hw P)
def length := ∫ t in (0:ℝ)..1, stay hw P t

include hP in
lemma hazard_unit {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : Fin n) :
    cumulative (hazard hw P) i t ∈ Icc (0:ℝ) 1 := by
  have he := (blocks hw P hP).main_stop i i ht
  have h := (uniform n hw).stop_unit P (fun _ => Sample.uniformClock) i i t
  rw [he] at h
  change 0 + cumulative (hazard hw P) i t ∈ Icc (0:ℝ) 1 at h
  rwa [zero_add] at h

include hP in
lemma stay_unit {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : stay hw P t ∈ Icc (0:ℝ) 1 := by
  have hn (i : Fin n) : 0 ≤ 1-0-cumulative (hazard hw P) i t := by
    rw [sub_zero]; exact sub_nonneg.mpr (hazard_unit hw P hP ht i).2
  unfold stay alive survival
  exact ⟨Finset.prod_nonneg (fun i _ => hn i),Finset.prod_le_one (fun i _ => hn i)
    (fun i _ => by rw [sub_zero]; exact sub_le_self _ (hazard_unit hw P hP ht i).1)⟩

include hP in
lemma reach_lower (i : Fin n) :
    length hw P ≤ (uniform n hw).schedule.plan.reachProbability P (Sample.clocksLaw n) i := by
  have he := (blocks hw P hP).reach_exact i
  let d := hazard hw P
  change _ = 0*_ + (1-0)*(∫ t in (0:ℝ)..1, omitOne (fun _ => 0) d i t * 1) at he
  simp only [zero_mul,zero_add,sub_zero,one_mul,mul_one] at he
  rw [show Sample.clocksLaw n = Measure.pi (fun _ : Fin n => Sample.uniformClock) from rfl,he]
  have hd : ∀ j, IntervalIntegrable (d j) volume 0 1 := (blocks hw P hP).hd
  apply intervalIntegral.integral_mono_on zero_le_one
    ((ac_survival _ _ hd Finset.univ).continuousOn.intervalIntegrable)
    ((ac_survival _ _ hd (Finset.univ.erase i)).continuousOn.intervalIntegrable)
  intro t ht
  exact (omitted_error _ d t (fun j => by rw [zero_add]; exact hazard_unit hw P hP ht j) i).1

end FreeOrder.Upper.Small.Far
end
