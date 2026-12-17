import FreeOrder.Upper.BottomFarTail

/-! Consequences of a small raw pilot error. The intensity, its total
mass, and the two Poisson objective bounds use the same pilot sample. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Far
variable {n m : ℕ} (P : Instance n) (y : Reservoir n m) {l : ℝ}

lemma pilot_zero (hy : ∀ i j, y i j ≤ 1) (x : ℝ) (hx : 1 < x) : pilotTail y x = 0 := by
  have ht (i : Fin n) (j : Fin m) : y i j ∉ Ioi x := not_lt.mpr ((hy i j).trans hx.le)
  unfold pilotTail estimatedTail empiricalBlockAverage
  rw [Finset.sum_eq_zero, mul_zero]
  intro j _
  unfold countAbove
  exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (ht i j) _

lemma pilot_distance (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (hy : ∀ i j, y i j ≤ 1) :
    tailDistance (pilotTail y) P.tailCount = pilotError P y := by
  have hi : IntegrableOn (fun x => |pilotTail y x-P.tailCount x|) (Ioi 0) :=
    ((pilot_integrable y).sub (tail_supported P hb)).abs
  have he : (∫ t in Ioi 1, |pilotTail y t-P.tailCount t|) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp [pilot_zero y hy t ht,tail_vanishes P hb (mem_Ioi.mp ht).le]
  rw [tailDistance,split_tail _ hi le_rfl zero_le_one,he,zero_add]
  rfl

lemma pilot_regular (h : domain P m) (ht : P.totalFirstMoment ≤ 6) (hy : ∀ i j, y i j ≤ 1)
    (hD : pilotError P y ≤ 1/4000000) (hQ : energy P ≤ (1/8000000:ℝ)^2) :
    (∫ t in Ioi 0, pilotTail y t) ≤ 7 ∧
    1/4000000 ≤ poissonValue (pilotTail y) ∧ poissonValue (pilotTail y) ≤ 1/100 ∧
    P.expectedMaximum - poissonValue (pilotTail y) ≤ 2*Real.sqrt (energy P) + pilotError P y := by
  have hi := pilot_integrable y
  have hj := tail_supported P h.1
  have he := pilot_distance P y h.1 hy
  have hdiff : |(∫ t in Ioi 0, pilotTail y t)-P.totalFirstMoment| ≤ pilotError P y := by
    rw [← mass_identity P h.1,← integral_sub hi hj,← he]
    exact abs_integral_le_integral_abs
  have hm := poisson_transfer hi (pilot_nonneg y) (pilot_antitone y).measurable hj
    P.tailCount_nonnegative P.tailCount_antitone.measurable
  rw [he,poissonValue_eq P h.1] at hm
  have hx : P.expectedMaximum - poissonMaximum P ≤ 2*Real.sqrt (energy P) :=
    prophet_difference_le_sqrt P h.1
  have hs : Real.sqrt (energy P) ≤ 1/8000000 := Real.sqrt_le_iff.mpr ⟨by norm_num,hQ⟩
  have hl := (abs_le.mp hm).1
  have hu := (abs_le.mp hm).2
  exact ⟨by linarith only [hD,ht,(abs_le.mp hdiff).2],
    by linarith only [hD,hl,hx,hs,h.2.1],
    by linarith only [hD,hu,prophet_difference_nonneg P h.1,h.2.2.1],
    by linarith only [hx,hl]⟩

def RateFloor (l : ℝ) : Prop :=
  0 < l ∧ l < 1/100 ∧
    ∀ N : ℝ → ℝ, IntegrableOn N (Ioi 0) → (∀ t, 0 ≤ N t) → Antitone N →
      (∀ t > 1, N t = 0) → (∫ t in Ioi 0, N t) ≤ 7 → 1/4000000 ≤ poissonValue N →
      poissonValue N ≤ 1/100 →
      let b := optimalRate N l (1/4)
      let T := ∫ u in Icc (0:ℝ) 1, flowSurvival N (threshold N b) u
      b ∈ Ico l (1/4) ∧ Cert.IID.Scalar.fraction ≤ T ∧
      (minimized N l (1/4) < 4*l → l < b ∧ T = Cert.IID.Scalar.fraction)

theorem rate_exists : ∃ l, RateFloor l := duration_choice (by norm_num)

def rate (l : ℝ) (y : Reservoir n m) := optimalRate (pilotTail y) l (1/4)
def distance (l : ℝ) (y : Reservoir n m) := minimized (pilotTail y) l (1/4)

lemma rate_meas (hl : 0 < l) (hl' : l ≤ 1/4) :
    Measurable (rate (n:=n) (m:=m) l) ∧ Measurable (distance (n:=n) (m:=m) l) :=
  optimal_rate_measurable pilot_joint pilot_integrable pilot_nonneg hl hl'

lemma rate_pos (hl : 0 < l) (hl' : l ≤ 1/4) : 0 < rate l y :=
  hl.trans_le (minimizing_rate (pilot_integrable y) (pilot_nonneg y) hl hl').1.1

lemma curve_joint (hl : 0 < l) (hl' : l ≤ 1/4) :
    Measurable (fun z : Reservoir n m × ℝ => curve (pilotTail z.1) (rate l z.1) z.2) := by
  have hproj : Measurable (fun z : (Reservoir n m × ℝ) × ℝ => (z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hN := (pilot_joint (n:=n) (k:=m)).comp hproj
  simp only [Function.comp_def] at hN
  have hB : Measurable (fun z : Reservoir n m × ℝ => rate l z.1) :=
    (rate_meas (n:=n) (m:=m) hl hl').1.comp measurable_fst
  have hT : Measurable (fun z : Reservoir n m × ℝ => 1-z.2) :=
    measurable_const.sub measurable_snd
  have hh := threshold_measurable (P:=fun z : Reservoir n m × ℝ => pilotTail z.1)
    (B:=fun z => rate l z.1) (T:=fun z => 1-z.2) hN
    (fun z => pilot_integrable z.1) (fun z => pilot_nonneg z.1)
    hB (fun z => rate_pos z.1 hl hl') hT
  unfold curve
  exact hh

end FreeOrder.Upper.Small.Far
end
