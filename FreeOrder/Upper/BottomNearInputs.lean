import FreeOrder.Upper.BottomNearScale

/-! Empirical pilot selection and the common event of all required
nonasymptotic error inequalities. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main FreeOrder.Upper.Clock.TimeLaw
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Near
variable {n m : ℕ} {l K τ : ℝ} {G : Design l}

structure Regular (P : Instance n) (y : Reservoir n m) : Prop where
  support : ∀ i j, y i j ≤ 1
  distance : ∀ a ≥ 0, tailDistance (empiricalTail y a) (censored P a).tailCount ≤ 3*pilotError P y
  flow : ∀ a ≥ 0, ∀ b > 0, ∀ u ∈ Icc (0:ℝ) 1, |threshold (empiricalTail y a) b u -
      threshold (censored P a).tailCount b u| ≤ 3*pilotError P y*u
  loss : ∀ a ≥ 0, ∀ b > 0, ∀ θ : ℝ, |θ| ≤ 2 → relativeDeviation P y b θ ≤ 1/2 →
    deployedLoss P y a b θ ≤ (8/b)*(72*(pilotError P y)^2/b^2 + 2*(θ-1)^2)*P.totalFirstMoment

theorem regular_ae [NeZero m] (P : Instance n) (hP : domain P m) :
    ∀ᵐ y ∂P.reservoirLaw m, Regular P y := by
  have hy : ∀ᵐ y ∂P.reservoirLaw m, ∀ i j, y i j ≤ 1 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (P.reservoir_coordinate m i j).quasiMeasurePreserving.ae (hP.1 i)
  filter_upwards [hy,simultaneous_censor P hP.1,simultaneous_transfer P hP.1,
    simultaneous_loss_quadratic P hP.1] with y hs hd hf hl
  exact ⟨hs,fun a ha => (empirical_distance hP.1 hs a).trans_le (hd a ha),
    fun a ha b hb => (hf a ha b hb).2,hl⟩

structure Chosen (G : Design l) (y : Reservoir n m) (a b e : ℝ) : Prop where
  positive : 0 < a
  bound : b ∈ Icc l (1/4)
  root : a = G.A*objective (empiricalTail y a) b
  minimum : b = optimalRate (empiricalTail y a) l (1/4)
  small : objective (empiricalTail y a) b ≤ e

theorem choose (hl : Far.RateFloor l) (G : Design l) (R : Scale G K τ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ n m : ℕ,
    ∃ V : Device.Pilot n m G.m G.η G.ζ G.δ,
      ∀ y : Reservoir n m, Far.distance l y < t₀ → Chosen G y (V.a y) (V.b y) R.e := by
  have hr : l ≤ 1/4 := by linarith only [hl.2.1]
  obtain ⟨t,ht,h⟩ := empirical_choice G.hA hl.1 hr
  refine ⟨min t (R.e/2),lt_min ht (half_pos R.he),?_⟩
  intro n m
  obtain ⟨a,_,ha,_,_,hp⟩ := h n m
  let b := fun y => optimalRate (empiricalTail y (a y)) l (1/4)
  have hb : Measurable b :=
    (post_censor_measurable pilot_joint pilot_integrable pilot_nonneg pilot_antitone hl.1 hr ha).1
  have hmin (y : Reservoir n m) :=
    minimizing_rate (empirical_integrable y (a y)) (empirical_nonneg y (a y)) hl.1 hr
  have hpos (y) : 0 < b y := hl.1.trans_le (hmin y).1.1
  have hv : Measurable (fun z : Reservoir n m × ℝ => threshold (empiricalTail z.1 (a z.1)) (b z.1) z.2) :=
    chosen_threshold pilot_joint pilot_integrable pilot_nonneg pilot_antitone hl.1 hr ha
  obtain ⟨V,h₁,h₂⟩ := Device.pilot_exists G.m ha hb hpos hv G.prefix_mem G.hζ G.δ
  refine ⟨V,?_⟩
  intro y hy
  rw [h₁,h₂]
  obtain ⟨_,_,heq,hs⟩ := hp y
  obtain ⟨ha',hroot,_⟩ := hs (hy.le.trans (min_le_left _ _))
  have he : a y = G.A*objective (empiricalTail y (a y)) (b y) :=
    hroot.trans (congrArg (G.A*·) (heq.trans (hmin y).2.1.symm))
  refine ⟨ha'.1,(hmin y).1,he,rfl,?_⟩
  apply (mul_le_mul_iff_right₀ G.hA).mp
  rw [← he]
  have hh : minimized (pilotTail y) l (1/4) ≤ R.e/2 := hy.le.trans (min_le_right _ _)
  exact ha'.2.trans ((mul_le_mul_of_nonneg_left hh (by linarith only [G.hA] : 0 ≤ 2*G.A)).trans_eq (by ring))

structure Inputs (G : Design l) (R : Scale G K τ) (P : Instance n) (y : Reservoir n m)
    (a b : ℝ) : Prop extends Chosen G y a b R.e, Regular P y where
  model : domain P m
  total : P.totalFirstMoment ≤ 6
  mean : ∀ i, moment P i ≤ R.e
  pilot : pilotError P y ≤ R.e

end FreeOrder.Upper.Small.Near
end
