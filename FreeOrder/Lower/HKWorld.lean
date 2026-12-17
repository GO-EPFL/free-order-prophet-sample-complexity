import FreeOrder.Lower.HKIdentity

/-! A concrete lower-bound experiment and the quantitative Bellman and
prophet error bounds for the first (unperturbed) world. -/
open Set Filter MeasureTheory FreeOrder.Model FreeOrder.FullInfo
open scoped Topology
noncomputable section
namespace FreeOrder.Lower

/-- The instance obtained from a bounded continuous maximum law, with
each draw independently replaced by a large offer with probability p. -/
def MaximumCurve.world {V : ℝ} (A : MaximumCurve V) (n : ℕ) [NeZero n]
    {p H : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hH : 0 ≤ H) : Instance n where
  law _ := replaceLaw (A.ordinary n) p H
  probability _ := replaceLaw_probability hp
  nonnegative _ := by
    unfold replaceLaw
    rw [ae_add_measure_iff]
    refine ⟨Measure.ae_smul_measure ((A.supported n).mono fun _ hx => hx.1.le) _, ?_⟩
    apply Measure.ae_smul_measure
    simpa [ae_dirac_eq] using hH

theorem MaximumCurve.world_bounded {V : ℝ} (A : MaximumCurve V) (n : ℕ) [NeZero n]
    {p H : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hH : 0 ≤ H) (hVH : V ≤ H) (i : Fin n) :
    ∀ᵐ x ∂(A.world n hp hH).law i, x ≤ H := by
  change ∀ᵐ x ∂replaceLaw (A.ordinary n) p H, x ≤ H
  unfold replaceLaw
  rw [ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ((A.supported n).mono fun _ hx => hx.2.trans hVH) _, ?_⟩
  apply Measure.ae_smul_measure
  simp [ae_dirac_eq]

theorem MaximumCurve.world_prophet {V : ℝ} (A : MaximumCurve V) (n : ℕ) [NeZero n]
    {p H b : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hH : 0 < H) (hVH : V ≤ H) (hb : n*p*H = b)
    :
    let M := ∫ x in (0:ℝ)..V, 1-A.G x
    M+b-(M*b+b^2/2)/H ≤ (A.world n hp hH.le).expectedMaximum ∧
      (A.world n hp hH.le).expectedMaximum ≤ M+b := by
  dsimp only
  apply prophet_replacement_bounds (A.world n hp hH.le) (μ := A.ordinary n)
    (fun _ => rfl) hp hH (A.world_bounded n hp hH.le hVH) hb
  simp_rw [A.powered_cdf]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hH.le]
  have hct : Continuous (fun x => 1 - A.G x) := continuous_const.sub A.continuous
  have he : (∫ x in V..H, 1-A.G x) = 0 := by
    rw [intervalIntegral.integral_of_le hVH]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have h := A.top.symm.trans_le (A.mono hx.1.le)
    exact sub_eq_zero.mpr (le_antisymm h (A.range _).2)
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hct.intervalIntegrable (μ := volume) 0 V) (hct.intervalIntegrable V H)
  rwa [he,add_zero] at hi

namespace HillKertz
variable {c : ℝ} (hc : 0 < c) (h1 : c < 1)
include hc h1

theorem generator_positive (x : ℝ) : 0 < generator hc h1 x :=
  div_pos zero_lt_one (denom_pos hc h1 ((curve hc h1).range x))

theorem generator_antitone : AntitoneOn (generator hc h1) (Icc 0 (coordinate c 1)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (generator_continuous hc h1).continuousOn
  · rw [interior_Icc]
    exact fun _ h => (generator_derivative hc h1 h).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(generator_derivative hc h1 hx).deriv]
    have hy := inverse_interior hc h1 hx
    simpa [intensity] using (Real.log_neg hy.1 hy.2).le

theorem G_positive {x : ℝ} (hx : 0 < x) : 0 < (curve hc h1).G x := by
  rcases lt_or_ge x (coordinate c 1) with h | h
  · exact (inverse_interior hc h1 ⟨hx,h⟩).1
  · rw [at_top hc h1 h]
    exact zero_lt_one

theorem intensity_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ intensity hc h1 x :=
  neg_nonneg.mpr (Real.log_nonpos (G_positive hc h1 hx).le ((curve hc h1).range x).2)

def elapsed (x : ℝ) := ∫ t in (0:ℝ)..x, 1 / generator hc h1 t

theorem elapsed_continuous : Continuous (elapsed hc h1) := by
  have h : Continuous (fun t => 1 / generator hc h1 t) :=
    continuous_const.div (generator_continuous hc h1) (fun _ => (generator_positive hc h1 _).ne')
  exact intervalIntegral.continuous_primitive (fun a b => h.intervalIntegrable a b) _

theorem elapsed_deriv (x : ℝ) : HasDerivAt (elapsed hc h1) (1 / generator hc h1 x) x := by
  have h : Continuous (fun t => 1 / generator hc h1 t) :=
    continuous_const.div (generator_continuous hc h1) (fun _ => (generator_positive hc h1 _).ne')
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem elapsed_increasing : StrictMono (elapsed hc h1) :=
  strictMono_of_hasDerivAt_pos (elapsed_deriv hc h1)
    (fun x => one_div_pos.mpr (generator_positive hc h1 x))

def timeCoordinate (x : ℝ) := elapsed hc h1 (coordinate c 1 * x)

theorem timeCoordinate_cont : ContinuousOn (timeCoordinate hc h1) (Icc 0 1) :=
  ((elapsed_continuous hc h1).comp (continuous_const.mul continuous_id)).continuousOn

theorem timeCoordinate_inc : StrictMonoOn (timeCoordinate hc h1) (Icc 0 1) :=
  fun _ _ _ _ hxy => (elapsed_increasing hc h1)
    (mul_lt_mul_of_pos_left hxy (endpoint_pos hc h1))

theorem timeCoordinate_zero : timeCoordinate hc h1 0 = 0 := by
  simp [timeCoordinate,elapsed]

def inverseTime : MaximumCurve (timeCoordinate hc h1 1) :=
  curveFromCoordinate _ (timeCoordinate_cont hc h1) (timeCoordinate_inc hc h1)
    (timeCoordinate_zero hc h1)

def continuation (u : ℝ) := coordinate c 1 * (inverseTime hc h1).G u

theorem continuation_mem (u : ℝ) : continuation hc h1 u ∈ Icc 0 (coordinate c 1) :=
  ⟨mul_nonneg (endpoint_pos hc h1).le ((inverseTime hc h1).range u).1,
    mul_le_of_le_one_right (endpoint_pos hc h1).le ((inverseTime hc h1).range u).2⟩

theorem continuation_mono : Monotone (continuation hc h1) :=
  fun _ _ h => mul_le_mul_of_nonneg_left ((inverseTime hc h1).mono h) (endpoint_pos hc h1).le

theorem continuation_continuous : Continuous (continuation hc h1) :=
  continuous_const.mul (inverseTime hc h1).continuous

theorem continuation_zero : continuation hc h1 0 = 0 := by
  simp [continuation, (inverseTime hc h1).zero]

variable (hr : (∫ x in Ioo (0 : ℝ) 1, 1/(c⁻¹-1+x*(1-Real.log x))) = 1)
include hr

theorem timeCoordinate_top : timeCoordinate hc h1 1 = 1 := by
  unfold timeCoordinate elapsed
  rw [mul_one]
  exact root_clock hc h1 hr

theorem continuation_end : continuation hc h1 1 = coordinate c 1 := by
  have he := (inverseTime hc h1).top
  have hval := (congrArg (inverseTime hc h1).G (timeCoordinate_top hc h1 hr).symm).trans he
  simp [continuation,hval]

theorem continuation_deriv {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (continuation hc h1) (generator hc h1 (continuation hc h1 u)) u := by
  have hinv : ∀ᶠ y in 𝓝 u, elapsed hc h1 (continuation hc h1 y) = y := by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with y hy
    have hey : y ∈ Icc 0 (timeCoordinate hc h1 1) := by
      rw [timeCoordinate_top hc h1 hr]
      exact hy
    exact curveFromCoordinate_inverse _ (timeCoordinate_cont hc h1) (timeCoordinate_inc hc h1)
      (timeCoordinate_zero hc h1) hey
  have h := HasDerivAt.of_local_left_inverse
    (continuation_continuous hc h1).continuousAt (elapsed_deriv hc h1 (continuation hc h1 u))
    (one_div_pos.mpr (generator_positive hc h1 _)).ne' hinv
  simpa only [one_div,inv_inv] using h

/-- The Bellman iterates of the concrete ordinary-root experiment with a
high atom approximate the normalized critical continuation, uniformly in m. -/
theorem first_world_euler {n m : ℕ} [NeZero n] (hm : m ≤ n)
    {p H : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hh : coordinate c 1 ≤ H) (hatom : p*H = 1/n) :
    |(bellman (replaceLaw ((curve hc h1).ordinary n) p H))^[m] 0 -
      continuation hc h1 ((m:ℝ)/n)| ≤
      (∫ s in Ioi 0, intensity hc h1 s ^ 2)/(2*n) +
      n*p*coordinate c 1 + generator hc h1 0 / n := by
  have hi : Integrable (fun x : ℝ => x) ((curve hc h1).ordinary n) := by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable (coordinate c 1)
    filter_upwards [(curve hc h1).supported n] with x hx
    simpa only [id_eq,Real.norm_eq_abs, abs_of_pos hx.1] using hx.2
  have hN : IntegrableOn (intensity hc h1) (Ioi 0) := by
    simpa using log_moment hc h1 1 one_ne_zero
  refine replacement_euler (Nat.pos_of_ne_zero (NeZero.ne n)) hm hi hN
    (log_moment hc h1 2 (by norm_num)) (fun _ hx => intensity_nonneg hc h1 hx)
    (fun _ hx => (curve hc h1).ordinary_tail n (G_positive hc h1 hx)) hp hatom
    (endpoint_pos hc h1).le hh ((curve hc h1).supported n |>.mono fun _ h => h.2)
    (fun _ hx => generator_tail hc h1 hx) (continuation_zero hc h1)
    (continuation_continuous hc h1).continuousOn (fun t _ => continuation_mem hc h1 t)
    (fun _ ht => continuation_deriv hc h1 hr ht) ?_ (fun _ _ => (generator_positive hc h1 _).le)
  intro s _ t _ hst
  exact generator_antitone hc h1 (continuation_mem hc h1 s)
    (continuation_mem hc h1 t) (continuation_mono hc h1 hst)

/-- The first world has a controlled known-law advantage over the target. -/
theorem first_world_gap {n : ℕ} [NeZero n] {p H : ℝ}
    (hp : p ∈ Icc (0:ℝ) 1) (hh : coordinate c 1 ≤ H) (hatom : p*H = 1/n) :
    let V := coordinate c 1
    let M := ∫ t in (0:ℝ)..V, 1-(curve hc h1).G t
    let P := (curve hc h1).world n hp ((endpoint_pos hc h1).le.trans hh)
    (bellman (replaceLaw ((curve hc h1).ordinary n) p H))^[n] 0 -
      c * P.expectedMaximum ≤
      (∫ s in Ioi 0, intensity hc h1 s ^ 2)/(2*n) + n*p*V +
        generator hc h1 0 / n + c*((M+1/2)/H) := by
  dsimp only
  have hH := (endpoint_pos hc h1).trans_le hh
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hprob : (n:ℝ)*p*H = 1 := by rw [mul_assoc,hatom]; field_simp
  have hm := ((curve hc h1).world_prophet n hp hH hh hprob).1
  have he := (abs_le.mp (first_world_euler hc h1 hr (m := n) (n := n) le_rfl hp hh hatom)).2
  rw [div_self hn, continuation_end hc h1 hr] at he
  simp only [mul_one,one_pow] at hm
  linarith only [he,critical hc h1,mul_le_mul_of_nonneg_left hm hc.le]

end HillKertz
end FreeOrder.Lower
