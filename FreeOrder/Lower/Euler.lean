import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Nonexpansive Bellman recursion and a telescoping continuous comparison

The generator in the lower-bound construction can have unbounded derivative
at zero. The comparison uses only monotonicity of the speed along the curve.
-/
noncomputable section
open MeasureTheory Set

namespace FreeOrder.Lower

/-- One-step stopping value with a deterministic fallback. -/
def bellman (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x, max x t ∂μ

theorem bellman_nonexpansive (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ => x) μ) (s t : ℝ) :
    |bellman μ s - bellman μ t| ≤ |s - t| := by
  have hi (u : ℝ) : Integrable (fun x : ℝ => max x u) μ :=
    hμ.sup (integrable_const u)
  unfold bellman
  rw [← integral_sub (hi s) (hi t)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hbound (x : ℝ) : |max x s - max x t| ≤ |s - t| := by
    have h₁ := le_abs_self (s - t)
    have h₂ := neg_le_abs (s - t)
    have h₃ := abs_nonneg (s - t)
    rcases le_total x s with hxs | hsx <;>
      rcases le_total x t with hxt | htx
    · rw [max_eq_right hxs, max_eq_right hxt]
    · rw [max_eq_right hxs, max_eq_left htx]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [max_eq_left hsx, max_eq_right hxt]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [max_eq_left hsx, max_eq_left htx, sub_self, abs_zero]
      exact h₃
  simpa using integral_mono ((hi s).sub (hi t)).abs
    (integrable_const (μ := μ) |s - t|) hbound

/-- A decreasing speed bounds the increment between its endpoint rectangles. -/
theorem speed_increment {v speed : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hv : ContinuousOn v (Icc a b))
    (hder : ∀ x ∈ Ioo a b, HasDerivAt v (speed x) x)
    (hs : AntitoneOn speed (Icc a b)) :
    speed b * (b-a) ≤ v b - v a ∧ v b - v a ≤ speed a * (b-a) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope v speed hab hv hder
  have hcc : c ∈ Icc a b := Ioo_subset_Icc_self hc
  have hac := hs (left_mem_Icc.mpr hab.le) hcc hc.1.le
  have hcb := hs hcc (right_mem_Icc.mpr hab.le) hc.2.le
  rw [he] at hac hcb
  exact ⟨(le_div_iff₀ (sub_pos.mpr hab)).mp hcb, (div_le_iff₀ (sub_pos.mpr hab)).mp hac⟩

/-- Local update defects accumulate additively and the speed differences telescope. -/
theorem mesh_comparison {T : ℝ → ℝ} {z y s : ℕ → ℝ} {n : ℕ} {step defect : ℝ}
    (hT : ∀ x y, |T x - T y| ≤ |x - y|)
    (hz : ∀ i < n, z (i+1) = T (z i)) (hinit : z 0 = y 0)
    (hstep : ∀ i < n, s (i+1)*step ≤ y (i+1)-y i ∧ y (i+1)-y i ≤ s i*step)
    (hdef : ∀ i < n, |T (y i) - (y i + s i*step)| ≤ defect)
    (m : ℕ) (hm : m ≤ n) :
    |z m - y m| ≤ m * defect + (s 0 - s m)*step := by
  induction m with
  | zero => simp [hinit]
  | succ m ih =>
    have hmn : m < n := hm
    have hprev := ih hmn.le
    obtain ⟨hl, hu⟩ := hstep m hmn
    have hloss : |y m + s m*step - y (m+1)| ≤ (s m - s (m+1))*step := by
      rw [abs_of_nonneg (by linarith : 0 ≤ y m + s m * step - y (m+1)), sub_mul]
      linarith
    rw [hz m hmn, Nat.cast_succ]
    refine (abs_sub_le _ (T (y m)) _).trans ?_
    refine (add_le_add (hT (z m) (y m) |>.trans hprev)
      ((abs_sub_le _ (y m + s m*step) _).trans (add_le_add (hdef m hmn) hloss))).trans ?_
    exact le_of_eq (by ring)

/-- The discrete update need only approximate the generator on the reference curve. -/
theorem bellman_euler {n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable (fun x : ℝ => x) μ)
    {g v : ℝ → ℝ} (h0 : v 0 = 0) (hv : ContinuousOn v (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt v (g (v t)) t)
    (hs : AntitoneOn (fun t => g (v t)) (Icc 0 1))
    (hg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g (v t))
    {defect : ℝ} (hδ : 0 ≤ defect)
    (hlocal : ∀ t ∈ Icc (0:ℝ) 1, |bellman μ (v t) - (v t + g (v t) / n)| ≤ defect) :
    |(bellman μ)^[m] 0 - v ((m:ℝ) / n)| ≤ n * defect + g 0 / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hmesh (i : ℕ) (hi : i ≤ n) : (i:ℝ)/n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast hi)⟩
  let y (i : ℕ) := v ((i:ℝ)/n)
  let s (i : ℕ) := g (y i)
  have steps (i : ℕ) (hi : i < n) :
      s (i+1) * (1/(n:ℝ)) ≤ y (i+1) - y i ∧ y (i+1) - y i ≤ s i * (1/(n:ℝ)) := by
    have hlt : (i:ℝ)/n < ((i+1:ℕ):ℝ)/n := by
      exact (div_lt_div_iff_of_pos_right hn').mpr (by norm_num)
    have hsub := Icc_subset_Icc (hmesh i hi.le).1 (hmesh (i+1) hi).2
    have hst := speed_increment hlt (hv.mono hsub)
      (fun t ht => hd t ⟨lt_of_le_of_lt (hmesh i hi.le).1 ht.1,
        lt_of_lt_of_le ht.2 (hmesh (i+1) hi).2⟩) (hs.mono hsub)
    rw [show ((i+1:ℕ):ℝ)/n - (i:ℝ)/n = 1/(n:ℝ) by push_cast; ring] at hst
    exact hst
  have local' (i : ℕ) (hi : i < n) :
      |bellman μ (y i) - (y i + s i * (1/(n:ℝ)))| ≤ defect := by
    simpa only [y, s, mul_one_div] using hlocal _ (hmesh i hi.le)
  have hcomp := mesh_comparison (z := fun i => (bellman μ)^[i] 0)
    (bellman_nonexpansive μ hμ)
    (fun i _ => Function.iterate_succ_apply' _ i _) (by simp [y, h0])
    steps local' m hm
  refine hcomp.trans (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hδ) ?_)
  simp only [s, y, Nat.cast_zero, zero_div, h0, mul_one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ (hg _ (hmesh m hm))) hn'.le

end FreeOrder.Lower
