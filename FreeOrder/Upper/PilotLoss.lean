import FreeOrder.Upper.CutoffMesh
import FreeOrder.Upper.ThresholdLoss

/-! Actual loss of the scaled pilot rule. The estimate is simultaneous
in cutoff, rate and multiplier, so all three may depend on the pilot. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Pooling
variable {n k : ℕ} {P : Instance n} {y : Reservoir n k} {a b θ : ℝ}

def deployedLoss (P : Instance n) (y : Reservoir n k) (a b θ : ℝ) :=
  ∑ i, ∫ u in Icc (0:ℝ) 1, ∫ x, actionLoss
    (threshold (censored P a).tailCount b (1-u))
    (θ * threshold (empiricalTail y a) b (1-u)) x ∂(censored P a).law i

def relativeDeviation (P : Instance n) (y : Reservoir n k) (b θ : ℝ) :=
  |θ| * (3 * pilotError P y)/b + |θ-1|

theorem flow_speed {N : ℝ → ℝ} (hN : IntegrableOn N (Ioi 0)) (hn : ∀ x, 0 ≤ N x)
    (hb : 0 < b) {u t : ℝ} (h : u ≤ t) :
    b*(t-u) ≤ threshold N b t - threshold N b u := by
  obtain ⟨hv,_,_,_,hd⟩ := threshold_flow hN hn hb
  rcases h.eq_or_lt with h'|h'
  · simp [h']
  obtain ⟨z,_,he⟩ := exists_hasDerivAt_eq_slope (threshold N b)
    (fun x => comparisonRate N b (threshold N b x)) h' hv.continuousOn (fun x _ => hd x)
  exact (le_div_iff₀ (sub_pos.mpr h')).mp ((rate_lower hn b _).trans_eq he)

theorem simultaneous_loss [NeZero k] (P : Instance n)
    (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    ∀ᵐ y ∂P.reservoirLaw k, ∀ a ≥ 0, ∀ b > 0, ∀ θ : ℝ,
      relativeDeviation P y b θ ≤ 1/2 →
      deployedLoss P y a b θ ≤ (8*(relativeDeviation P y b θ)^2/b)*P.totalFirstMoment := by
  filter_upwards [simultaneous_transfer P hP] with y he a ha b hb θ hrel
  let M := (censored P a).tailCount
  let N := empiricalTail y a
  let v := fun u => threshold M b (1-u)
  let v' := fun u => θ * threshold N b (1-u)
  have hB := censored_bounded P a hP
  have hM := tail_supported (censored P a) hB
  have hm := (censored P a).tailCount_nonnegative
  obtain ⟨hvc,_,hv0,_,_⟩ := threshold_flow hM hm hb
  have hv : Measurable v := hvc.measurable.comp (measurable_const.sub measurable_id)
  have hv' : Measurable v' := measurable_const.mul
    ((threshold_flow (empirical_integrable y a) (empirical_nonneg y a) hb).1.measurable.comp
      (measurable_const.sub measurable_id))
  have hspeed (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1)
      (hts : t ≤ s) : b*(s-t) ≤ v t - v s := by
    have hh := flow_speed hM hm hb (sub_le_sub_left hts 1)
    rw [show 1-t-(1-s) = s-t by ring] at hh
    exact hh
  have hd : 0 ≤ 3*pilotError P y := mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |v' t - v t| ≤ relativeDeviation P y b θ * v t := by
    have hl := flow_speed hM hm hb (sub_nonneg.mpr ht.2)
    rw [hv0,sub_zero,sub_zero] at hl
    have herr := (he _ ha _ hb).2 (1-t)
      ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    rw [mul_comm (3*pilotError P y)] at herr
    exact multiplier_relative_error ht.2 hb hd hl herr
  have hn : 0 ≤ relativeDeviation P y b θ := by unfold relativeDeviation; positivity
  unfold deployedLoss Instance.totalFirstMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hν : ∀ᵐ x ∂(censored P a).law i, x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [(censored P a).nonnegative i,hB i] with x hx hx'
    exact ⟨hx,hx'⟩
  exact (actionLoss_aggregate _ hν hv hv' hb hspeed hbound hn hrel).trans
    (mul_le_mul_of_nonneg_left (moment_censored_le P a i hP) (by positivity))

theorem simultaneous_loss_quadratic [NeZero k] (P : Instance n)
    (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    ∀ᵐ y ∂P.reservoirLaw k, ∀ a ≥ 0, ∀ b > 0, ∀ θ : ℝ, |θ| ≤ 2 →
      relativeDeviation P y b θ ≤ 1/2 →
      deployedLoss P y a b θ ≤
        (8/b) * (72*(pilotError P y)^2 / b^2 + 2*(θ-1)^2)*P.totalFirstMoment := by
  filter_upwards [simultaneous_loss P hP] with y he a ha b hb θ ht hrel
  have hm : 0 ≤ P.totalFirstMoment := P.expectedMaximum_nonnegative.trans
    (P.expectedMaximum_le_totalFirstMoment (P.integrable_maximum_of_bounded hP))
  have hh : 0 ≤ pilotError P y := integral_nonneg fun _ => abs_nonneg _
  have hd : (relativeDeviation P y b θ)^2 ≤ 72*(pilotError P y)^2 / b^2 + 2*(θ-1)^2 := by
    unfold relativeDeviation
    have hu := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 3*pilotError P y)) hb.le
    refine (pow_le_pow_left₀ (by positivity) (add_le_add hu (le_refl |θ-1|)) 2).trans ?_
    have hs := sq_nonneg (2*(3*pilotError P y)/b - |θ-1|)
    have hr : 72*(pilotError P y)^2 / b^2 = 2*(2*(3*pilotError P y)/b)^2 := by ring
    rw [hr]
    linarith only [hs,sq_abs (θ-1)]
  refine (he a ha b hb θ hrel).trans (mul_le_mul_of_nonneg_right ?_ hm)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hb.le

end FreeOrder.Upper.Pooling
end
