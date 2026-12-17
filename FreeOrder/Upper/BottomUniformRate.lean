import FreeOrder.Upper.BottomUniform

/-! The explicit probability of a bad group estimate is polynomial in
the logarithmic envelope and quadratic in the inverse sample count. -/
open MeasureTheory Set FreeOrder.Model Filter
open scoped Classical Topology
noncomputable section
namespace FreeOrder.Upper.Grouping
variable {n k : ℕ} {L : ℝ}

def mesh (L : ℝ) := 1 / (9*L^7)

theorem mesh_pos (hL : 1 ≤ L) : 0 < mesh L := by
  have h := zero_lt_one.trans_le hL
  unfold mesh
  positivity

theorem group_failure_rate (P : Instance n) (J : Finset (Fin n)) (hp : P.positiveCount ≤ L)
    (hL : 1 ≤ L) (hJ : (J.card:ℝ) ≤ 2*L^5) (hk : 1 ≤ k) :
    (P.reservoirLaw k).real (groupedFailure P J L (mesh_pos hL)) ≤
      2000000*L^43/k^2 := by
  have hLp := zero_lt_one.trans_le hL
  have hn : (0:ℝ) < k := by exact_mod_cast hk
  have hd := mesh_pos hL
  have h₁ : (J.card:ℝ)+1 ≤ 3*L^5 := by
    linarith only [hJ,one_le_pow₀ hL (n:=5)]
  have h₂ : L/mesh L+2 ≤ 11*L^8 := by
    rw [mesh,one_div,div_inv_eq_mul]
    linarith only [one_le_pow₀ hL (n:=8)]
  have h₃ : L+3*L^2 ≤ 4*L^2 := by nlinarith
  refine (grouped_bound P J hp hd hk).2.trans ?_
  refine (mul_le_mul h₁ (mul_le_mul h₂
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₃
      (by positivity : 0 ≤ (k:ℝ)^2*(mesh L)^4)) (by norm_num)) (by positivity) (by positivity))
      (by positivity) (by positivity)).trans ?_
  unfold mesh
  field_simp
  nlinarith

theorem group_error_rate (P : Instance n) (J : Finset (Fin n)) (hp : P.positiveCount ≤ L)
    (hL : 1 ≤ L) (hJ : (J.card:ℝ) ≤ 2*L^5)
    (y : Reservoir n k) (hy : y ∉ groupedFailure P J L (mesh_pos hL))
    (A : Fin n → Set ℝ) (hA : ∀ i ∈ J, PositiveCut (A i)) (B : Set ℝ) (hB : PositiveCut B) :
    (∑ i ∈ J, |estimate {i} y (A i) - groupMass P {i} (A i)|) +
     |estimate Jᶜ y B - groupMass P Jᶜ B| ≤ 1/L^2 := by
  have hLp := zero_lt_one.trans_le hL
  have h₁ : (J.card:ℝ)+1 ≤ 3*L^5 := by
    linarith only [hJ,one_le_pow₀ hL (n:=5)]
  refine (grouped_cuts P J hp (mesh_pos hL) y hy A hA B hB).trans ?_
  exact (mul_le_mul_of_nonneg_right h₁ (mul_nonneg (by norm_num) (mesh_pos hL).le)).trans_eq
    (by unfold mesh; field_simp; ring)

theorem eventually_group_failure {K : ℝ} (_hK : 0 < K) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℝ, 1 ≤ L → L ≤ K*Real.log k →
      2000000*L^43/(k:ℝ)^2 ≤ 1/(k:ℝ) := by
  have ht : Tendsto (fun k : ℕ => 2000000*K^43 * (Real.log k^43 / (k:ℝ)))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 43 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_def,one_mul,add_zero,mul_zero] using h.const_mul (2000000*K^43)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (gt_mem_nhds zero_lt_one)] with k hk ht'
  intro L hL hLK
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  have he : 2000000*K^43 * (Real.log k^43 / (k:ℝ)) < 1 := ht'
  rw [← mul_div_assoc,div_lt_one hkp] at he
  have hu := pow_le_pow_left₀ (zero_le_one.trans hL) hLK 43
  rw [mul_pow] at hu
  rw [div_le_div_iff₀ (by positivity) hkp,one_mul,sq]
  exact mul_le_mul_of_nonneg_right (by linarith only [hu,he]) hkp.le

theorem simultaneous_group_estimates {K : ℝ} (hK : 0 < K) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (P : Instance n) (J : Finset (Fin n)) (L : ℝ),
    P.positiveCount ≤ L → 1 ≤ L → L ≤ K*Real.log k → (J.card:ℝ) ≤ 2*L^5 →
    ∃ F : Set (Reservoir n k), MeasurableSet F ∧ (P.reservoirLaw k).real F ≤ 1/k ∧
      ∀ y ∉ F, ∀ (A : Fin n → Set ℝ), (∀ i ∈ J, PositiveCut (A i)) →
      ∀ B : Set ℝ, PositiveCut B →
      (∑ i ∈ J, |estimate {i} y (A i) - groupMass P {i} (A i)|) +
        |estimate Jᶜ y B - groupMass P Jᶜ B| ≤ 1/L^2 := by
  filter_upwards [eventually_ge_atTop 1,eventually_group_failure hK] with k hk hfail
  intro n P J L hp hL hLK hJ
  exact ⟨groupedFailure P J L (mesh_pos hL),(grouped_bound P J hp (mesh_pos hL) hk).1,
    (group_failure_rate P J hp hL hJ hk).trans (hfail L hL hLK),
    fun y hy A hA B hB => group_error_rate P J hp hL hJ y hy A hA B hB⟩

end FreeOrder.Upper.Grouping
end
