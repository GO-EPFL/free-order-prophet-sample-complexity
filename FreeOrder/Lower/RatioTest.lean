import FreeOrder.Lower.HKWorld
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import FreeOrder.Lower.FiniteObstruction
import FreeOrder.Statistics.Completion

/-! Finite, quantitative conversion of the two-law test to a minimax
ratio loss, before choosing the data-dependent learner. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model
open scoped Classical
namespace FreeOrder.Lower

theorem pair_ratio_test {n k : ℕ} (P₀ P₁ : Instance n)
    (hP₀ : P₀.HasPositiveFiniteMaximum) (hP₁ : P₁.HasPositiveFiniteMaximum)
    {μ₀ μ₁ : Measure ℝ} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hi₀ : ∀ i, P₀.law i = μ₀) (hi₁ : ∀ i, P₁.law i = μ₁)
    (J : Finset (Fin n)) {u ρ gap d r : ℝ}
    (hu : 0 < u) (hρ : 0 < ρ) (hgap : 0 ≤ gap) (hd : 0 < d)
    (hlow : ρ ≤ P₀.valuesLaw.real {x | ∀ i, x i ≤ u})
    (hinterior : ∀ j ∈ J, 2*u ≤ Plan.iidSchedule μ₀ n (j.val+1))
    (hsep : ∀ j ∈ J,
      gap ≤ Plan.iidSchedule μ₁ n (j.val+1) - Plan.iidSchedule μ₀ n (j.val+1))
    (hdens : ∀ j ∈ J, ∀ μ ∈ ({μ₀,μ₁} : Set (Measure ℝ)),
      ENNReal.ofReal d • volume.restrict (Ioc (Plan.iidSchedule μ₀ n (j.val+1))
        (Plan.iidSchedule μ₁ n (j.val+1))) ≤ μ)
    (L : Likelihood μ₀ μ₁ r)
    (hinfo : Real.exp ((n:ℝ)*(k+1)*r) ≤ 1 + (ρ/4)^2)
    {C a M : ℝ} (ha : 0 < a)
    (hM : P₀.expectedMaximum + P₁.expectedMaximum ≤ M)
    (hcost : ((bellman μ₀)^[n] 0 - C*P₀.expectedMaximum) +
      ((bellman μ₁)^[n] 0 - C*P₁.expectedMaximum) + a/(k+1)*M ≤
        min (u*(ρ/2)) (J.card * (d * (ρ/4 * (gap^2/4))))) :
    ∀ A : Learner n k, A.expectedReward P₀ ≤ (C - a / (k+1)) * P₀.expectedMaximum ∨
      A.expectedReward P₁ ≤ (C - a / (k+1)) * P₁.expectedMaximum := by
  intro A
  have h := two_law_test P₀ P₁ hP₀ hP₁ hi₀ hi₁ J hu hρ hgap hd hlow hinterior hsep
    hdens L hinfo A C
  by_contra! bad
  linarith only [h,hcost,bad.1,bad.2,
    mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ a/((k:ℝ)+1))]

theorem triangle_sum_floor {n k : ℕ} {u ρ c d h α : ℝ} (hn : 0 < (n:ℝ))
    (hu : 0 < u) (hr : 0 < ρ) (hc : 0 < c) (hd : 0 < d)
    (hh : 0 < h) (hα : 0 < α) (J : Finset (Fin n)) (hJ : c * n ≤ J.card) :
    min (u*(ρ/2)) (c*d*ρ*h^2*α^2/16) / (k+1) ≤
      min (u*(ρ/2)) (J.card * ((d/n) * (ρ/4 * ((h*(α/Real.sqrt (k+1)))^2/4)))) := by
  have hk : 0 < (k:ℝ)+1 := by positivity
  have hJ' := mul_le_mul_of_nonneg_right hJ
    (by positivity : 0 ≤ d/n * (ρ/4 * ((h*(α/Real.sqrt ((k:ℝ)+1)))^2/4)))
  apply le_min
  · refine (div_le_div_of_nonneg_right (min_le_left _ _) hk.le).trans
      (div_le_self (by positivity) (by linarith [(Nat.cast_nonneg (α:=ℝ) k)]))
  · refine (div_le_div_of_nonneg_right (min_le_right _ _) hk.le).trans (le_trans ?_ hJ')
    rw [mul_pow,div_pow,Real.sq_sqrt hk.le]
    apply le_of_eq
    field_simp
    ring

theorem info_of_scale {n k : ℕ} {r K α ρ : ℝ}
    (hn : 0 < (n:ℝ))
    (hr : r ≤ K*(α/Real.sqrt ((k:ℝ)+1))^2/n)
    (hmed : K*α^2 ≤ Real.log (1+(ρ/4)^2)) :
    Real.exp ((n:ℝ)*(k+1)*r) ≤ 1+(ρ/4)^2 := by
  have hk : 0 < (k:ℝ)+1 := by positivity
  rw [← Real.le_log_iff_exp_le (by positivity : (0:ℝ) < 1+(ρ/4)^2)]
  refine le_trans (mul_le_mul_of_nonneg_left hr (by positivity)) (le_trans ?_ hmed)
  rw [div_pow,Real.sq_sqrt hk.le]
  apply le_of_eq
  field_simp

/-- Convert the three finite analytic error bounds to a common constant
after fixing the perturbation amplitude. -/
theorem absorb_defects {T A B E α M n H k : ℝ}
    (hT : 0 < T) (hM : 0 < M)
    (hk : 0 < k) (hn : 0 < n) (hH : 0 < H)
    (hA : A * α^2 ≤ T/4)
    (hB' : 8 * E ≤ T * B) (hn' : B*k ≤ n) (hH' : B*k ≤ H) :
    A*(α/Real.sqrt k)^2 + E*(1/n+1/H) + (T/(2*M))/k*M ≤ T/k := by
  have hd (x : ℝ) (hx : 0 < x) (hx' : B*k ≤ x) : E*(1/x) ≤ (T/8)/k := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hx hk]
    linarith only [mul_le_mul_of_nonneg_right hB' hk.le,mul_le_mul_of_nonneg_left hx' hT.le]
  have ha : A*(α/Real.sqrt k)^2 ≤ (T/4)/k := by
    rw [div_pow,Real.sq_sqrt hk.le,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hA hk.le
  have he : (T/(2*M))/k*M = T/2/k := by field_simp
  rw [he,mul_add]
  have hb := hd n hn hn'
  have hc := hd H hH hH'
  have hsum : T/4/k + T/8/k + T/8/k + T/2/k = T/k := by ring
  linarith only [ha,hb,hc,hsum]

/-- A single choice of amplitude suffices for every sample count. -/
theorem amplitude_exists {δ K ρ : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hρ : 0 < ρ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ δ ∧ K*α^2 ≤ Real.log (1+(ρ/4)^2) := by
  have hlog : 0 < Real.log (1+(ρ/4)^2) :=
    Real.log_pos (lt_add_of_pos_right _ (by positivity))
  let x := Real.log (1+(ρ/4)^2)/K
  have hx : 0 < x := div_pos hlog hK
  refine ⟨min δ (Real.sqrt x),lt_min hδ (Real.sqrt_pos.mpr hx),min_le_left _ _,?_⟩
  rw [mul_comm,← le_div_iff₀ hK]
  exact (pow_le_pow_left₀ (le_min hδ.le (Real.sqrt_nonneg _)) (min_le_right _ _) 2).trans_eq
    (Real.sq_sqrt hx.le)

end FreeOrder.Lower
end


/-! A common interval of remaining times gives linearly many test ranks,
independently of the choice of precommitted order. -/
noncomputable section
namespace FreeOrder.Lower
open Set

theorem ranks_in_window {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {n : ℕ} (hn : 4 ≤ (b-a)*n) :
    ∃ J : Finset (Fin n), (b-a)/2 * n ≤ J.card ∧
      ∀ j ∈ J, (((n-(j.val+1):ℕ):ℝ)/n) ∈ Icc a b := by
  have hn' : 0 < (n:ℝ) := pos_of_mul_pos_right (by linarith : 0 < (b-a)*n)
    (sub_nonneg.mpr hab.le)
  have hbn : b*n < n := mul_lt_of_lt_one_left hn' hb
  have hb' : ⌊b*n⌋₊ < n := by
    exact_mod_cast (Nat.floor_le (by have := ha.trans hab; positivity : 0 ≤ b*n)).trans_lt hbn
  have ha' := Nat.ceil_lt_add_one (show 0 ≤ a*n by positivity)
  have hlow := Nat.lt_floor_add_one (b*n)
  have hlt : ⌈a*n⌉₊ ≤ ⌊b*n⌋₊ := by
    exact_mod_cast (show (⌈a*n⌉₊:ℝ) ≤ ⌊b*n⌋₊ from by linarith only [ha',hlow,hn])
  let i : Fin n := ⟨⌈a*n⌉₊,hlt.trans_lt hb'⟩
  let l : Fin n := ⟨⌊b*n⌋₊,hb'⟩
  let e : Fin n ↪ Fin n := Fin.revPerm.toEmbedding
  refine ⟨(Finset.Icc i l).map e,?_,?_⟩
  · rw [Finset.card_map,Fin.card_Icc]
    change _ ≤ ((⌊b*n⌋₊ + 1 - ⌈a*n⌉₊ : ℕ):ℝ)
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    linarith only [hn,hlow,ha']
  intro j hj
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hj
  have hrev : n - ((e t).val+1) = t.val := by
    change n - (n - (t.val+1)+1) = t.val
    omega
  rw [hrev]
  obtain ⟨ht₀,ht₁⟩ := Finset.mem_Icc.mp ht
  rw [Set.mem_Icc,le_div_iff₀ hn',div_le_iff₀ hn']
  exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast (show ⌈a*n⌉₊ ≤ t.val from ht₀)),
    le_trans (by exact_mod_cast (show t.val ≤ ⌊b*n⌋₊ from ht₁))
      (Nat.floor_le (by have := ha.trans hab; positivity))⟩

theorem continuation_window {v : ℝ → ℝ} {V : ℝ} (hV : 0 < V) (h0 : v 0 = 0)
    (h1 : v 1 = V) (hc : ContinuousOn v (Icc 0 1)) (hm : Monotone v) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      ∀ u ∈ Icc a b, v u ∈ Icc (V/4) (V/2) := by
  have h := intermediate_value_Icc zero_le_one hc
  obtain ⟨a,_,he⟩ := h (show V/4 ∈ Icc (v 0) (v 1) by rw [h0,h1]; constructor <;> linarith)
  obtain ⟨b,_,hf⟩ := h (show V/2 ∈ Icc (v 0) (v 1) by rw [h0,h1]; constructor <;> linarith)
  have ha' : 0 < a := lt_of_not_ge fun e => by linarith only [hm e,he,h0,hV]
  have hb' : b < 1 := lt_of_not_ge fun e => by linarith only [hm e,hf,h1,hV]
  have hab : a < b := lt_of_not_ge fun e => by linarith only [hm e,he,hf,hV]
  exact ⟨a,b,ha',hab,hb',fun _ hu => ⟨he.symm.trans_le (hm hu.1),(hm hu.2).trans_eq hf⟩⟩

theorem separated_decisions {V t₀ t₁ θ u : ℝ} (hV : 0 < V)
    (ht : u ∈ Icc (V/4) (V/2)) (hθ : θ ∈ Icc (0:ℝ) (1/4))
    (h₀ : |t₀-u| ≤ V*θ/16) (h₁ : |t₁-(1+θ)*u| ≤ V*θ/16) :
    V/8 ≤ t₀ ∧ V/8*θ ≤ t₁-t₀ ∧ t₁ ≤ 3*V/4 := by
  obtain ⟨h0a,h0b⟩ := abs_le.mp h₀
  obtain ⟨h1a,h1b⟩ := abs_le.mp h₁
  have hlow := mul_le_mul_of_nonneg_left ht.1 hθ.1
  have hup := mul_le_mul_of_nonneg_left ht.2 hθ.1
  have hs := mul_le_mul_of_nonneg_left hθ.2 hV.le
  exact ⟨by linarith only [ht.1,h0a,hs,hV],by linarith only [h1a,h0b,hlow],
    by linarith only [hs,hup,ht.2,h1b,hV]⟩

end FreeOrder.Lower
end