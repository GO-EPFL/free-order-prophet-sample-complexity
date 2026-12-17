import FreeOrder.FullInfo.Bonus

/-! A deterministic split found by averaging over independent Bernoulli
choices. Each retained label is charged only for earlier positive offers. -/
noncomputable section
open Finset
namespace FreeOrder.FullInfo.Split
variable {I : Type*} [Fintype I] [DecidableEq I] {r : ℝ}

def weight (r : ℝ) (s : Finset I) := (∏ _i ∈ s, r) * ∏ _j ∈ sᶜ, (1-r)

def pick (s : Finset I) (i : I) : ℝ := if i ∈ s then 1 else 0

theorem weighted_product (r : ℝ) (f : I → ℝ) :
    ∑ s : Finset I, weight r s * (∏ i ∈ s, f i) = ∏ i, (r*f i + (1-r)) := by
  rw [Fintype.prod_add (fun i => r*f i) (fun _ => 1-r)]
  refine sum_congr rfl fun s _ => ?_
  rw [weight,prod_mul_distrib]
  ring

theorem weight_sum (r : ℝ) : ∑ s : Finset I, weight r s = 1 := by
  simpa using weighted_product r (fun _ : I => 1)

theorem single (r : ℝ) (i : I) :
    ∑ s : Finset I, weight r s * pick s i = r := by
  have h := weighted_product r (fun j => if i = j then (0:ℝ) else 1)
  have hs (s : Finset I) :
      (∏ j ∈ s, if i = j then (0:ℝ) else 1) = 1 - pick s i := by
    by_cases hi : i ∈ s <;> simp [pick,hi]
  have he (j : I) : r*(if i = j then (0:ℝ) else 1) + (1-r) =
      if i = j then 1-r else 1 := by split <;> ring
  simp only [hs,he,prod_ite_eq,mem_univ,if_true,mul_sub,mul_one,sum_sub_distrib,
    weight_sum] at h
  linarith only [h]

theorem pair (r : ℝ) {i j : I} (hne : i ≠ j) :
    ∑ s : Finset I, weight r s * (pick s i * pick s j) = r^2 := by
  let f := fun t : I => if i = t then (0:ℝ) else 1
  let g := fun t : I => if j = t then (0:ℝ) else 1
  have h := weighted_product r (fun t => f t * g t)
  have hs (s : Finset I) : (∏ t ∈ s, f t * g t) = (1-pick s i)*(1-pick s j) := by
    rw [prod_mul_distrib]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [f,g,pick,hi,hj]
  have he (t : I) : r*(f t*g t)+(1-r) =
      (if i=t then 1-r else 1)*(if j=t then 1-r else 1) := by
    by_cases hi : i=t
    · subst t; simp [f,g,Ne.symm hne]
    by_cases hj : j=t <;> simp [hi,hj,f,g]
  have hex (s : Finset I) :
      weight r s * ((1-pick s i)*(1-pick s j)) = weight r s - weight r s * pick s i -
      weight r s * pick s j + weight r s * (pick s i * pick s j) := by ring
  simp only [hs,hex,he,prod_mul_distrib,prod_ite_eq,mem_univ,if_true,
    sum_add_distrib,sum_sub_distrib,weight_sum,single] at h
  linarith only [h]

def gain (s : Finset I) (m p : I → ℝ) :=
  ∑ i, pick s i * m i * (1 - ∑ j ∈ univ.erase i, pick s j * p j)

def charge (s : Finset I) (w : I → ℝ) := ∑ i, pick s i * w i

theorem avg_charge (r : ℝ) (w : I → ℝ) :
    ∑ s : Finset I, weight r s * charge s w = r * ∑ i, w i := by
  unfold charge
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [← mul_assoc, ← sum_mul,single]

theorem avg_gain (r : ℝ) (m p : I → ℝ) :
    ∑ s : Finset I, weight r s * gain s m p =
      ∑ i, r*m i*(1-r*∑ j ∈ univ.erase i, p j) := by
  unfold gain
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have he (s : Finset I) : weight r s * (pick s i*m i*(1-∑ j ∈ univ.erase i, pick s j*p j)) =
      weight r s*pick s i*m i -
      ∑ j ∈ univ.erase i, weight r s*(pick s i*pick s j)*(m i*p j) := by
    rw [mul_sub,mul_one,mul_sub,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · ring
    exact sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [sum_sub_distrib,← sum_mul,single,sum_comm]
  have he' (j : I) (hj : j ∈ univ.erase i) :
      ∑ s : Finset I, weight r s*(pick s i*pick s j)*(m i*p j) = r^2*(m i*p j) := by
    rw [← sum_mul,pair r (Ne.symm (mem_erase.mp hj).1)]
  rw [sum_congr rfl he',← mul_sum,← mul_sum,← mul_sum]
  ring

theorem weight_nonneg (hr : r ∈ Set.Icc (0:ℝ) 1) (s : Finset I) : 0 ≤ weight r s :=
  mul_nonneg (prod_nonneg fun _ _ => hr.1) (prod_nonneg fun _ _ => sub_nonneg.mpr hr.2)

theorem avg_gain_lower (hr : r ∈ Set.Icc (0:ℝ) 1) (m p : I → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hp : ∀ i, 0 ≤ p i) (hhalf : r * ∑ i, p i ≤ 1/2) :
    r/2 * ∑ i, m i ≤ ∑ s : Finset I, weight r s * gain s m p := by
  rw [avg_gain,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : r * (∑ j ∈ univ.erase i, p j) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun j _ _ => hp j)) hr.1).trans hhalf
  linarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-r*(∑ j ∈ univ.erase i, p j)
    by linarith only [h]) (mul_nonneg hr.1 (hm i))]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Nonempty I] {X : I → Ω → ℝ}
open Cert.Order

def mainOffers (X : I → Ω → ℝ) (s : Finset I) (i : I) (w : Ω) := if i ∈ s then 0 else X i w

omit [Nonempty I] [Fintype I] [IsProbabilityMeasure μ] in
lemma main_integrable (hi : ∀ i, Integrable (X i) μ) (s : Finset I) (i : I) :
    Integrable (mainOffers X s i) μ := by
  unfold mainOffers
  by_cases h : i ∈ s
  · simp [h]
  · simpa [h] using hi i

omit [IsProbabilityMeasure μ] in
lemma main_retained (hr : r ∈ Set.Icc (0:ℝ) 1) (hi : ∀ i, Integrable (X i) μ) :
    (1-r)*(∫ w, prophet X w ∂μ) ≤
      ∑ s : Finset I, weight r s * (∫ w, prophet (mainOffers X s) w ∂μ) := by
  have he (s : Finset I) := (prophetInt (main_integrable hi s)).const_mul (weight r s)
  rw [← integral_const_mul]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun s _ => he s)]
  refine integral_mono ((prophetInt hi).const_mul _) (integrable_finsetSum _ (fun s _ => he s)) ?_
  intro w
  obtain ⟨i,_,hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => X i w)
  have hx : prophet X w = X i w := by rw [prophet,Finset.sup'_apply]; exact hw
  have hpoint (s : Finset I) : (1-pick s i)*X i w ≤ prophet (mainOffers X s) w := by
    refine le_trans ?_ (show mainOffers X s i w ≤ prophet (mainOffers X s) w by
      rw [prophet,Finset.sup'_apply]; exact Finset.le_sup' (fun j => mainOffers X s j w) (mem_univ _))
    by_cases h : i ∈ s <;> simp [mainOffers,pick,h]
  have h := sum_le_sum (s:=univ) (fun s _ => mul_le_mul_of_nonneg_left (hpoint s) (weight_nonneg hr s))
  simp only [← mul_assoc,mul_sub,mul_one,← sum_mul,sum_sub_distrib,weight_sum,single] at h
  change (1-r)*prophet X w ≤ _
  rw [hx]
  exact h

end FreeOrder.FullInfo.Split
end
