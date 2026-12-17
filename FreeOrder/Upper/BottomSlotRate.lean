import FreeOrder.Upper.BottomSlotBounds
import FreeOrder.Upper.BottomGrouping

/-! The slot construction at the actual grouping scale. Surplus of order
1/L dominates the transfer errors, even with the extra factor L in
the reward bound. -/
open MeasureTheory Set FreeOrder.Model
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots
variable {n m : ℕ} {L C : ℝ}

def privateIndex (J : Finset (Fin n)) (N : ℕ) [NeZero N] (i : Fin n) : Fin (J.card+N) :=
  if hi : i ∈ J then Fin.castAdd N ((J.orderIsoOfFin rfl).symm ⟨i,hi⟩)
  else Fin.natAdd J.card 0

def common (J : Finset (Fin n)) (N : ℕ) : Finset (Fin (J.card+N)) :=
  Finset.univ.image (Fin.natAdd J.card)

lemma common_size (J : Finset (Fin n)) (N : ℕ) : (common J N).card = N := by
  have he : Function.Injective (Fin.natAdd J.card : Fin N → Fin (J.card+N)) := by
    intro a b hab
    apply Fin.ext
    have hh : J.card + a.val = J.card+b.val := congrArg Fin.val hab
    omega
  rw [common,Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]

lemma placement_exists (J : Finset (Fin n)) (N : ℕ) [NeZero N] :
    Set.InjOn (privateIndex J N) ↑J ∧
    (∀ i ∈ J, privateIndex J N i ∉ common J N) ∧ (common J N).Nonempty := by
  refine ⟨?_,?_,Finset.card_pos.mp ((common_size J N).symm ▸ Nat.pos_of_ne_zero (NeZero.ne N))⟩
  · intro i hi j hj h
    have hi' : i ∈ J := hi
    have hj' : j ∈ J := hj
    simp only [privateIndex,dif_pos hi',dif_pos hj',Fin.castAdd_inj] at h
    exact congrArg Subtype.val ((J.orderIsoOfFin rfl).symm.injective h)
  intro i hi hh
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hh
  rw [privateIndex,dif_pos hi] at ht
  have he := congrArg Fin.val ht
  have hl := ((J.orderIsoOfFin rfl).symm ⟨i,hi⟩).isLt
  change J.card + t.val = ((J.orderIsoOfFin rfl).symm ⟨i,hi⟩).val at he
  omega

lemma private_mean (J : Finset (Fin n)) (N : Finset (Fin m)) (u : Fin n → Fin m)
    (P : Instance n) (hu : Set.InjOn u ↑J) (hsep : ∀ i ∈ J, u i ∉ N)
    (hM : ∀ j, slotMass P (place J N u) j ≤ 1) (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1)
    (i : Fin n) (hi : i ∈ J) :
    (∫ x, x ∂(auxiliary P (place J N u) hM).law (u i)) = ∫ x, x ∂P.law i := by
  rw [slot_means P _ hM hb, Finset.sum_eq_single i]
  · rw [place_kept J N u hi,if_pos rfl,one_mul]
  · intro j _ hj
    by_cases hj' : j ∈ J
    · rw [place_kept J N u hj',if_neg (fun h => hj (hu hj' hi h)),zero_mul]
    rw [place_rare J N u hj',if_neg (hsep _ hi),zero_mul]
  simp

lemma numeric_losses (hL : 1 ≤ L) (hN : L^8 ≤ (m:ℝ)) :
    (2/L^4*L/2+L/m)*L ≤ 2/L^2 ∧
    2/L^4*L/2+L/m ≤ 2/L^2 ∧ L^2/m/2 ≤ 1/L^2 ∧ 2/L^4*L/2 ≤ 1/L^2 := by
  have hpos := zero_lt_one.trans_le hL
  have hs := div_le_div_of_nonneg_left hpos.le (by positivity : 0 < L^8) hN
  have hr := div_le_div_of_nonneg_left (sq_nonneg L) (by positivity : 0 < L^8) hN
  have hhead : 2/L^4*L/2 ≤ 1/L^2 := by field_simp; linarith
  have hh : (2/L^4*L/2 + L/m)*L ≤ 2/L^2 := by
    refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl hs) hpos.le).trans ?_
    field_simp
    linarith only [pow_le_pow_right₀ hL (by decide : 1 ≤ 4),one_le_pow₀ hL (n:=4)]
  have hm0 : 0 ≤ 2/L^4*L/2 + L/m := by positivity
  refine ⟨hh,(le_mul_of_one_le_right hm0 hL).trans hh,?_,hhead⟩
  refine (div_le_div_of_nonneg_right hr (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  field_simp
  linarith only [one_le_pow₀ hL (n:=4)]

theorem grouped_transfer (P : Instance n) (J : Finset (Fin n))
    (hp : P.positiveCount ≤ L) (hL : 1 ≤ L) (hτ : ∀ i ∉ J, (P.law i).real (Ioi 0) ≤ 2/L^4)
    (N : ℕ) [NeZero N] (hN : L^8 ≤ (N:ℝ)) (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    let u := privateIndex J N
    let S := common J N
    let μ := place J S u
    (∀ i, IsProbabilityMeasure (μ i)) ∧
    ∃ Q : Instance (J.card+N), (∀ s, ∀ᵐ x ∂Q.law s, x ≤ 1) ∧
      Q.totalFirstMoment = P.totalFirstMoment ∧ Q.positiveCount = P.positiveCount ∧
      (∀ i ∈ J, (∫ x, x ∂Q.law (u i)) = ∫ x, x ∂P.law i) ∧
      |P.expectedMaximum-Q.expectedMaximum| ≤ 1/L^2 ∧
      (∀ R : Rule (J.card+N),
        let π := (schedule (n:=n) R).plan
        let σ := (baseSchedule R).plan
        σ.payoff Q (Measure.dirac ()) - 2/L^2 ≤ π.payoff P (Measure.pi μ) ∧
        ∀ i, (if i ∈ J then σ.reachProbability Q (Measure.dirac ()) (u i)
              else (∑ s ∈ S, σ.reachProbability Q (Measure.dirac ()) s)/N) - 2/L^2 ≤
             π.reachProbability P (Measure.pi μ) i) := by
  intro u S μ
  obtain ⟨hi,he,hs⟩ := placement_exists J N
  have hcard : S.card = N := common_size J N
  haveI hprob : ∀ i, IsProbabilityMeasure (μ i) := place_probability J S u hs
  have hlu : L ≤ (S.card:ℝ) := by
    rw [hcard]
    exact (show L ≤ L^8 by simpa using pow_le_pow_right₀ hL (by decide : 1 ≤ 8)).trans hN
  have hM := (slot_bounds J S u P hi he hs hp hlu).1
  let Q := auxiliary P μ hM
  obtain ⟨htotal,hcount⟩ := preserved_moments P μ hM hb
  refine ⟨hprob,Q,auxiliary_bounded P μ hM hb,htotal,hcount,private_mean J S u P hi he hM hb,?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := transfer_maximum J S u P hi he hs hp hlu (by positivity : 0 ≤ 2/L^4) hτ hb
    change Q.expectedMaximum - P.expectedMaximum ≤ L^2 / S.card / 2 at h₂
    rw [hcard] at h₂
    obtain ⟨_,_,h₃,h₄⟩ := numeric_losses hL hN
    exact abs_sub_le_iff.mpr ⟨h₁.trans h₄,h₂.trans h₃⟩
  intro R π σ
  obtain ⟨h₁,h₂⟩ := transfer_plan J S u P R hi he hs hp hlu (by positivity : 0 ≤ 2/L^4) hτ hb
  obtain ⟨h₃,h₄,_⟩ := numeric_losses hL hN
  change σ.payoff Q (Measure.dirac ()) - (2/L^4*L/2+L/S.card)*L ≤ π.payoff P (Measure.pi μ) at h₁
  change ∀ i, (∑ s, w μ i s*σ.reachProbability Q (Measure.dirac ()) s) -
    (2/L^4*L/2+L/S.card) ≤ π.reachProbability P (Measure.pi μ) i at h₂
  rw [hcard] at h₁ h₂
  refine ⟨(sub_le_sub le_rfl h₃).trans h₁,?_⟩
  intro i
  have ht := h₂ i
  rw [show (∑ s, w μ i s*σ.reachProbability Q (Measure.dirac ()) s) = _ from weighted_reach J S u _ i,hcard] at ht
  exact (sub_le_sub le_rfl h₄).trans ht

end FreeOrder.Upper.Slots
end
