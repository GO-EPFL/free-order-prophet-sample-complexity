import FreeOrder.Upper.BottomScore

/-! Construct the empirical product directly from the fresh array.
The same assignment law creates the true and empirical slot products. -/
open MeasureTheory ProbabilityTheory Set FreeOrder.Model FreeOrder.Upper.Grouping
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots

variable {n m k : ℕ} [NeZero k] (P : Instance n) (y : Reservoir n k)

def empirical (hy : ∀ i j, 0 ≤ y i j) : Instance n where
  law i := (uniformOn univ).map (y i)
  probability _ := Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  nonnegative i := (ae_map_iff (measurable_of_finite _).aemeasurable measurableSet_Ici).mpr
    (Filter.Eventually.of_forall fun j => hy i j)

theorem empirical_bounded (hy : ∀ i j, 0 ≤ y i j) (h1 : ∀ i j, y i j ≤ 1) (i : Fin n) :
    ∀ᵐ x ∂(empirical y hy).law i, x ≤ 1 :=
  (ae_map_iff (measurable_of_finite _).aemeasurable measurableSet_Iic).mpr
    (Filter.Eventually.of_forall (h1 i))

theorem empirical_mass (hy : ∀ i j, 0 ≤ y i j) (s : Finset (Fin n)) (A : Set ℝ)
    (hA : MeasurableSet A) : groupMass (empirical y hy) s A = estimate s y A := by
  have he (i : Fin n) : ((empirical y hy).law i).real A =
      (∑ j, if y i j ∈ A then (1:ℝ) else 0)/k := by
    let ν := (uniformOn univ : Measure (Fin k))
    change (ν.map (y i)).real A = _
    rw [map_measureReal_apply (measurable_of_finite _) hA,
      ← integral_indicator_one (hA.preimage (measurable_of_finite _)),integral_fintype Integrable.of_finite]
    have ht (j : Fin k) : ν.real {j} = 1/(k:ℝ) := by
      simp [ν,measureReal_def,uniformOn_univ]
    simp only [ht,smul_eq_mul,indicator_apply,mem_preimage,Pi.one_apply,← Finset.mul_sum]
    ring
  unfold groupMass estimate
  simp_rw [he,Finset.sum_div]

omit [NeZero k] in
theorem private_mass (J : Finset (Fin n)) (N : Finset (Fin m)) (u : Fin n → Fin m)
    (hu : Set.InjOn u ↑J) (hsep : ∀ i ∈ J, u i ∉ N)
    (i : Fin n) (hi : i ∈ J) (A : Set ℝ) :
    (∑ l, w (place J N u) l (u i) * (P.law l).real A) = (P.law i).real A := by
  rw [Finset.sum_eq_single i]
  · rw [place_kept J N u hi,if_pos rfl,one_mul]
  · intro j _ hj
    by_cases hj' : j ∈ J
    · rw [place_kept J N u hj',if_neg (fun h => hj (hu hj' hi h)),zero_mul]
    rw [place_rare J N u hj',if_neg (hsep _ hi),zero_mul]
  simp

omit [NeZero k] in
theorem shared_mass (J : Finset (Fin n)) (N : Finset (Fin m)) (u : Fin n → Fin m)
    (hsep : ∀ i ∈ J, u i ∉ N) (s : Fin m) (hs : s ∈ N) (A : Set ℝ) :
    (∑ l, w (place J N u) l s * (P.law l).real A) = groupMass P Jᶜ A/N.card := by
  rw [← Finset.sum_add_sum_compl J]
  have hz : (∑ l ∈ J, w (place J N u) l s * (P.law l).real A) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hne : u i ≠ s := fun h => hsep i hi (h.symm ▸ hs)
    rw [place_kept J N u hi,if_neg hne,zero_mul]
  rw [hz,zero_add,groupMass,Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => by
    rw [place_rare J N u (Finset.mem_compl.mp hi),if_pos hs,one_div,inv_mul_eq_div]

omit [NeZero k] in
theorem private_or_common (J : Finset (Fin n)) (N : ℕ) [NeZero N]
    (s : Fin (J.card+N)) : s ∈ common J N ∨ ∃ i ∈ J, privateIndex J N i = s := by
  cases s using Fin.addCases with
  | left i =>
    let v := J.orderIsoOfFin (show J.card = J.card from rfl)
    right
    refine ⟨(v i).val,(v i).property,?_⟩
    rw [privateIndex,dif_pos (v i).property]
    exact congrArg (Fin.castAdd N) (v.symm_apply_apply i)
  | right j => exact Or.inl (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

omit [NeZero k] in
theorem slots_feasible (J : Finset (Fin n)) (N : ℕ) [NeZero N]
    (hmass : groupMass P Jᶜ (Ioi 0) ≤ N) :
    ∀ s, slotMass P (place J (common J N) (privateIndex J N)) s ≤ 1 := by
  obtain ⟨hi,he,_⟩ := placement_exists J N
  intro s
  unfold slotMass
  rcases private_or_common J N s with hs | ⟨i,hj,rfl⟩
  · rw [shared_mass P J _ _ he s hs,common_size]
    exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N) : (0:ℝ) < N)).mpr hmass
  rw [private_mass P J _ _ hi he i hj]
  exact measureReal_le_one

omit [NeZero k] in
def grouped (J : Finset (Fin n)) (N : ℕ) [NeZero N] (hmass : groupMass P Jᶜ (Ioi 0) ≤ N) :=
  auxiliary P (place J (common J N) (privateIndex J N)) (slots_feasible P J N hmass)


lemma positive_meas {A : Set ℝ} (hA : PositiveCut A) : MeasurableSet A := by
  let f := fun x => if x ∈ A then (1:ℝ) else 0
  have hf : Monotone f := by
    intro x z hx
    by_cases h : x ∈ A
    · simp [f,h,hA.2 hx h]
    simp only [f,if_neg h]
    split <;> norm_num
  have he : A = f ⁻¹' Ioi 0 := by ext x; by_cases h : x ∈ A <;> simp [f,h]
  rw [he]
  exact hf.measurable measurableSet_Ioi

variable {D : ℝ} (J : Finset (Fin n)) (N : ℕ) [NeZero N]

def ArrayError (D : ℝ) : Prop :=
  ∀ A : Fin n → Set ℝ, (∀ i ∈ J, PositiveCut (A i)) →
   ∀ B : Set ℝ, PositiveCut B →
    (∑ i ∈ J, |estimate {i} y (A i) - groupMass P {i} (A i)|) +
      |estimate Jᶜ y B - groupMass P Jᶜ B| ≤ D

omit [NeZero N] in
lemma empirical_valid (hy : ∀ i j, 0 ≤ y i j) (h : ArrayError P y J D)
    (hM : groupMass P Jᶜ (Ioi 0) + D ≤ N) :
    groupMass (empirical y hy) Jᶜ (Ioi 0) ≤ N := by
  rw [empirical_mass y hy _ _ measurableSet_Ioi]
  have hu := h (fun _ => Ioi 0) (fun _ _ => ⟨Subset.refl _,isUpperSet_Ioi _⟩)
    (Ioi 0) ⟨Subset.refl _,isUpperSet_Ioi _⟩
  have he := (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).trans hu
  linarith only [hM,(abs_le.mp he).2]

theorem grouped_cut_error (hy : ∀ i j, 0 ≤ y i j) (h : ArrayError P y J D)
    (hp : groupMass P Jᶜ (Ioi 0) ≤ N) (hq : groupMass (empirical y hy) Jᶜ (Ioi 0) ≤ N) :
    CutError (grouped (empirical y hy) J N hq) (grouped P J N hp) D := by
  let u := privateIndex J N
  let S := common J N
  let μ := place J S u
  let Q := empirical y hy
  let auxP := grouped P J N hp
  let auxQ := grouped Q J N hq
  obtain ⟨hi,he,hne⟩ := placement_exists J N
  intro A hA
  let d := fun s => |(auxQ.law s).real (A s) - (auxP.law s).real (A s)|
  have ht (i : Fin n) (hj : i ∈ J) :
      |estimate {i} y (A (u i)) - groupMass P {i} (A (u i))| = d (u i) := by
    rw [← empirical_mass y hy _ _ (positive_meas (hA _))]
    unfold d auxQ auxP grouped
    rw [auxiliary_mass _ _ _ _ (hA _).1,auxiliary_mass _ _ _ _ (hA _).1,
      private_mass _ J S u hi he i hj,private_mass _ J S u hi he i hj]
    simp only [groupMass,Finset.sum_singleton,Q]
  have hkeeper : (∑ i ∈ J, |estimate {i} y (A (u i)) - groupMass P {i} (A (u i))|) =
      ∑ t ∈ Sᶜ, d t := by
    refine Finset.sum_nbij u (fun i hj => Finset.mem_compl.mpr (he i hj)) hi ?_ ht
    intro t ht
    exact (private_or_common J N t).resolve_left (Finset.mem_compl.mp ht)
  let e := fun t => |estimate Jᶜ y (A t) - groupMass P Jᶜ (A t)|
  obtain ⟨t,_,hmax⟩ := Finset.exists_max_image S e hne
  have hcommon (s : Fin (J.card+N)) (hs : s ∈ S) : d s ≤ e t / S.card := by
    refine le_trans (b:=e s / S.card) ?_ (div_le_div_of_nonneg_right (hmax s hs) (Nat.cast_nonneg _))
    unfold e d auxQ auxP grouped
    rw [← empirical_mass y hy _ _ (positive_meas (hA _)),
      auxiliary_mass _ _ _ _ (hA _).1,auxiliary_mass _ _ _ _ (hA _).1,
      shared_mass _ J S u he s hs,shared_mass _ J S u he s hs,← sub_div,abs_div,
      abs_of_nonneg (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  have hu : (∑ s ∈ S, d s) ≤ e t := by
    refine (Finset.sum_le_sum hcommon).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast
      (Finset.card_pos.mpr hne).ne' : (S.card:ℝ) ≠ 0)]
  have hh := h (fun i => A (u i)) (fun _ _ => hA _) (A t) (hA _)
  rw [hkeeper] at hh
  change ∑ s, d s ≤ D
  rw [← Finset.sum_compl_add_sum S]
  exact (add_le_add le_rfl hu).trans hh

end FreeOrder.Upper.Slots
end
