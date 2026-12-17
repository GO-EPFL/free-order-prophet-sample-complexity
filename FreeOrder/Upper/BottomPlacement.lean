import FreeOrder.Upper.BottomSlotTransfer

/-! A separate slot for each retained label and independent uniform
placements of all remaining labels. The number of retained labels can
depend on an earlier, independent training block. -/
noncomputable section
open MeasureTheory ProbabilityTheory FreeOrder.Model Set
open scoped Classical
namespace FreeOrder.Upper.Slots

variable {n m : ℕ} (J : Finset (Fin n)) (N : Finset (Fin m))
  (u : Fin n → Fin m) (P : Instance n) (R : Rule m)

def place (i : Fin n) : Measure (Fin m) :=
  if i ∈ J then Measure.dirac (u i) else uniformOn (N : Set (Fin m))

theorem place_probability (hN : N.Nonempty) (i : Fin n) : IsProbabilityMeasure (place J N u i) := by
  unfold place
  split
  · infer_instance
  exact isProbabilityMeasure_uniformOn (Finset.finite_toSet N) hN

theorem place_kept {i : Fin n} (hi : i ∈ J) (t : Fin m) :
    w (place J N u) i t = if u i = t then 1 else 0 := by
  unfold w place
  rw [if_pos hi,measureReal_def,Measure.dirac_apply]
  split <;> simp [*,Set.indicator]

theorem place_rare {i : Fin n} (hi : i ∉ J) (t : Fin m) :
    w (place J N u) i t = if t ∈ N then 1/(N.card:ℝ) else 0 := by
  unfold w place
  rw [if_neg hi,measureReal_def]
  have he : ({t} : Set (Fin m)) = (↑({t} : Finset (Fin m)) : Set (Fin m)) := by simp
  rw [he,uniformOn_apply_finset]
  by_cases ht : t ∈ N
  · have hh : N ∩ {t} = ({t} : Finset (Fin m)) := by
      ext z
      simp
      rintro rfl
      exact ht
    simp [ht,hh]
  have hh : N ∩ {t} = (∅ : Finset (Fin m)) := by
    ext z
    simp
    rintro hz rfl
    exact ht hz
  simp [ht,hh]

variable {L τ : ℝ}
theorem kept_defect {i : Fin n} (hi : i ∈ J) (s : Fin m) :
    defect (beforeSlot R P (place J N u) s i) = 0 := by
  apply if_pos
  have hz (j : Fin m) (hj : u i ≠ j) : beforeSlot R P (place J N u) s i j = 0 := by
    simp [beforeSlot,place_kept J N u hi,hj]
  intro j k hj hk
  exact (not_ne_iff.mp (fun h => hj (hz j h))).symm.trans
    (not_ne_iff.mp (fun h => hk (hz k h)))

theorem sparse_error (hN : N.Nonempty) (hp : P.positiveCount ≤ L)
    (hτ : 0 ≤ τ) (hra : ∀ i ∉ J, (P.law i).real (Ioi 0) ≤ τ) (s : Fin m) :
    rowError (beforeSlot R P (place J N u) s) ≤ τ*L/2 := by
  haveI := place_probability J N u hN
  refine le_trans (b:=∑ i, τ * (P.law i).real (Ioi 0) / 2) (Finset.sum_le_sum ?_) ?_
  · intro i _
    have hn : 0 ≤ (P.law i).real (Ioi 0) := measureReal_nonneg
    by_cases hi : i ∈ J
    · rw [kept_defect J N u P R hi s]
      positivity
    refine (defect_upper _ (before_row R P (place J N u) s i)
      (before_nonneg R P (place J N u) s i)).trans ?_
    rw [sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hra i hi) hn) (by norm_num)
  rw [← Finset.sum_div,← Finset.mul_sum]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hτ) (by norm_num)

variable (hu : Set.InjOn u ↑J) (hsep : ∀ i ∈ J, u i ∉ N)

include hsep in
theorem common_mass (hp : P.positiveCount ≤ L) {s : Fin m} (hs : s ∈ N) :
    slotMass P (place J N u) s ≤ L/N.card := by
  rw [div_eq_inv_mul]
  refine le_trans (b:=∑ i, (N.card:ℝ)⁻¹*(P.law i).real (Ioi 0)) (Finset.sum_le_sum ?_) ?_
  · intro i _
    by_cases hi : i ∈ J
    · have hne : u i ≠ s := fun h => hsep i hi (h.symm ▸ hs)
      rw [place_kept J N u hi,if_neg hne,zero_mul]
      exact mul_nonneg (by positivity) measureReal_nonneg
    rw [place_rare J N u hi,if_pos hs,one_div]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

include hu in
theorem private_sparse {s : Fin m} (hs : s ∉ N) :
    sparse (fun i => w (place J N u) i s) := by
  have hh (i : Fin n) (hi : w (place J N u) i s ≠ 0) : i ∈ J ∧ u i = s := by
    by_cases hj : i ∈ J
    · rw [place_kept J N u hj] at hi
      exact ⟨hj,not_ne_iff.mp fun h => hi (if_neg h)⟩
    rw [place_rare J N u hj,if_neg hs] at hi
    exact (hi rfl).elim
  intro i j hi hj
  exact hu (hh _ hi).1 (hh _ hj).1 ((hh _ hi).2.trans (hh _ hj).2.symm)

include hu hsep in
theorem slot_bounds (hN : N.Nonempty) (hp : P.positiveCount ≤ L) (hL : L ≤ N.card) :
    (∀ s, slotMass P (place J N u) s ≤ 1) ∧
    (∀ i s, 0 < w (place J N u) i s → collision P (place J N u) s i ≤ L/N.card) := by
  haveI := place_probability J N u hN
  have hzero (s : Fin m) (hs : s ∉ N) (i : Fin n) (hi : 0 < w (place J N u) i s)
      (j : Fin n) (hj : j ≠ i) : w (place J N u) j s = 0 :=
    not_ne_iff.mp fun h => hj (private_sparse J N u hu hs j i h hi.ne')
  constructor
  · intro s
    by_cases hs : s ∈ N
    · exact (common_mass J N u P hsep hp hs).trans
        ((div_le_one (by exact_mod_cast Finset.card_pos.mpr hN : (0:ℝ) < N.card)).mpr hL)
    by_cases hex : ∃ i, 0 < w (place J N u) i s
    · obtain ⟨i,hi⟩ := hex
      unfold slotMass
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [hzero s hs i hi j hj,zero_mul]) (by simp)]
      exact (mul_le_of_le_one_right (w_nonneg _ _ _) measureReal_le_one).trans measureReal_le_one
    have hz (i : Fin n) : w (place J N u) i s = 0 :=
      le_antisymm (le_of_not_gt fun h => hex ⟨i,h⟩) (w_nonneg _ _ _)
    simp [slotMass,hz]
  intro i s hi
  by_cases hs : s ∈ N
  · refine le_trans ?_ (common_mass J N u P hsep hp hs)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ =>
      mul_nonneg (w_nonneg _ _ _) measureReal_nonneg
  rw [collision,Finset.sum_eq_zero (fun j hj => by rw [hzero s hs i hi j
    (Finset.mem_erase.mp hj).1,zero_mul])]
  exact div_nonneg (P.tailCount_nonnegative 0 |>.trans hp) (Nat.cast_nonneg _)

end FreeOrder.Upper.Slots
end
