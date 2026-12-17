import FreeOrder.Upper.BottomUniformRate

/-! Select the individual labels from one block, then estimate their
laws and the pooled tail using a second independent block. Neither
probability estimate has a factor depending on the horizon. -/
open MeasureTheory Set FreeOrder.Model Filter
open scoped Classical Topology
noncomputable section
namespace FreeOrder.Upper.Grouping
variable {n k : ℕ} {L : ℝ} (P : Instance n)

def chosen (L : ℝ) (y : Reservoir n k) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 1/L^4 < estimate {i} y (Ioi 0))

lemma chosen_fiber (L : ℝ) (J : Finset (Fin n)) :
    MeasurableSet {y : Reservoir n k | chosen L y = J} := by
  have he : {y : Reservoir n k | chosen L y = J} =
      ⋂ i : Fin n, {y | (1/L^4 < estimate {i} y (Ioi 0)) ↔ i ∈ J} := by
    ext y
    simp [chosen,Finset.ext_iff]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  have hm : MeasurableSet {y : Reservoir n k | 1/L^4 < estimate {i} y (Ioi 0)} :=
    measurableSet_lt measurable_const (estimate_measurable _ measurableSet_Ioi)
  by_cases hi : i ∈ J
  · simpa only [hi,iff_true] using hm
  simpa only [hi,iff_false,compl_setOf] using hm.compl

def wrongGroup (P : Instance n) (L : ℝ) : Set (Reservoir n k) :=
  cutFailure P Finset.univ L (Ioi 0) ∪
    ⋃ i : Fin n, cutFailure P {i} (1/L^4) (Ioi 0)

lemma wrongGroup_meas (L : ℝ) : MeasurableSet (wrongGroup (k:=k) P L) :=
  (cutFailure_meas P _ _ measurableSet_Ioi).union (MeasurableSet.iUnion fun _ =>
    cutFailure_meas P _ _ measurableSet_Ioi)

theorem wrongGroup_bound (hL : 1 ≤ L) (hp : P.positiveCount ≤ L) (hk : 1 ≤ k) :
    (P.reservoirLaw k).real (wrongGroup P L) ≤ 8*L^17/k^2 := by
  have hL' := zero_lt_one.trans_le hL
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hM : groupMass P Finset.univ (Ioi 0) ≤ L := hp
  have hA := cutFailure_bound P Finset.univ hM hL' hk measurableSet_Ioi (Subset.refl _)
  have hB : (P.reservoirLaw k).real
      (⋃ i : Fin n, cutFailure P {i} (1/L^4) (Ioi 0)) ≤ 4*L^17/k^2 := by
    apply (measureReal_iUnion_fintype_le _).trans
    have hu (i : Fin n) :
        (P.reservoirLaw k).real (cutFailure P {i} (1/L^4) (Ioi 0)) ≤
          (4*L^16/(k:ℝ)^2) * (P.law i).real (Ioi 0) := by
      have h := group_event_bad P {i} (measurableSet_Ioi (a:=0)) hk (show 0 < 1/L^4 by positivity)
      simp only [cutFailure,groupMass,Finset.sum_singleton] at h ⊢
      apply h.trans
      have hn : 0 ≤ (P.law i).real (Ioi 0) := measureReal_nonneg
      have hm : (P.law i).real (Ioi 0) ≤ 1 := measureReal_le_one
      rw [show 4*L^16/(k:ℝ)^2 * (P.law i).real (Ioi 0) =
          (4*(P.law i).real (Ioi 0))/((k:ℝ)^2*(1/L^4)^4) by field_simp]
      exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_of_le_one_right hn hm])
        (by positivity)
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hu i)).trans
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4*L^16/(k:ℝ)^2)).trans_eq (by ring)
  have hbase : (L+3*L^2)/(k^2*L^4) ≤ 4*L^17/k^2 := by
    have ht := pow_le_pow_right₀ hL (by decide : 1 ≤ 20)
    rw [pow_one] at ht
    field_simp
    linarith
  exact (measureReal_union_le _ _).trans
    ((add_le_add (hA.trans hbase) hB).trans_eq (by ring))

theorem chosen_correct (hL : 1 ≤ L) (hp : P.positiveCount ≤ L)
    (y : Reservoir n k) (hy : y ∉ wrongGroup P L) :
    ((chosen L y).card : ℝ) ≤ 2*L^5 ∧
      ∀ i ∉ chosen L y, (P.law i).real (Ioi 0) ≤ 2/L^4 := by
  have hL' := zero_lt_one.trans_le hL
  have htotal : |estimate Finset.univ y (Ioi 0)-P.positiveCount| ≤ L :=
    le_of_not_gt fun h => hy (Or.inl h)
  constructor
  · have hs : (∑ _i ∈ chosen L y, 1/L^4) ≤ ∑ i, estimate {i} y (Ioi 0) := by
      apply le_trans (b:=∑ i ∈ chosen L y, estimate {i} y (Ioi 0))
      · exact Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by
        unfold estimate
        apply div_nonneg _ (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num
    have he : (∑ i, estimate {i} y (Ioi 0)) = estimate Finset.univ y (Ioi 0) := by
      simp only [estimate,Finset.sum_singleton,Finset.sum_div]
    rw [he,Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at hs
    have ht : ((chosen L y).card:ℝ)/L^4 ≤ 2*L := by linarith only [hp,hs,(abs_le.mp htotal).2]
    exact ((div_le_iff₀ (by positivity)).mp ht).trans_eq (by ring)
  intro i hi
  have he : |estimate {i} y (Ioi 0)-groupMass P {i} (Ioi 0)| ≤ 1/L^4 :=
    le_of_not_gt fun h => hy (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
  simp only [groupMass,Finset.sum_singleton] at he
  have hh : estimate {i} y (Ioi 0) ≤ 1/L^4 :=
    le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rw [show (2:ℝ)/L^4 = 1/L^4+1/L^4 by ring]
  linarith only [hh,(abs_le.mp he).1]


/-- A finite measurable choice of a second-block test can be made from
the first block without a union bound over all possible choices. -/
theorem select_independent_test {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (choice : Ω → ι)
    (hmeas : ∀ i, MeasurableSet {x | choice x = i}) (E : ι → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) {p : ℝ} (hp : ∀ i, μ.real (E i) ≤ p) :
    MeasurableSet {z : Ω × Ω | z.2 ∈ E (choice z.1)} ∧
    (μ.prod μ).real {z | z.2 ∈ E (choice z.1)} ≤ p := by
  let S := fun i => {x | choice x = i}
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  have hsum : ∑ i, μ.real (S i) = 1 := by
    have hun : (⋃ i, S i) = univ := Set.eq_univ_of_forall fun x => mem_iUnion.mpr ⟨choice x,rfl⟩
    rw [← measureReal_iUnion_fintype hd hmeas,hun,probReal_univ]
  have he : {z : Ω × Ω | z.2 ∈ E (choice z.1)} = ⋃ i, S i ×ˢ E i := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨choice z.1, rfl, hz⟩
    intro hz
    obtain ⟨i,hi,hj⟩ := mem_iUnion.mp hz
    change z.2 ∈ E (choice z.1)
    rw [show choice z.1 = i from hi]
    exact hj
  rw [he]
  refine ⟨MeasurableSet.iUnion fun i => (hmeas i).prod (hE i),?_⟩
  apply (measureReal_iUnion_fintype_le _).trans
  simp_rw [measureReal_prod_prod]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hp i) (show 0 ≤ μ.real (S i) from measureReal_nonneg)
  rwa [← Finset.sum_mul,hsum,one_mul] at h

theorem grouping_two_blocks {K : ℝ} (hK : 0 < K) :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (P : Instance n) (L : ℝ),
    P.positiveCount ≤ L → 1 ≤ L → L ≤ K*Real.log k →
    ∃ F : Set (Reservoir n k × Reservoir n k), MeasurableSet F ∧
      ((P.reservoirLaw k).prod (P.reservoirLaw k)).real F ≤ 2/k ∧
      ∀ z ∉ F, let J := chosen L z.1;
              ((J.card:ℝ) ≤ 2*L^5) ∧ (∀ i ∉ J, (P.law i).real (Ioi 0) ≤ 2/L^4) ∧
              ∀ (A : Fin n → Set ℝ), (∀ i ∈ J, PositiveCut (A i)) →
              ∀ B : Set ℝ, PositiveCut B →
              (∑ i ∈ J, |estimate {i} z.2 (A i) - groupMass P {i} (A i)|) +
                |estimate Jᶜ z.2 B - groupMass P Jᶜ B| ≤ 1/L^2 := by
  filter_upwards [eventually_group_failure hK,eventually_ge_atTop 1] with k hk hk1
  intro n P L hp hL hLK
  let μ := P.reservoirLaw k
  let E := fun J : Finset (Fin n) => if (J.card:ℝ) ≤ 2*L^5 then
    groupedFailure (k:=k) P J L (mesh_pos hL) else ∅
  have hm (J : Finset (Fin n)) : MeasurableSet (E J) := by
    unfold E
    split
    · exact (grouped_bound P J hp (mesh_pos hL) hk1).1
    exact MeasurableSet.empty
  have hh (J : Finset (Fin n)) : μ.real (E J) ≤ 1/k := by
    unfold E
    split
    · rename_i hJ
      exact (group_failure_rate P J hp hL hJ hk1).trans (hk L hL hLK)
    rw [measureReal_empty]
    positivity
  obtain ⟨hbad,hprob⟩ := select_independent_test μ (chosen L) (chosen_fiber L) E hm hh
  have hbad1 : μ.real (wrongGroup P L) ≤ 1/k := by
    refine (wrongGroup_bound P hL hp hk1).trans (le_trans ?_ (hk L hL hLK))
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [pow_le_pow_right₀ hL (by decide : 17 ≤ 43),one_le_pow₀ hL (n:=43)]
  refine ⟨(wrongGroup P L ×ˢ univ) ∪ {z | z.2 ∈ E (chosen L z.1)},
    ((wrongGroup_meas P L).prod MeasurableSet.univ).union hbad,?_,?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_prod_prod,probReal_univ,mul_one]
    exact (add_le_add hbad1 hprob).trans_eq (by ring)
  intro z hz J
  have h := chosen_correct P hL hp z.1 (fun hx => hz (Or.inl ⟨hx,mem_univ _⟩))
  have hnot : z.2 ∉ E J := fun he => hz (Or.inr he)
  rw [show E J = groupedFailure P J L (mesh_pos hL) by exact if_pos h.1] at hnot
  exact ⟨h.1,h.2,fun A hA B hB => group_error_rate P J hp hL h.1 z.2 hnot A hA B hB⟩

end FreeOrder.Upper.Grouping
end
