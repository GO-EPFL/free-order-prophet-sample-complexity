import FreeOrder.Upper.BottomPlacement
import FreeOrder.Upper.BottomAuxiliary
import FreeOrder.Upper.PoissonInstance

/-! Actual auxiliary product law and transfer estimates for the sparse
grouping parameters used by the bounded learner. -/
open MeasureTheory FreeOrder.Model FreeOrder.Upper.Clock FreeOrder.Upper.Pooling Set
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Slots
variable {n m : ℕ} (J : Finset (Fin n)) (N : Finset (Fin m))
  (u : Fin n → Fin m) (P : Instance n) (R : Rule m)

variable {L τ : ℝ} (hu : Set.InjOn u ↑J) (hsep : ∀ i ∈ J, u i ∉ N)
    (hN : N.Nonempty) (hp : P.positiveCount ≤ L) (hL : L ≤ N.card)
    (hτ : 0 ≤ τ) (hra : ∀ i ∉ J, (P.law i).real (Ioi 0) ≤ τ)

include hu hsep hN hp hL hτ hra in
theorem transfer_plan (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    let μ := place J N u
    let Q := auxiliary P μ (slot_bounds J N u P hu hsep hN hp hL).1
    let δ := τ*L/2+L/N.card
    let π := (schedule (n:=n) R).plan
    let σ := (baseSchedule R).plan
    σ.payoff Q (Measure.dirac ()) - δ*L ≤ π.payoff P (Measure.pi μ) ∧
    ∀ i, (∑ s, w μ i s * σ.reachProbability Q (Measure.dirac ()) s) - δ ≤
      π.reachProbability P (Measure.pi μ) i := by
  intro μ Q δ π σ
  haveI : ∀ i, IsProbabilityMeasure (μ i) := place_probability J N u hN
  have h := slot_bounds J N u P hu hsep hN hp hL
  have hd := sparse_error J N u P R hN hp hτ hra
  have hpos : 0 ≤ L := (P.tailCount_nonnegative _).trans hp
  have hh : 0 ≤ δ := by unfold δ; positivity
  have hval := payoff_transfer R P μ (P.integrable_maximum_of_bounded hb) h.1 hd h.2
  constructor
  · have he : σ.payoff Q (Measure.dirac ()) = _ := base_payoff R P μ h.1 hb
    rw [he]
    exact (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      ((total_income R P μ hb).trans hp) hh)).trans hval
  intro i
  have he (s : Fin m) : σ.reachProbability Q (Measure.dirac ()) s = expectedReach R P μ s :=
    base_reach R P μ h.1 s
  simp_rw [he]
  exact reach_transfer R P μ h.1 hd h.2 i

theorem weighted_reach (q : Fin m → ℝ) (i : Fin n) :
    (∑ s, w (place J N u) i s * q s) =
      if i ∈ J then q (u i) else (∑ s ∈ N, q s)/N.card := by
  by_cases hi : i ∈ J
  · simp [place_kept J N u hi,hi]
  rw [if_neg hi]
  simp only [place_rare J N u hi,ite_mul,zero_mul,← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter,Finset.sum_div,one_div,inv_mul_eq_div]


theorem slot_means (μ : Fin n → Measure (Fin m)) (hM : ∀ j, slotMass P μ j ≤ 1)
    (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (s : Fin m) :
    (∫ x, x ∂(auxiliary P μ hM).law s) = ∑ i, w μ i s * ∫ x, x ∂P.law i := by
  let R₀ : Rule m :=
    ⟨fun i => (i.val : ℝ),fun i j h => Fin.ext (by dsimp only at h; exact_mod_cast h),fun _ => Ioi 0,
      fun _ => measurableSet_Ioi,fun _ => Subset.refl _,fun _ _ h => zero_lt_one.trans_le h⟩
  have he {p : ℕ} (Q : Instance p) (i : Fin p) :
      (∫ x, (Ioi (0:ℝ)).indicator id x ∂Q.law i) = ∫ x, x ∂Q.law i := by
    apply integral_congr_ae
    filter_upwards [Q.nonnegative i] with x hx
    rcases hx.eq_or_lt with h|h
    · simp [← h,Set.indicator]
    exact indicator_of_mem h _
  have h := auxiliary_income R₀ P μ hM s (P.integrable_maximum_of_bounded hb)
  change (∫ x, (Ioi (0:ℝ)).indicator id x ∂(auxiliary P μ hM).law s) =
    ∑ i, w μ i s * ∫ x, (Ioi (0:ℝ)).indicator id x ∂P.law i at h
  simp_rw [he] at h
  exact h

theorem preserved_moments (μ : Fin n → Measure (Fin m)) [∀ i, IsProbabilityMeasure (μ i)]
    (hM : ∀ j, slotMass P μ j ≤ 1) (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    (auxiliary P μ hM).totalFirstMoment = P.totalFirstMoment ∧
    (auxiliary P μ hM).positiveCount = P.positiveCount := by
  constructor
  · unfold Instance.totalFirstMoment
    simp_rw [slot_means P μ hM hb]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,w_sum,one_mul]
  change (∑ j, ((auxiliary P μ hM).law j).real (Ioi 0)) = _
  simp_rw [auxiliary_mass P μ hM _ (Subset.refl _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,w_sum,one_mul]
  rfl

include hu hsep hN hp hL hτ hra in
theorem transfer_cut {A : Set ℝ} (hA : A ⊆ Ioi 0) :
    let μ := place J N u
    let Q := auxiliary P μ (slot_bounds J N u P hu hsep hN hp hL).1
    let F := survive (fun i => (P.law i).real A)
    let G := survive (fun s => (Q.law s).real A)
    G-F ≤ τ*L/2 ∧ F-G ≤ L^2 / N.card / 2 := by
  intro μ Q F G
  haveI : ∀ i, IsProbabilityMeasure (μ i) := place_probability J N u hN
  let X := fun i s => w μ i s * (P.law i).real A
  have hx (i s) : 0 ≤ X i s := mul_nonneg (w_nonneg _ _ _) measureReal_nonneg
  have hr (i) : row X i = (P.law i).real A := by
    unfold row X
    rw [← Finset.sum_mul,w_sum,one_mul]
  have hc (s) : col X s = (Q.law s).real A :=
    (auxiliary_mass P μ _ s hA).symm
  have he := survival_transfer X hx (fun i => (hr i).trans_le measureReal_le_one)
    (fun s => (hc s).trans_le measureReal_le_one)
  have hrow : row X = fun i => (P.law i).real A := funext hr
  have hcol : col X = fun s => (Q.law s).real A := funext hc
  rw [hrow,hcol] at he
  refine ⟨he.1.trans ?_,he.2.trans ?_⟩
  · refine le_trans (b:=∑ i, τ*(P.law i).real (Ioi 0) / 2) (Finset.sum_le_sum ?_) ?_
    · intro i _
      have hn : 0 ≤ (P.law i).real (Ioi 0) := measureReal_nonneg
      by_cases hi : i ∈ J
      · have hsp : sparse (X i) := by
          intro j k hj hk
          have hz (s : Fin m) (hs : u i ≠ s) : X i s = 0 := by
            simp only [X,μ,place_kept J N u hi,if_neg hs,zero_mul]
          exact (not_ne_iff.mp (fun h => hj (hz j h))).symm.trans
            (not_ne_iff.mp (fun h => hk (hz k h)))
        rw [defect,if_pos hsp]
        positivity
      have hb : (∑ j, X i j) ≤ (P.law i).real (Ioi 0) := (hr i).trans_le (measureReal_mono hA)
      refine (defect_upper _ hb (hx i)).trans ?_
      rw [sq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hra i hi) hn) (by norm_num)
    rw [← Finset.sum_div,← Finset.mul_sum]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hτ) (by norm_num)
  have hcard : 0 < (N.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hN
  have heq : rowError (Function.swap X) = ∑ j ∈ N, defect (Function.swap X j) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ N) ?_
    intro j _ hj
    apply if_pos
    intro i l hi hl
    exact private_sparse J N u hu hj i l
      (fun h => hi (by change w μ i j * _ = 0; rw [show w μ i j = 0 from h,zero_mul]))
      (fun h => hl (by change w μ l j * _ = 0; rw [show w μ l j = 0 from h,zero_mul]))
  rw [heq]
  refine le_trans (b:=∑ _j ∈ N, (L/N.card)^2 / 2) (Finset.sum_le_sum ?_) ?_
  · intro j hj
    have hb : col X j ≤ slotMass P μ j := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (measureReal_mono hA) (w_nonneg _ _ _)
    exact defect_upper _ (hb.trans (common_mass J N u P hsep hp hj)) (fun i => hx i j)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by field_simp)


lemma max_by_tails {p : ℕ} (Q : Instance p) (hb : ∀ i, ∀ᵐ x ∂Q.law i, x ≤ 1) :
    Q.expectedMaximum = ∫ x in Ioc (0:ℝ) 1, 1-survive (tail Q x) := by
  have h := FreeOrder.Lower.maximum_integral_on_bounded Q zero_le_one hb
  rw [← integral_Ioc_eq_integral_Ioo] at h
  simp_rw [maximum_cdf_product] at h
  exact h

include hu hsep hN hp hL hτ hra in
theorem transfer_maximum (hb : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) :
    let μ := place J N u
    let Q := auxiliary P μ (slot_bounds J N u P hu hsep hN hp hL).1
    P.expectedMaximum - Q.expectedMaximum ≤ τ*L/2 ∧
    Q.expectedMaximum - P.expectedMaximum ≤ L^2/N.card/2 := by
  intro μ Q
  have hb' : ∀ i, ∀ᵐ x ∂Q.law i, x ≤ 1 := auxiliary_bounded P μ _ hb
  have ht (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      survive (tail Q x) - survive (tail P x) ≤ τ*L/2 ∧
      survive (tail P x) - survive (tail Q x) ≤ L^2/N.card/2 :=
    transfer_cut J N u P hu hsep hN hp hL hτ hra (Ioi_subset_Ioi hx.1.le)
  have hi (p : ℕ) (Z : Instance p) :
      IntegrableOn (fun x => 1-survive (tail Z x)) (Ioc (0:ℝ) 1) := actual_integrable Z
  rw [max_by_tails P hb,max_by_tails Q hb']
  constructor
  · rw [← integral_sub (hi _ P) (hi _ Q)]
    have hh := setIntegral_mono_on ((hi _ P).sub (hi _ Q))
      ((integrable_const (τ*L/2) :
        Integrable (fun _ : ℝ => τ*L/2) (volume.restrict (Ioc (0:ℝ) 1)))) measurableSet_Ioc
      (fun x hx => by simp only [Pi.sub_apply]; linarith only [(ht x hx).1])
    simpa only [Pi.sub_apply,setIntegral_const,Real.volume_real_Ioc,sub_zero,
      max_eq_left zero_le_one,one_smul] using hh
  rw [← integral_sub (hi _ Q) (hi _ P)]
  have hh := setIntegral_mono_on ((hi _ Q).sub (hi _ P))
    ((integrable_const (L^2/N.card/2) :
      Integrable (fun _ : ℝ => L^2/N.card/2) (volume.restrict (Ioc (0:ℝ) 1)))) measurableSet_Ioc
    (fun x hx => by simp only [Pi.sub_apply]; linarith only [(ht x hx).2])
  simpa only [Pi.sub_apply,setIntegral_const,Real.volume_real_Ioc,sub_zero,
    max_eq_left zero_le_one,one_smul] using hh

end FreeOrder.Upper.Slots
end
