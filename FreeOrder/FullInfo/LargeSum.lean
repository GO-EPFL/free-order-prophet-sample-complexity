import FreeOrder.FullInfo.ReservePay

/-! Evaluate the main list above a fixed continuation value from
a disjoint reserve. Labels in the reserve are masked in the main list. -/
open MeasureTheory ProbabilityTheory Finset Cert Cert.Order Cert.Path Cert.RealBridge
noncomputable section
namespace FreeOrder.FullInfo.Split

variable {I : Type*} [DecidableEq I] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : I → Ω → ℝ} {c : I → ℝ} {α : ℝ}

def excessMain (X : I → Ω → ℝ) (s : Finset I) (r : ℝ) (i : I) (w : Ω) :=
  max (mainOffers X s i w - r) 0

def mainBonus (c : I → ℝ) (s : Finset I) (i : I) := if i ∈ s then 0 else c i

lemma masked_step (hi : ∀ i, Integrable (X i) μ) (s : Finset I) (r : ℝ) (hr : 0 ≤ r)
    (i : I) (x : ℝ) (hx : 0 ≤ x) :
    bonusStep (option μ (excessMain X s r)) (mainBonus c s) i x + r =
      skip (bonusStep (option μ X) c) s i (x+r) := by
  by_cases h : i ∈ s
  · have he : excessMain X s r i = fun _ => 0 := by
      funext w
      simp [excessMain,mainOffers,h,hr]
    simp [bonusStep,option,mainBonus,skip,h,he,hx]
  have hpt : (fun w => max x (excessMain X s r i w)) =
      fun w => max (x+r) (X i w) - r := by
    funext w
    simp only [excessMain,mainOffers,if_neg h]
    rw [← max_assoc,max_eq_left (hx.trans (le_max_left _ _)),← max_sub_sub_right,add_sub_cancel_right]
  have hm : Integrable (fun w => max (x+r) (X i w)) μ := (integrable_const _).sup (hi i)
  rw [bonusStep,option,hpt,integral_sub hm (integrable_const r),
    integral_const,probReal_univ,one_smul,mainBonus,if_neg h,skip,if_neg h,bonusStep,option]
  ring

lemma join_value (hi : ∀ i, Integrable (X i) μ) (hc : ∀ i, 0 ≤ c i) (s : Finset I)
    (l : List I) :
    let T := bonusStep (option μ X) c
    let r := evaluate T s.toList
    evaluate (bonusStep (option μ (excessMain X s r)) (mainBonus c s)) l + r =
      evaluate T ((l.filter fun i => decide (i ∉ s)) ++ s.toList) := by
  intro T r
  have hr : 0 ≤ r := eval_nonneg hi hc _
  have hix (i : I) : Integrable (excessMain X s r i) μ :=
    ((main_integrable hi s i).sub (integrable_const r)).sup (integrable_const 0)
  have hcx (i : I) : 0 ≤ mainBonus c s i := by unfold mainBonus; split; exact le_rfl; exact hc i
  induction l with
  | nil => simp [evaluate,r]
  | cons i l ih =>
    rw [evaluate,masked_step hi s r hr i _ (eval_nonneg hix hcx l),ih]
    by_cases h : i ∈ s
    · simp [skip,h]
    · simp [skip,h,evaluate,T]

variable [Fintype I] [Nontrivial I]

lemma with_fallback (ha : Params α) (hload : loadEstimate α)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hX : iIndepFun X μ)
    (hc : ∀ i, 0 ≤ c i) (s : Finset I) :
    ∃ o : List I, o.Nodup ∧
      γ α * ((∫ w, prophet (mainOffers X s) w ∂μ) + ((∑ i, c i) - charge s c)) +
        (1-γ α)*gain s (mean μ X) (positive μ X) ≤ evaluate (bonusStep (option μ X) c) o := by
  let T := bonusStep (option μ X) c
  let r := evaluate T s.toList
  let Y := excessMain X s r
  have hix (i : I) : Integrable (Y i) μ :=
    ((main_integrable hi s i).sub (integrable_const r)).sup (integrable_const 0)
  have hcx (i : I) : 0 ≤ mainBonus c s i := by unfold mainBonus; split; exact le_rfl; exact hc i
  let f := fun (i : I) (x : ℝ) => max ((if i ∈ s then 0 else x) - r) 0
  have hf (i : I) : Measurable (f i) := by
    unfold f
    by_cases h : i ∈ s
    · simp [h]
    · simp only [if_neg h]; fun_prop
  have hy : iIndepFun Y μ := hX.comp f hf
  have hny (i : I) : ∀ᵐ w ∂μ, 0 ≤ Y i w := Filter.Eventually.of_forall fun _ => le_max_right _ _
  let j : I := Classical.arbitrary I
  obtain ⟨l,hl,hpay⟩ := strict_group_bonus (X:=Y) ha hload hcx (fun i => (hf i).comp (hm i)) hix hny
    hy 0 univ (mem_univ j) le_rfl (fun i _ => integral_nonneg_of_ae (hny i))
  rw [zero_mul,zero_div,add_zero] at hpay
  have he : ∑ i, mainBonus c s i = (∑ i, c i) - charge s c := by
    rw [charge,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ s <;> simp [h,mainBonus,pick]
  rw [he] at hpay
  have hprop : (∫ w, prophet (mainOffers X s) w ∂μ) - r ≤ ∫ w, prophet Y w ∂μ := by
    have h := integral_mono ((prophetInt (main_integrable hi s)).sub (integrable_const r))
      (prophetInt hix) (by
        intro w
        rw [Pi.sub_apply,sub_le_iff_le_add,prophet,Finset.sup'_apply]
        apply sup'_le
        intro i _
        have he' : Y i w ≤ prophet Y w := by
          rw [prophet,Finset.sup'_apply]; exact le_sup' (fun j => Y j w) (mem_univ _)
        exact sub_le_iff_le_add.mp ((le_max_left _ _).trans he'))
    simp only [Pi.sub_apply] at h
    rwa [integral_sub (prophetInt (main_integrable hi s)) (integrable_const r),
      integral_const,probReal_univ,one_smul] at h
  refine ⟨(l.filter fun i => decide (i ∉ s)) ++ s.toList,?_,?_⟩
  · apply (hl.1.filter _).append (Finset.nodup_toList _)
    exact List.disjoint_left.mpr fun i hil his =>
      of_decide_eq_true (List.mem_filter.mp hil).2 (Finset.mem_toList.mp his)
  rw [← join_value hi hc s l]
  have hr : gain s (mean μ X) (positive μ X) ≤ r := reserve_value hm hi hn hc s
  have hγ := γle ha
  change _ ≤ evaluate (bonusStep (option μ Y) (mainBonus c s)) l + r
  linarith only [hpay,mul_le_mul_of_nonneg_left hprop (γpos ha).le,
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hγ)]

/-- Reserving each offer at rate 1/(2L) gives an explicit large-sum
margin. The estimate uses pairwise inclusion probabilities only. -/
theorem large_sum (ha : Params α) (hload : loadEstimate α)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hX : iIndepFun X μ)
    (hc : ∀ i, 0 ≤ c i) {L : ℝ} (hL : 1 ≤ L)
    (hcnt : (∑ i, positive μ X i) ≤ L) :
    ∃ o : List I, Full o ∧
      let M := ∫ w, prophet X w ∂μ
      let S := ∑ i, mean μ X i
      let B := ∑ i, c i
      γ α*(M+B) + ((1-γ α)*S/2 - γ α*(M+B))/(2*L) ≤
        evaluate (bonusStep (option μ X) c) o := by
  have hpos := zero_lt_one.trans_le hL
  let r := 1/(2*L)
  have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold r; positivity,
    (div_le_one (by positivity : 0 < 2*L)).mpr (by linarith)⟩
  have hhalf : r * ∑ i, positive μ X i ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left hcnt hr.1).trans_eq ?_
    unfold r
    field_simp
  have hg := avg_gain_lower hr (mean μ X) (positive μ X)
    (fun i => integral_nonneg_of_ae (hn i)) (fun _ => measureReal_nonneg) hhalf
  have hm' := main_retained hr hi
  have hc' := avg_charge r c
  have hT (i : I) (x : ℝ) : x ≤ bonusStep (option μ X) c i x :=
    (priceOption hi i x).trans (le_add_of_nonneg_right (hc i))
  obtain ⟨o,ho,hopt⟩ := bestOrder hT
  refine ⟨o,ho,?_⟩
  let M := ∫ w, prophet X w ∂μ
  let S := ∑ i, mean μ X i
  let B := ∑ i, c i
  let T := evaluate (bonusStep (option μ X) c) o
  let m := fun s => ∫ w, prophet (mainOffers X s) w ∂μ
  have h (s : Finset I) :
      γ α * (weight r s * m s + (weight r s * B - weight r s * charge s c)) +
        (1-γ α) * (weight r s * gain s (mean μ X) (positive μ X)) ≤ weight r s * T := by
    obtain ⟨u,hu,hv⟩ := with_fallback ha hload hm hi hn hX hc s
    have hbound := mul_le_mul_of_nonneg_left (hv.trans (hopt _ hu)) (weight_nonneg hr s)
    unfold T m B
    linarith only [hbound]
  have hsum := sum_le_sum (s:=univ) (fun s _ => h s)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,← sum_mul,weight_sum,one_mul,one_mul,hc'] at hsum
  change (1-r)*M ≤ ∑ s, weight r s * m s at hm'
  change r/2*S ≤ _ at hg
  change γ α*(M+B) + ((1-γ α)*S/2 - γ α*(M+B))/(2*L) ≤ T
  rw [div_eq_mul_one_div _ (2*L)]
  change γ α*(M+B) + ((1-γ α)*S/2 - γ α*(M+B))*r ≤ T
  change γ α * ((∑ s, weight r s*m s)+(B-r*B)) +
    (1-γ α)*(∑ s, weight r s*gain s (mean μ X) (positive μ X)) ≤ T at hsum
  linarith only [hsum,mul_le_mul_of_nonneg_left hm' (γpos ha).le,
    mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr (γle ha))]

end FreeOrder.FullInfo.Split
end
