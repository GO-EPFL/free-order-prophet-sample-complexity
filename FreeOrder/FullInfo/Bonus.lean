import FreeOrder.FullInfo.StrongMean
import FreeOrder.Upper.PoissonProduct

/-! Encode an inspection bonus by adding one column to the tail grid.
Give every existing column the same probability floor. This preserves
the order of the columns. The extra area in row i is at most its bonus. -/
noncomputable section
open Cert Cert.RealBridge Cert.Path Cert.Order Finset Filter MeasureTheory
open scoped Topology
namespace FreeOrder.FullInfo
variable {I L : Type*} [Fintype I] [Fintype L]
  {α b w : ℝ} {Q : I → L → ℝ} {d : L → ℝ} {c : I → ℝ} {A T : I → ℝ → ℝ}

def addColumn (Q : I → L → ℝ) (p : I → ℝ) (i : I) : Option L → ℝ
  | none => p i
  | some k => max (Q i k) (p i)

def addWidth (d : L → ℝ) (w : ℝ) : Option L → ℝ
  | none => w
  | some k => d k

def bonusStep (T : I → ℝ → ℝ) (c : I → ℝ) (i : I) (x : ℝ) := T i x + c i

omit [Fintype I] [Fintype L] in
lemma addColumn_tails (hQ : Tails Q) {p : I → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    Tails (addColumn Q p) := by
  constructor
  · intro i k
    cases k with
    | none => exact hp i
    | some k => exact ⟨le_max_of_le_right (hp i).1,max_le (hQ.prob _ _).2 (hp i).2⟩
  rintro (_|k) (_|l)
  · exact Or.inl fun _ => le_rfl
  · exact Or.inl fun _ => le_max_right _ _
  · exact Or.inr fun _ => le_max_right _ _
  rcases hQ.chain k l with h|h
  · exact Or.inl fun i => max_le_max (h i) le_rfl
  exact Or.inr fun i => max_le_max (h i) le_rfl

omit [Fintype I] in
lemma addColumn_area (hQ : Tails Q) (hd : ∀ k, 0 ≤ d k) (hw : 0 ≤ w)
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (i : I) {q : ℝ} :
    area (addColumn Q p) (addWidth d w) i q ≤ area Q d i q + (w+∑ k, d k) * p i := by
  have hs (k : L) : min q (max (Q i k) (p i)) ≤ min q (Q i k) + p i := by
    rw [← min_add_add_right]
    exact min_le_min (le_add_of_nonneg_right (hp _))
      (max_le (le_add_of_nonneg_right (hp _)) (le_add_of_nonneg_left (hQ.prob _ _).1))
  have hh := sum_le_sum (s:=univ) (fun k _ => mul_le_mul_of_nonneg_left (hs k) (hd k))
  simp only [mul_add,sum_add_distrib,← sum_mul] at hh
  simp only [area,Fintype.sum_option,addColumn,addWidth]
  linarith only [hh,mul_le_mul_of_nonneg_left (min_le_right q (p i)) hw]

lemma addColumn_pay (hQ : Tails Q) (hd : ∀ k, 0 ≤ d k)
    {p : I → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    benchmark Q d + w * (1-∏ i, (1-p i)) ≤ benchmark (addColumn Q p) (addWidth d w) := by
  simp only [benchmark,exceed,Fintype.sum_option,addColumn,addWidth]
  rw [add_comm]
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro k _
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (prod_le_prod ?_ ?_) _) (hd k)
  · intro i _
    exact sub_nonneg.mpr (max_le (hQ.prob i k).2 (hp i).2)
  · intro i _
    exact sub_le_sub_left (le_max_left _ _) _

lemma large_column [DecidableEq I] [Nontrivial I] (ha : Params α) (hload : loadEstimate α)
    (hQ : Tails Q) (hd : ∀ k, 0 ≤ d k) (ht : Bellman A T)
    (harea : ∀ i q, q ∈ Set.Icc (0:ℝ) 1 → area Q d i q ≤ A i q)
    (hA : ∀ i, 0 ≤ A i 1) (k : L)
    (s : Finset I) {i : I} (hi : i ∈ s) (hb : 0 ≤ b) (hB : ∀ j ∈ s, b ≤ A j 1)
    {p : I → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hw : 0 ≤ w) (hc : ∀ j, (w+∑ l, d l) * p j = c j) :
    ∃ o : List I, Full o ∧ γ α * (benchmark Q d + w * (1-∏ j, (1-p j))) +
      b * (Q i k * (∏ j ∈ sᶜ, (1-max (Q j k) (p j)))^2) / 8000 ≤
        evaluate (bonusStep T c) o := by
  let B := fun j q => A j q + c j
  have hnn (j : I) : 0 ≤ c j := (hc j) ▸ mul_nonneg
    (add_nonneg hw (sum_nonneg fun t _ => hd t)) (hp j).1
  have ht' : Bellman B (bonusStep T c) := by
    intro j q hq x
    unfold B bonusStep
    linarith only [ht j q hq x]
  have harea' (j : I) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
      area (addColumn Q p) (addWidth d w) j q ≤ B j q := by
    have h := addColumn_area hQ hd hw (fun j => (hp j).1) j (q:=q)
    rw [hc] at h
    exact h.trans (add_le_add (harea j q hq) le_rfl)
  obtain ⟨o,ho,hval⟩ := tails_with_group ha hload (addColumn_tails hQ hp)
    (d := addWidth d w) (by rintro (_|l); exact hw; exact hd l) ht' harea'
    (fun j => add_nonneg (hA j) (hnn j)) (some k) s hi hb
    (fun j hj => (hB j hj).trans (le_add_of_nonneg_right (hnn j)))
  refine ⟨o,ho,le_trans (add_le_add (mul_le_mul_of_nonneg_left (addColumn_pay hQ hd hp)
    (γpos ha).le) ?_) hval⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hb) (by norm_num)


omit [Fintype L] in
lemma column_defect (hc : ∀ i, 0 ≤ c i) {t S : ℝ} (ht : 0 < t) (hS : 0 ≤ S)
    (hSt : S ≤ t) (hct : (∑ i, c i) ≤ t) :
    let B := ∑ i, c i
    B - (S*B+B^2/2)/t ≤ (t-S) * (1-∏ j, (1-c j/t)) := by
  let B := ∑ i, c i
  have hpi (i : I) : c i/t ≤ 1 :=
    (div_le_one ht).mpr ((single_le_sum (fun j _ => hc j) (mem_univ i)).trans hct)
  have h := FreeOrder.Upper.Pooling.product_deficit univ (fun i => c i/t)
    (fun i _ => div_nonneg (hc _) ht.le) (fun i _ => hpi i)
  have hd := h.2.2.2
  rw [← sum_div] at hd
  change B - (S*B+B^2/2)/t ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hSt))
  change _ ≤ (t-S) * (B/t-(B/t)^2/2)
  field_simp
  nlinarith only [mul_nonneg hS (sq_nonneg B)]

theorem bonus_tails [DecidableEq I] [Nontrivial I] (ha : Params α) (hload : loadEstimate α)
    (hQ : Tails Q) (hd : ∀ k, 0 ≤ d k) (ht : Bellman A T)
    (harea : ∀ i q, q ∈ Set.Icc (0:ℝ) 1 → area Q d i q ≤ A i q)
    (hA : ∀ i, 0 ≤ A i 1) (k : L)
    (s : Finset I) {i : I} (hi : i ∈ s) (hb : 0 ≤ b) (hB : ∀ j ∈ s, b ≤ A j 1)
    (hc : ∀ j, 0 ≤ c j) :
    ∃ o : List I, Full o ∧ γ α * (benchmark Q d + ∑ j, c j) +
      b * (Q i k * (∏ j ∈ sᶜ, (1-Q j k))^2) / 8000 ≤ evaluate (bonusStep T c) o := by
  let S := ∑ l, d l
  let B := ∑ j, c j
  have hS : 0 ≤ S := sum_nonneg (fun l _ => hd l)
  have hT (j : I) (x : ℝ) : x ≤ bonusStep T c j x := by
    have h := ht j 0 ⟨le_rfl,zero_le_one⟩ x
    have hh := harea j 0 ⟨le_rfl,zero_le_one⟩
    simp only [area,min_eq_left (hQ.prob j _).1,mul_zero,Finset.sum_const_zero] at hh
    unfold bonusStep
    linarith only [h,hh,hc j]
  obtain ⟨o,ho,hmax⟩ := bestOrder hT
  refine ⟨o,ho,?_⟩
  have hprod : Tendsto (fun n : ℕ => ∏ j ∈ sᶜ, (1-max (Q j k) (c j/n)))
      atTop (𝓝 (∏ j ∈ sᶜ, (1-Q j k))) := by
    apply tendsto_finsetProd
    intro j _
    have h := ((tendsto_const_nhds (x:=Q j k)).max
      (tendsto_const_div_atTop_nhds_zero_nat (c j))).const_sub 1
    rwa [max_eq_left (hQ.prob j k).1] at h
  have hfirst := ((tendsto_const_nhds (x:=benchmark Q d)).add
    ((tendsto_const_div_atTop_nhds_zero_nat (S*B+B^2/2)).const_sub B)).const_mul (γ α)
  rw [sub_zero] at hfirst
  have hsecond := (((hprod.pow 2).const_mul (Q i k)).const_mul b).div_const 8000
  refine le_of_tendsto (hfirst.add hsecond) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop S),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with n hn hsn hbn
  have ht' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp (j : I) : c j/n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (hc j) ht'.le,(div_le_one ht').mpr
      ((single_le_sum (fun t _ => hc t) (mem_univ j)).trans hbn)⟩
  have he (j : I) : ((n:ℝ)-S+∑ t, d t) * (c j/n) = c j := by
    change ((n:ℝ)-S+S) * (c j/n) = c j
    rw [sub_add_cancel,mul_div_cancel₀ _ ht'.ne']
  obtain ⟨u,hu,hval⟩ := large_column ha hload hQ hd ht harea hA k s hi hb hB hp
    (sub_nonneg.mpr hsn) he
  have hl := column_defect hc ht' hS hsn hbn
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl)
    (γpos ha).le) le_rfl).trans (hval.trans (hmax u hu.1))

open ProbabilityTheory
variable [DecidableEq I] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : I → Ω → ℝ} {δ y h K : ℝ}

theorem level_bonus_bound [Nontrivial I] (ha : Params α) (hload : loadEstimate α)
    (hc : ∀ j, 0 ≤ c j)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hd : 0 ≤ δ) (n : ℕ) (y : ℝ)
    (s : Finset I) {i : I} (hi' : i ∈ s) (hb : 0 ≤ b)
    (hB : ∀ j ∈ s, b ≤ ∫ w, X j w ∂μ) :
    ∃ o : List I, Full o ∧ γ α * (benchmark (qGrid μ X δ n) (fun _ => δ) + ∑ j, c j) +
      b * (reach μ (X i) y * (∏ j ∈ sᶜ, (1-reach μ (X j) y))^2) / 8000 ≤
        evaluate (bonusStep (option μ X) c) o := by
  let Q := levelGrid μ X δ n y
  let A := fun j q => if q = (1:ℝ) then ∫ w, X j w ∂μ else area Q (widths δ) j q
  have hat : Bellman (area Q (widths δ)) (option μ X) := by
    unfold Q
    rw [level_area]
    exact isOption hm hi hn hd n
  have hA (j : I) : A j 1 = ∫ w, X j w ∂μ := if_pos rfl
  have ht : Bellman A (option μ X) := by
    intro j q hq x
    by_cases he : q = 1
    · rw [he,hA,sub_self,zero_mul,add_zero]
      exact integral_mono (hi j) ((integrable_const _).sup (hi j)) fun _ => le_max_right _ _
    · unfold A
      rw [if_neg he]
      exact hat j q hq x
  have harea (j : I) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) : area Q (widths δ) j q ≤ A j q := by
    by_cases he : q = 1
    · rw [he,hA,← option_mean hn j]
      simpa using hat j 1 ⟨zero_le_one,le_rfl⟩ 0
    exact (if_neg he).symm.le
  have hnn (j : I) : 0 ≤ A j 1 := by rw [hA]; exact integral_nonneg_of_ae (hn j)
  have hw (j : Option (Fin n)) : 0 ≤ widths δ j := by cases j <;> simp [widths,hd]
  have he := bonus_tails ha hload (level_tails μ X δ n y) hw ht harea hnn none
    s hi' hb (fun j hj => by rw [hA]; exact hB j hj) hc
  rw [level_benchmark] at he
  exact he

theorem strict_group_bonus [Nontrivial I] (ha : Params α) (hload : loadEstimate α)
    (hc : ∀ j, 0 ≤ c j)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hX : iIndepFun X μ)
    (y : ℝ) (s : Finset I) {i : I} (hi' : i ∈ s) (hb : 0 ≤ b)
    (hB : ∀ j ∈ s, b ≤ ∫ w, X j w ∂μ) :
    ∃ o : List I, Full o ∧ γ α * ((∫ w, prophet X w ∂μ) + ∑ j, c j) +
      b * (reach μ (X i) y * (∏ j ∈ sᶜ, (1-reach μ (X j) y))^2) / 8000 ≤
        evaluate (bonusStep (option μ X) c) o := by
  have hx (j : I) (x : ℝ) : x ≤ bonusStep (option μ X) c j x :=
    (priceOption hi j x).trans (le_add_of_nonneg_right (hc _))
  obtain ⟨o,ho,hmax⟩ := bestOrder hx
  refine ⟨o,ho,?_⟩
  have hlim := (((Cert.Order.capLimit (prophetInt hi)).sub
    tendsto_one_div_atTop_nhds_zero_nat).add_const (∑ j, c j)).const_mul (γ α)
  rw [sub_zero] at hlim
  refine le_of_tendsto (hlim.add_const _) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm'
  have hd : (0:ℝ) ≤ 1/m := by positivity
  have hu := gridLower hm hi hX hd (m*m)
  rw [show height (1/m) (m*m) = (m:ℝ) by unfold height;rw [Nat.cast_mul];field_simp] at hu
  obtain ⟨u,hf,hv⟩ := level_bonus_bound ha hload hc hm hi hn hd (m*m) y s hi' hb hB
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) (γpos ha).le) le_rfl).trans
    (hv.trans (hmax u hf.1))

theorem strict_large_mean_bonus [Nontrivial I] (ha : Params α) (hload : loadEstimate α)
    (hc : ∀ j, 0 ≤ c j)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hX : iIndepFun X μ)
    (hK : (∑ i, ∫ w, X i w ∂μ) ≤ K)
    (hy : 0 < y) (hh : 0 < h) (hh' : h ≤ 1/2)
    (i : I) (htail : h ≤ reach μ (X i) y) :
    ∃ o : List I, Full o ∧ γ α * ((∫ w, prophet X w ∂μ) + ∑ j, c j) +
      y*h^2*Real.exp (-4*K/y) / 8000 ≤ evaluate (bonusStep (option μ X) c) o := by
  let p := fun j => reach μ (X j) y
  let s := univ.filter (fun j => h ≤ p j)
  have hMarkov (j : I) : y * p j ≤ ∫ w, X j w ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (hn j) (hi j) y
  have hB (j : I) (hj : j ∈ s) : y*h ≤ ∫ w, X j w ∂μ :=
    (mul_le_mul_of_nonneg_left (mem_filter.mp hj).2 hy.le).trans (hMarkov j)
  have he : i ∈ s := mem_filter.mpr ⟨mem_univ _,htail⟩
  have hu : (∑ j, p j) ≤ K/y := by
    rw [le_div_iff₀ hy,mul_comm,Finset.mul_sum]
    exact (sum_le_sum fun j _ => hMarkov j).trans hK
  have hs (j : I) (hj : j ∈ sᶜ) : p j ≤ 1/2 := by
    by_contra! hv
    exact mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,hh'.trans hv.le⟩)
  have hp := outside_product p (fun _ => measureReal_nonneg) sᶜ hs hu
  have hsq : Real.exp (-4*K/y) ≤ (∏ j ∈ sᶜ, (1-p j))^2 := by
    rw [show -4*K/y = -2*(K/y) + -2*(K/y) by ring,Real.exp_add,← sq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hp 2
  obtain ⟨o,ho,hpay⟩ := strict_group_bonus ha hload hc hm hi hn hX y s he
    (mul_pos hy hh).le hB
  refine ⟨o,ho,le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_
    (by norm_num : (0:ℝ) ≤ 8000))) hpay⟩
  rw [show y*h^2*Real.exp (-4*K/y) = y*h*(h*Real.exp (-4*K/y)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul htail hsq (Real.exp_pos _).le
    (hh.le.trans htail)) (mul_pos hy hh).le

omit [DecidableEq I] [Fintype I] in
theorem mean_to_tail {a : ℝ} (i : I) (hm : Measurable (X i))
    (hi : Integrable (X i) μ) (hu : ∀ᵐ w ∂μ, X i w ≤ 1)
    (ha : 0 < a) (hmean : a ≤ ∫ w, X i w ∂μ) :
    a ≤ 1 ∧ a/2 ≤ reach μ (X i) (a/2) := by
  have h1 := integral_mono_ae hi (integrable_const (μ:=μ) (1:ℝ)) hu
  have he : a ≤ 1 := hmean.trans (by simpa using h1)
  let s := {w | a/2 ≤ X i w}
  have hs : MeasurableSet s := measurableSet_le measurable_const hm
  have h := integral_mono_ae hi ((integrable_const (a/2)).add
    ((integrable_const (1:ℝ)).indicator hs)) (by
      filter_upwards [hu] with w hw
      simp only [Pi.add_apply]
      by_cases hx : w ∈ s
      · rw [Set.indicator_of_mem hx]; linarith
      · rw [Set.indicator_of_notMem hx,add_zero]; exact (not_le.mp hx).le)
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hs),
    integral_const,probReal_univ,one_smul,integral_indicator_const _ hs,smul_eq_mul,mul_one] at h
  refine ⟨he,?_⟩
  change a/2 ≤ μ.real s
  linarith only [h,hmean]

theorem bounded_large_mean [Nontrivial I] {a : ℝ}
    (ha : Params α) (hload : loadEstimate α) (hc : ∀ j, 0 ≤ c j)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hX : iIndepFun X μ)
    (hK : (∑ i, ∫ w, X i w ∂μ) ≤ K)
    (i : I) (hu : ∀ᵐ w ∂μ, X i w ≤ 1)
    (ha' : 0 < a) (hmean : a ≤ ∫ w, X i w ∂μ) :
    ∃ o : List I, Full o ∧ γ α * ((∫ w, prophet X w ∂μ) + ∑ j, c j) +
      a^3 * Real.exp (-8*K/a) / 64000 ≤ evaluate (bonusStep (option μ X) c) o := by
  obtain ⟨h1,h2⟩ := mean_to_tail i (hm i) (hi i) hu ha' hmean
  have hpos : 0 < a/2 := by positivity
  obtain ⟨o,ho,he⟩ := strict_large_mean_bonus ha hload hc hm hi hn hX hK hpos hpos
    (by linarith) i h2
  refine ⟨o,ho,?_⟩
  rw [show -4*K/(a/2) = -8*K/a by ring] at he
  linarith only [he]

end FreeOrder.FullInfo
end
