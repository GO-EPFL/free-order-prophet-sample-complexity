import FreeOrder.FullInfo.GroupMass
import FreeOrder.FullInfo.Reserve

/-! A strict full-information bound for a group of labels. The extra
column may carry zero layer width. It records the marginal probabilities
at a fixed threshold throughout approximation. -/
noncomputable section
open Cert Cert.Path Cert.Order Cert.RealBridge Finset MeasureTheory Filter
open scoped Topology
namespace FreeOrder.FullInfo
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {p : I → Profile} {Q : I → L → ℝ} {d : L → ℝ} {α b : ℝ} {A T : I → ℝ → ℝ}

/-- The profile input isolated from all discretization and stopping steps. -/
def loadEstimate (α : ℝ) : Prop :=
  ∀ q : Profile, IntegrableOn (q.rate α) (Set.Ioi 0) ∧ q.Load α ≤ 1-q.a/2000

lemma reserve_at_level (hp : Family p) (ha : Params α) (hload : loadEstimate α)
    (hQ : Tails Q) (hd : ∀ k, 0 ≤ d k) (ht : Bellman A T)
    (harea : ∀ i q, q ∈ Set.Icc (0:ℝ) 1 → area Q d i q ≤ A i q)
    (hA : ∀ i, 0 ≤ A i 1)
    (s : Finset I) {i : I} (hi : i ∈ s) (hb : 0 ≤ b) (hB : ∀ j ∈ s, b ≤ A j 1)
    {m : ℕ} (hm : 0 < m) (hn : Near p Q (1/m)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ o : List I, o.Nodup ∧
      γ α * (benchmark Q d - (∑ k, d k)*Fintype.card I*(3/m)) +
      b * ((p i).prob r * (∏ j ∈ sᶜ, (1-(p j).prob r))^2) / 8000 ≤ evaluate T o := by
  obtain ⟨o,ho,he⟩ := Reserve.family_with_reserve hp ha hm A T ht hA (fun i => hload (p i))
  refine ⟨o,ho,le_trans (add_le_add ?_ ?_) he⟩
  · apply mul_le_mul_of_nonneg_left _ (γpos ha).le
    refine le_trans (b := ∑ t, earning (area Q d) m t * size p m t) ?_ ?_
    · rw [totalScore]
      have hh := Finset.sum_le_sum (s:=Finset.univ) (fun k _ =>
        mul_le_mul_of_nonneg_left (hp.approxScore hQ hm hn k) (hd k))
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at hh
      rw [benchmark,mul_assoc]
      exact hh
    · apply Finset.sum_le_sum
      intro t _
      have hq := quotaIn hm t
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (harea _ _ ⟨hq.1.le,hq.2⟩) hq.1.le) (lengthP _ t.2.isLt).le
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (mul_le_mul_of_nonneg_left (group_weight_single_level s hp hr hi) hb).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (s := s) (g := fun j => (p j).a * A j 1) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => mul_nonneg (p j).ap.le (hA j))
    intro j hj
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (hB j hj) (p j).ap.le

theorem tails_with_group [Nontrivial I] (ha : Params α) (hload : loadEstimate α)
    (hQ : Tails Q) (hd : ∀ k, 0 ≤ d k) (ht : Bellman A T)
    (harea : ∀ i q, q ∈ Set.Icc (0:ℝ) 1 → area Q d i q ≤ A i q)
    (hA : ∀ i, 0 ≤ A i 1) (k : L)
    (s : Finset I) {i : I} (hi : i ∈ s) (hb : 0 ≤ b) (hB : ∀ j ∈ s, b ≤ A j 1) :
    ∃ o : List I, Full o ∧ γ α * benchmark Q d +
      b * (Q i k * (∏ j ∈ sᶜ, (1-Q j k))^2) / 8000 ≤ evaluate T o := by
  have ht' : Bellman (area Q d) T := fun j q hq x =>
    (add_le_add (harea _ _ hq) le_rfl).trans (ht j q hq x)
  obtain ⟨o,ho,hmax⟩ := bestOrder (hQ.noLoss ht')
  refine ⟨o,ho,?_⟩
  have he (m : ℕ) : ∃ x : I → ℝ, (∀ j, |x j - Q j k| ≤ 1/(m+1:ℕ)) ∧
      γ α * (benchmark Q d - (∑ t, d t)*Fintype.card I*(3/(m+1:ℕ))) +
      b * (x i * (∏ j ∈ sᶜ, (1-x j))^2) / 8000 ≤ evaluate T o := by
    have hm := Nat.succ_pos m
    have hd' : 1/((m+1:ℕ):ℝ) ∈ Set.Ioc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hm)⟩
    obtain ⟨p,hp,hn⟩ := hQ.approximate hd'
    obtain ⟨r,hr,hr'⟩ := hn k
    obtain ⟨u,hu,he⟩ := reserve_at_level hp ha hload hQ hd ht harea hA s hi hb hB hm hn hr
    exact ⟨_,hr',he.trans (hmax u hu)⟩
  choose x hx hle using he
  have hlim (c : ℝ) : Tendsto (fun m : ℕ => c / ((m+1:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
  have hxlim (j : I) : Tendsto (fun m => x m j) atTop (𝓝 (Q j k)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim 1)
      (fun _ => norm_nonneg _) ?_
    intro m
    simp only [Real.norm_eq_abs]
    exact hx m j
  have hprod := tendsto_finsetProd sᶜ (fun j _ => (hxlim j).const_sub 1)
  have h1 := ((tendsto_const_nhds (x:=benchmark Q d)).sub
    ((hlim 3).const_mul ((∑ t, d t)*Fintype.card I))).const_mul (γ α)
  rw [mul_zero, sub_zero] at h1
  have h2 := (((hxlim i).mul (hprod.pow 2)).const_mul b).div_const 8000
  exact le_of_tendsto (h1.add h2) (Filter.Eventually.of_forall hle)

open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : I → Ω → ℝ} {δ : ℝ}

def levelGrid (μ : Measure Ω) (X : I → Ω → ℝ) (δ : ℝ) (n : ℕ) (y : ℝ)
    (i : I) (j : Option (Fin n)) : ℝ :=
  reach μ (X i) (j.elim y (fun t => height δ (t.val+1)))

def widths (δ : ℝ) {n : ℕ} : Option (Fin n) → ℝ := fun j => j.elim 0 (fun _ => δ)

omit [DecidableEq I] [Fintype I] in
lemma level_tails (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℝ)
    (δ : ℝ) (n : ℕ) (y : ℝ) : Tails (levelGrid μ X δ n y) := by
  refine ⟨fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩,fun k l => ?_⟩
  let t := fun j : Option (Fin n) => j.elim y (fun j => height δ (j.val+1))
  rcases le_total (t k) (t l) with h|h
  · exact Or.inr fun i => reachMono μ (X i) h
  exact Or.inl fun i => reachMono μ (X i) h

omit [DecidableEq I] [Fintype I] in
lemma level_area (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℝ)
    (δ : ℝ) (n : ℕ) (y : ℝ) :
    area (levelGrid μ X δ n y) (widths δ) =
      area (qGrid μ X δ n) (fun _ => δ) := by
  funext i q
  simp [area,Fintype.sum_option,widths,levelGrid,qGrid]

omit [DecidableEq I] in
lemma level_benchmark (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℝ)
    (δ : ℝ) (n : ℕ) (y : ℝ) :
    benchmark (levelGrid μ X δ n y) (widths δ) =
      benchmark (qGrid μ X δ n) (fun _ => δ) := by
  simp [benchmark,Fintype.sum_option,widths,exceed,levelGrid,qGrid]

omit [DecidableEq I] [Fintype I] [IsProbabilityMeasure μ] in
lemma option_mean (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w)
    (i : I) : option μ X i 0 = ∫ w, X i w ∂μ := by
  apply integral_congr_ae
  filter_upwards [hn i] with w hw
  exact max_eq_right hw

theorem level_bound [Nontrivial I] (ha : Params α) (hload : loadEstimate α)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hd : 0 ≤ δ) (n : ℕ) (y : ℝ)
    (s : Finset I) {i : I} (hi' : i ∈ s) (hb : 0 ≤ b)
    (hB : ∀ j ∈ s, b ≤ ∫ w, X j w ∂μ) :
    ∃ o : List I, Full o ∧ γ α * benchmark (qGrid μ X δ n) (fun _ => δ) +
      b * (reach μ (X i) y * (∏ j ∈ sᶜ, (1-reach μ (X j) y))^2) / 8000 ≤
        evaluate (option μ X) o := by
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
  have he := tails_with_group ha hload (level_tails μ X δ n y) hw ht harea hnn none
    s hi' hb (fun j hj => by rw [hA]; exact hB j hj)
  rw [level_benchmark] at he
  exact he

theorem strict_group_bound [Nontrivial I] (ha : Params α) (hload : loadEstimate α)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hn : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) (hX : iIndepFun X μ)
    (y : ℝ) (s : Finset I) {i : I} (hi' : i ∈ s) (hb : 0 ≤ b)
    (hB : ∀ j ∈ s, b ≤ ∫ w, X j w ∂μ) :
    ∃ o : List I, Full o ∧ γ α * (∫ w, prophet X w ∂μ) +
      b * (reach μ (X i) y * (∏ j ∈ sᶜ, (1-reach μ (X j) y))^2) / 8000 ≤
        evaluate (option μ X) o := by
  obtain ⟨o,ho,hmax⟩ := bestOrder (priceOption hi)
  refine ⟨o,ho,?_⟩
  have hc := ((Cert.Order.capLimit (prophetInt hi)).sub
    tendsto_one_div_atTop_nhds_zero_nat).const_mul (γ α)
  rw [sub_zero] at hc
  refine le_of_tendsto (hc.add_const _) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm'
  have hd : (0:ℝ) ≤ 1/m := by positivity
  have hu := gridLower hm hi hX hd (m*m)
  rw [show height (1/m) (m*m) = (m:ℝ) by unfold height;rw [Nat.cast_mul];field_simp] at hu
  obtain ⟨u,hf,hv⟩ := level_bound ha hload hm hi hn hd (m*m) y s hi' hb hB
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (γpos ha).le) le_rfl).trans
    (hv.trans (hmax u hf.1))

end FreeOrder.FullInfo
end
