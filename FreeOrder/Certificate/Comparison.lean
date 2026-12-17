import FreeOrder.Certificate.Universal

/-! ## WitnessClock -/
noncomputable section
namespace Cert.Sharp
open RealBridge Path Scalar Order Set Filter Real MeasureTheory intervalIntegral ProbabilityTheory
open scoped Topology BigOperators


variable {b c x y : ℝ}

def off (x : ℝ) := x*(1-log x)
def elapsed (c x : ℝ) := kertz c-primitive c x

theorem offN (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ off x := offsetN hx

theorem offU (hx : x ∈ Icc (0:ℝ) 1) : off x ≤ 1 := by
  rcases hx.1.eq_or_lt with h|h
  · simp [← h,off]
  have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ h.le
  unfold off
  linarith only [h₂,mul_inv_cancel₀ h.ne']

theorem elapsedD (hc : 0 < c) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (elapsed c) (1/(c+off x)) x := by
  have h := (dPrim hc hx).const_sub (kertz c)
  rw [neg_neg] at h
  exact h

theorem elapsedC (hc : 0 < c) : ContinuousOn (elapsed c) (Icc 0 1) :=
  fun _ hx => (elapsedD hc hx).continuousAt.continuousWithinAt

theorem elapsedGap (hc : 0 < c) (hx : 0 ≤ x) (hl : x < y) (hy : y ≤ 1) :
    ∃ z ∈ Ioo x y, y-x = (elapsed c y-elapsed c x)*(c+off z) := by
  have h : Icc x y ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hx hy
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (elapsed c) hl ((elapsedC hc).mono h)
    (fun _ ht => (elapsedD hc (h (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
  have ht := h (Ioo_subset_Icc_self hz)
  rw [(elapsedD hc ht).deriv,div_eq_div_iff
    (show c+off z ≠ 0 from (eqDen hc ht).ne') (sub_pos.mpr hl).ne',one_mul] at he
  exact ⟨z,hz,he⟩

theorem elapsedInc (hc : 0 < c) : StrictMonoOn (elapsed c) (Icc 0 1) := by
  intro x hx y hy h
  obtain ⟨z,hz,he⟩ := elapsedGap hc hx.1 h hy.2
  have hp : 0 < c+off z := eqDen hc ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩
  exact sub_pos.mp (pos_of_mul_pos_left (he ▸ (sub_pos.mpr h) :
    0 < (elapsed c y-elapsed c x)*(c+off z)) hp.le)

theorem elapsed0 (c : ℝ) : elapsed c 0 = 0 := sub_self _
theorem elapsed1 (c : ℝ) : elapsed c 1 = kertz c := by simp [elapsed,primitive]

theorem clockSamples (hc : 0 < c) (hu : c < Scalar.root) :
    ∃ f : ℝ → ℝ, ∀ t ∈ Icc (0:ℝ) 1, f t ∈ Ico (0:ℝ) 1 ∧ elapsed c (f t) = t := by
  have h₁ : 1 < kertz c := isRoot.2.symm.trans_lt (kertzDown hc hu)
  have h : ∀ t ∈ Icc (0:ℝ) 1, ∃ x, x ∈ Ico (0:ℝ) 1 ∧ elapsed c x = t := by
    intro t ht
    have he : t ∈ Icc (elapsed c 0) (elapsed c 1) := by
      rw [elapsed0,elapsed1]
      exact ⟨ht.1,ht.2.trans h₁.le⟩
    obtain ⟨x,hx,hh⟩ := intermediate_value_Icc zero_le_one (elapsedC hc) he
    refine ⟨x,⟨hx.1,hx.2.lt_of_ne ?_⟩,hh⟩
    intro H
    rw [H,elapsed1] at hh
    exact (ht.2.trans_lt h₁).ne hh.symm
  choose! f hf using h
  exact ⟨f,hf⟩

end Cert.Sharp
end

/-! ## WitnessMesh -/
noncomputable section
namespace Cert.Sharp
open RealBridge Path Scalar Order Set Filter Real MeasureTheory intervalIntegral ProbabilityTheory
open scoped Topology BigOperators


variable {b c : ℝ} {n j k : ℕ} {y : ℕ → ℝ}

structure Samples (c : ℝ) (n : ℕ) (y : ℕ → ℝ) : Prop where
  level : ∀ j, j ≤ n → y j ∈ Ico (0:ℝ) 1
  time : ∀ j, j ≤ n → elapsed c (y j) = node n j

theorem sampled (hc : 0 < c) (hu : c < Scalar.root) (hn : 0 < n) :
    ∃ y, Samples c n y := by
  obtain ⟨f,hf⟩ := clockSamples hc hu
  have h := fun j hj => hf _ ⟨nodeN n j,nodeU hn hj⟩
  exact ⟨fun j => f (node n j),fun j hj => (h j hj).1,fun j hj => (h j hj).2⟩

theorem Samples.mem (h : Samples c n y) (hj : j ≤ n) : y j ∈ Icc (0:ℝ) 1 :=
  Ico_subset_Icc_self (h.level _ hj)

theorem Samples.zero (h : Samples c n y) (hc : 0 < c) : y 0 = 0 :=
  (elapsedInc hc).injOn (h.mem (Nat.zero_le _)) (left_mem_Icc.mpr zero_le_one)
    (by rw [h.time _ (Nat.zero_le _),node0,elapsed0])

theorem Samples.rise (h : Samples c n y) (hc : 0 < c)
    (hj : j < k) (hk : k ≤ n) : y j < y k := by
  apply ((elapsedInc hc).lt_iff_lt (h.mem (hj.le.trans hk)) (h.mem hk)).mp
  rw [h.time _ (hj.le.trans hk),h.time _ hk,node,node]
  have hn : 0 < n := by omega
  exact div_lt_div_of_pos_right (by exact_mod_cast hj) (by positivity)

theorem Samples.step (h : Samples c n y) (hc : 0 < c) (hj : j < n) :
    ∃ z ∈ Ioo (y j) (y (j+1)), (n:ℝ)*(y (j+1)-y j) = c+off z := by
  obtain ⟨z,hz,he⟩ := elapsedGap hc (h.mem hj.le).1 (h.rise hc (Nat.lt_succ_self j) hj)
    (h.mem (Nat.succ_le_of_lt hj)).2
  rw [h.time _ hj,h.time _ hj.le,nodeWidth] at he
  have hn : 0 < n := by omega
  exact ⟨z,hz,by rw [he];field_simp⟩

theorem gapBound (hb : b < c) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ → ℝ, Samples c n y → ∀ j, j < n →
      b+off (y (j+1)) ≤ (n:ℝ)*(y (j+1)-y j) := by
  have hc' : ContinuousOn off (Icc 0 1) := cOffset.continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc') (c-b) (sub_pos.mpr hb)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (c+1)).eventually (gt_mem_nhds hδ)]
    with n hn
  intro y hy j hj
  obtain ⟨z,hz,he⟩ := hy.step hc hj
  have ht := hy.mem (Nat.succ_le_of_lt hj)
  have hu : z ∈ Icc (0:ℝ) 1 := ⟨(hy.mem hj.le).1.trans hz.1.le,hz.2.le.trans ht.2⟩
  have hp : 0 < n := by omega
  have hw : y (j+1)-y j ≤ (c+1)/n :=
    (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr (by rw [mul_comm,he];gcongr;exact offU hu)
  have hl : dist (y (j+1)) z < δ := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hz.2)]
    linarith only [hz.1,hw,show (c+1)/n < δ from hn]
  have hm := h _ ht _ hu hl
  rw [Real.dist_eq,abs_lt] at hm
  linarith only [he,hm.2]

end Cert.Sharp
end

/-! ## Design -/
noncomputable section
namespace Cert.Sharp
open RealBridge Path Scalar Order Set Filter Real MeasureTheory intervalIntegral ProbabilityTheory
open scoped Topology BigOperators


variable {b c x : ℝ} {n j k : ℕ}

def cdfAt (n : ℕ) (x : ℝ) := Real.exp (log x/(n-1:ℝ))

theorem cdfMem (hn : 1 < n) (hx : x ∈ Ioo (0:ℝ) 1) : cdfAt n x ∈ Ioo (0:ℝ) 1 := by
  have ha : (1:ℝ) < n := by exact_mod_cast hn
  exact ⟨exp_pos _,exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (Real.log_neg hx.1 hx.2) (sub_pos.mpr ha))⟩

theorem cdfPow (hn : 1 < n) (hx : 0 < x) : cdfAt n x^(n-1) = x := by
  have ha : (1:ℝ) < n := by exact_mod_cast hn
  rw [cdfAt,← Real.exp_nat_mul,Nat.cast_sub hn.le,Nat.cast_one,
    mul_div_cancel₀ _ (sub_pos.mpr ha).ne',Real.exp_log hx]

theorem cdfGap (hn : 1 < n) (hx : 0 < x) :
    (n:ℝ)*x-off x ≤ (n-1:ℝ)*cdfAt n x^n := by
  have ha : (1:ℝ) < n := by exact_mod_cast hn
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (log x/(n-1:ℝ))) (sub_pos.mpr ha).le
  rw [mul_add,mul_div_cancel₀ _ (sub_pos.mpr ha).ne',mul_one] at he
  have hy : cdfAt n x^n = x*cdfAt n x := by
    conv => lhs;arg 2;rw [← Nat.sub_add_cancel hn.le]
    rw [pow_succ,cdfPow hn hx]
  rw [hy,off]
  unfold cdfAt
  linarith only [mul_le_mul_of_nonneg_left he hx.le]

/-- Finite witness. Index j labels a gap in the reward support.
    D j is the probability of being below the top endpoint of that gap. -/
structure Design (b : ℝ) (n : ℕ) (y D : ℕ → ℝ) : Prop where
  many : 1 < n
  zero : y 0 = 0
  active : ∀ j, j < n → D j ∈ Ioo (0:ℝ) 1
  ordered : ∀ j k, j ≤ k → k < n → D j ≤ D k
  prev : ∀ j, j < n → D j^(n-1) = y (j+1)
  gain : ∀ j, j < n → b+(n:ℝ)*y j ≤ (n-1:ℝ)*D j^n

theorem designs (hb : 0 < b) (hu : b < Scalar.root) :
    ∀ᶠ n : ℕ in atTop, ∃ y D, Design b n y D := by
  obtain ⟨c,hbc,hc⟩ := exists_between hu
  have hp := hb.trans hbc
  filter_upwards [eventually_gt_atTop 1,gapBound hbc hp] with n hn hr
  obtain ⟨y,hy⟩ := sampled hp hc (by omega : 0 < n)
  have ht : ∀ j, j < n → y (j+1) ∈ Ioo (0:ℝ) 1 := fun j hj =>
    ⟨(hy.zero hp).symm.trans_lt (hy.rise hp (Nat.succ_pos j) hj),(hy.level _ hj).2⟩
  refine ⟨y,fun j => cdfAt n (y (j+1)),hn,hy.zero hp,
    fun j hj => cdfMem hn (ht j hj),?_,fun j hj => cdfPow hn (ht j hj).1,?_⟩
  · intro j k hj hk
    rcases hj.eq_or_lt with he|he
    · rw [he]
    have ha : (1:ℝ) < n := by exact_mod_cast hn
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (Real.log_lt_log (ht j (hj.trans_lt hk)).1 (hy.rise hp (Nat.succ_lt_succ he) hk)).le
      (sub_pos.mpr ha).le)
  intro j hj
  exact (show b+(n:ℝ)*y j ≤ (n:ℝ)*y (j+1)-off (y (j+1)) by
    linarith only [hr y hy j hj]).trans (cdfGap hn (ht j hj).1)

end Cert.Sharp
end

/-! ## FiniteLaw -/
noncomputable section
namespace Cert.Sharp
open RealBridge Path Scalar Order Set Filter Real MeasureTheory intervalIntegral ProbabilityTheory
open scoped Topology BigOperators


variable {b : ℝ} {n j k : ℕ} {y D : ℕ → ℝ}

/-- Successive gains in continuation value. The zero after n is bookkeeping. -/
def gain (n : ℕ) (D : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => if j+1 = n then 0 else D j*gain n D j

def level (n : ℕ) (D : ℕ → ℝ) (k : ℕ) := ∑ j ∈ Finset.range k, gain n D j
def gap (n : ℕ) (D : ℕ → ℝ) (j : ℕ) := (gain n D j-gain n D (j+1))/(1-D j)
def bonus (n : ℕ) (y D : ℕ → ℝ) (j : ℕ) := (n:ℝ)*y j*gain n D j

theorem level0 (n : ℕ) (D : ℕ → ℝ) : level n D 0 = 0 := by simp [level]
theorem levelNext (n : ℕ) (D : ℕ → ℝ) (j : ℕ) :
    level n D (j+1) = level n D j+gain n D j := by rw [level,Finset.sum_range_succ];rfl

theorem geometricLower {d : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) (hn : 0 < n) :
    1+((n:ℝ)-1)*d^n ≤ ∑ j ∈ Finset.range n, d^j := by
  cases n with
  | zero => omega
  | succ n =>
    have h := Finset.sum_le_sum (s:=Finset.range n)
      (fun j hj => pow_le_pow_of_le_one hd.1.le hd.2.le
        (show j+1 ≤ n+1 by have := Finset.mem_range.mp hj;omega))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
    rw [Finset.sum_range_succ',Nat.cast_succ,add_sub_cancel_right,pow_zero,add_comm]
    exact add_le_add h le_rfl

namespace Design
variable (h : Design b n y D)
include h

theorem pos : 0 < n := lt_trans Nat.one_pos h.many

theorem gainP (hj : j < n) : 0 < Sharp.gain n D j := by
  induction j with
  | zero => exact zero_lt_one
  | succ j ih =>
    rw [Sharp.gain,if_neg hj.ne]
    exact mul_pos (h.active j (by omega)).1 (ih (by omega))

theorem terminal : Sharp.gain n D n = 0 := by
  have hh := h.pos
  cases n with
  | zero => omega
  | succ n => rw [Sharp.gain,if_pos rfl]

theorem paid (hj : j < n) :
    gap n D j*(1-D j) = Sharp.gain n D j-Sharp.gain n D (j+1) :=
  div_mul_cancel₀ _ (sub_pos.mpr (h.active j hj).2).ne'

theorem ordinary (hj : j+1 < n) : gap n D j = Sharp.gain n D j := by
  have ht := sub_pos.mpr (h.active j (by omega)).2
  rw [gap,div_eq_iff ht.ne',Sharp.gain,if_neg hj.ne]
  ring

theorem gapP (hj : j < n) : 0 < gap n D j := by
  rcases Nat.eq_or_lt_of_le (show j+1 ≤ n from hj) with he|he
  · rw [gap,he,h.terminal,sub_zero]
    exact div_pos (h.gainP hj) (sub_pos.mpr (h.active j hj).2)
  rw [h.ordinary he]
  exact h.gainP hj

theorem levelP : 0 < level n D n :=
  Finset.sum_pos (fun _ hj => h.gainP (Finset.mem_range.mp hj)) ⟨0,Finset.mem_range.mpr h.pos⟩

theorem telescoping (hk : k ≤ n) :
    ∑ j ∈ Finset.range k, gap n D j*(1-D j) = 1-Sharp.gain n D k := by
  refine (Finset.sum_congr rfl (fun j hj => h.paid ((Finset.mem_range.mp hj).trans_le hk))).trans ?_
  rw [Finset.sum_range_sub']
  rfl

end Design

end Cert.Sharp
end

/-! ## GapTotal -/
noncomputable section
namespace Cert.Sharp
open RealBridge Path Scalar Order Set Filter Real MeasureTheory intervalIntegral ProbabilityTheory
open scoped Topology BigOperators


variable {b : ℝ} {n j : ℕ} {y D : ℕ → ℝ}
variable (h : Design b n y D)
include h

theorem Design.bonusNext (hj : j+1 < n) :
    bonus n y D (j+1) = (n:ℝ)*D j^n*Sharp.gain n D j := by
  have ht : j < n := by omega
  rw [bonus,← h.prev j ht,Sharp.gain,if_neg hj.ne]
  have he : D j^(n-1)*D j = D j^n := by rw [← pow_succ,Nat.sub_add_cancel h.pos]
  rw [← he]
  ring

theorem Design.cell (hj : j < n) :
    (1+b)*Sharp.gain n D j + (bonus n y D j-bonus n y D (j+1)) ≤ gap n D j*(1-D j^n) := by
  have hg := mul_le_mul_of_nonneg_right (h.gain j hj) (h.gainP hj).le
  rcases Nat.eq_or_lt_of_le (show j+1 ≤ n from hj) with he|he
  · have hh : bonus n y D (j+1) = 0 := by rw [bonus,he,h.terminal,mul_zero]
    have hp : gap n D j*(1-D j^n) = Sharp.gain n D j*∑ a ∈ Finset.range n, D j^a := by
      rw [← geom_sum_mul_neg,mul_left_comm,h.paid hj,he,h.terminal,sub_zero,mul_comm]
    rw [hh,sub_zero,hp,bonus]
    linarith only [hg,mul_le_mul_of_nonneg_left (geometricLower (h.active j hj) h.pos)
      (h.gainP hj).le]
  rw [h.ordinary he,h.bonusNext he,bonus]
  linarith only [hg]

theorem Design.total :
    (1+b)*level n D n ≤ ∑ j ∈ Finset.range n, gap n D j*(1-D j^n) := by
  have he := Finset.sum_le_sum (s:=Finset.range n)
    (fun _ hj => h.cell (Finset.mem_range.mp hj))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub'] at he
  simpa only [bonus,h.zero,h.terminal,mul_zero,zero_mul,sub_zero,add_zero] using! he

end Cert.Sharp
end

/-! ## PayoutLaw -/
noncomputable section
namespace Cert.Sharp
open RealBridge Path Scalar Order Set Filter Real MeasureTheory intervalIntegral ProbabilityTheory
open scoped Topology BigOperators


variable {b : ℝ} {n j k : ℕ} {y D : ℕ → ℝ}

def prize (n : ℕ) (D : ℕ → ℝ) (j : ℕ) (s : ℝ) :=
  if D j < s then gap n D j else 0
def offer (n : ℕ) (D : ℕ → ℝ) (s : ℝ) :=
  ∑ j ∈ Finset.range n, prize n D j s

theorem finiteSupport (n : ℕ) (D : ℕ → ℝ) : (Set.range (offer n D)).Finite := by
  let f := fun a : Finset ℕ => ∑ j ∈ a, gap n D j
  refine ((Finset.range n).powerset.finite_toSet.image f).subset ?_
  rintro _ ⟨s,rfl⟩
  refine ⟨(Finset.range n).filter (fun j => D j < s),Finset.mem_powerset.mpr
    (Finset.filter_subset ..),?_⟩
  exact Finset.sum_filter _ _

theorem prizeM (n : ℕ) (D : ℕ → ℝ) (j : ℕ) : Measurable (prize n D j) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

theorem offerM (n : ℕ) (D : ℕ → ℝ) : Measurable (offer n D) :=
  Finset.measurable_fun_sum _ (fun j _ => prizeM n D j)

theorem prefixSum (f : ℕ → ℝ) (hk : k ≤ n) :
    (∑ j ∈ Finset.range n, if j < k then f j else 0) = ∑ j ∈ Finset.range k, f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨h.trans_le hk,h⟩⟩

variable (h : Design b n y D)
include h

theorem Design.prizeN (hj : j < n) (s : ℝ) : 0 ≤ prize n D j s := by
  unfold prize
  split
  · exact (h.gapP hj).le
  exact le_rfl

theorem Design.offerN (s : ℝ) : 0 ≤ offer n D s :=
  Finset.sum_nonneg (fun _ hj => h.prizeN (Finset.mem_range.mp hj) s)

theorem Design.offMono : Monotone (offer n D) := by
  intro s t hst
  apply Finset.sum_le_sum
  intro j hj
  by_cases he : D j < s
  · simp only [prize,if_pos he,if_pos (he.trans_le hst),le_refl]
  rw [prize,if_neg he]
  exact h.prizeN (Finset.mem_range.mp hj) _

theorem Design.stopAt (hk : k < n) (s : ℝ) :
    max (level n D k) (offer n D s) =
      ∑ j ∈ Finset.range n, if j < k then Sharp.gain n D j else prize n D j s := by
  rw [level,← prefixSum _ hk.le]
  let a := fun j => if j < k then Sharp.gain n D j else 0
  let f := fun j => if j < k then Sharp.gain n D j else prize n D j s
  have h₁ : ∀ j ∈ Finset.range n, a j ≤ f j := by
    intro j hj
    unfold a f
    split
    · exact le_rfl
    exact h.prizeN (Finset.mem_range.mp hj) _
  have h₂ : ∀ j ∈ Finset.range n, prize n D j s ≤ f j := by
    intro j hj
    unfold f
    split
    · rename_i hjk
      rw [prize,h.ordinary (show j+1 < n from by omega)]
      split
      · exact le_rfl
      exact (h.gainP (Finset.mem_range.mp hj)).le
    exact le_rfl
  apply le_antisymm (max_le (Finset.sum_le_sum h₁) (Finset.sum_le_sum h₂))
  rcases le_or_gt s (D k) with hs|hs
  · refine le_trans ?_ (le_max_left _ _)
    apply Finset.sum_le_sum
    intro j hj
    unfold f a
    split
    · exact le_rfl
    rename_i hjk
    have hl := hs.trans (h.ordered k j (le_of_not_gt hjk) (Finset.mem_range.mp hj))
    rw [prize,if_neg hl.not_gt]
  refine le_trans ?_ (le_max_right _ _)
  apply Finset.sum_le_sum
  intro j _
  unfold f
  split
  · rename_i hjk
    rw [prize,if_pos ((h.ordered j k hjk.le hk).trans_lt hs),
      h.ordinary (show j+1 < n from by omega)]
  exact le_rfl

end Cert.Sharp
end

/-! ## IndependentDraws -/
noncomputable section
namespace Cert.Sharp
open RealBridge Path Scalar Order Set Filter Real MeasureTheory intervalIntegral ProbabilityTheory
open scoped Topology BigOperators


def unitLaw : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
instance unitIsProb : IsProbabilityMeasure unitLaw :=
  ⟨by rw [unitLaw,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.ofReal_one]⟩

abbrev State (n : ℕ) := Fin n → ℝ
def samples (n : ℕ) : Measure (State n) := Measure.pi (fun _ => unitLaw)
instance iidIsProb (n : ℕ) : IsProbabilityMeasure (samples n) := by unfold samples;infer_instance

def draw (n : ℕ) (i : Fin n) (w : State n) := w i
def offers (n : ℕ) (D : ℕ → ℝ) (i : Fin n) (w : State n) := offer n D (draw n i w)

variable {n : ℕ} {D : ℕ → ℝ} {x : ℝ}

theorem unitCdf (hx : x ∈ Ioo (0:ℝ) 1) : unitLaw.real (Iic x) = x := by
  rw [measureReal_def,unitLaw,Measure.restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,
    inf_eq_right.mpr hx.2.le,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hx.1.le]

theorem drawM (n : ℕ) (i : Fin n) : Measurable (draw n i) := measurable_pi_apply _

theorem drawP (i : Fin n) : MeasurePreserving (draw n i) (samples n) unitLaw :=
  measurePreserving_eval (fun _ => unitLaw) i

theorem drawCdf (hx : x ∈ Ioo (0:ℝ) 1) (i : Fin n) :
    (samples n).real (draw n i ⁻¹' Iic x) = x := by
  rw [measureReal_def,(drawP i).measure_preimage measurableSet_Iic.nullMeasurableSet]
  exact unitCdf hx

theorem drawIndependent (n : ℕ) : iIndepFun (draw n) (samples n) :=
  iIndepFun_pi (μ:=fun _ : Fin n => unitLaw) (X:=fun _ => id)
    (fun _ => measurable_id.aemeasurable)

theorem offersM (n : ℕ) (D : ℕ → ℝ) (i : Fin n) : Measurable (offers n D i) :=
  (offerM n D).comp (drawM n i)

theorem iid (n : ℕ) (D : ℕ → ℝ) : iIndepFun (offers n D) (samples n) :=
  iIndepFun_pi (μ:=fun _ : Fin n => unitLaw) (X:=fun _ => offer n D)
    (fun _ => (offerM _ _).aemeasurable)

theorem sameLaw (n : ℕ) (D : ℕ → ℝ) (i : Fin n) :
    (samples n).map (offers n D i) = unitLaw.map (offer n D) := by
  rw [← (drawP i).map_eq,Measure.map_map (offerM _ _) (drawM _ _)]
  rfl

variable [NeZero n]

theorem extremeCdf (hx : x ∈ Ioo (0:ℝ) 1) :
    (samples n).real (prophet (draw n) ⁻¹' Iic x) = x^n := by
  have he : prophet (draw n) ⁻¹' Iic x = ⋂ i ∈ Finset.univ, draw n i ⁻¹' Iic x := by
    ext w
    simp only [mem_preimage,mem_Iic,prophet,Finset.sup'_apply,Finset.sup'_le_iff,mem_iInter]
  rw [he,measureReal_def,(drawIndependent n).measure_inter_preimage_eq_mul
    (sets:=fun _ => Iic x) _ (fun _ _ => measurableSet_Iic),ENNReal.toReal_prod]
  simp only [← measureReal_def,drawCdf hx,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem peakOffer {b : ℝ} {y : ℕ → ℝ} (h : Design b n y D) (w : State n) :
    prophet (offers n D) w = offer n D (prophet (draw n) w) := by
  rw [prophet,prophet,Finset.sup'_apply,Finset.sup'_apply]
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Fin n)) (fun j => draw n j w)
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun j hj =>
    h.offMono (Finset.le_sup' (fun k => draw n k w) hj)) ?_
  rw [he]
  exact Finset.le_sup' (fun k => offers n D k w) hi

end Cert.Sharp
end

/-! ## OfferIncome -/
noncomputable section
namespace Cert.Sharp
open RealBridge Path Scalar Order Set Filter Real MeasureTheory intervalIntegral ProbabilityTheory
open scoped Topology BigOperators


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Y : Ω → ℝ} {n k j : ℕ} {D : ℕ → ℝ}

omit [MeasurableSpace Ω] in
theorem prizeAs (Y : Ω → ℝ) (n : ℕ) (D : ℕ → ℝ) (j : ℕ) :
    (fun w => prize n D j (Y w)) =
      (Y ⁻¹' Iic (D j))ᶜ.indicator (fun _ => gap n D j) := by
  funext w
  simp [Set.indicator,prize]

theorem prizeI (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : Measurable Y)
    (n : ℕ) (D : ℕ → ℝ) (j : ℕ) : Integrable (fun w => prize n D j (Y w)) μ := by
  rw [prizeAs]
  exact (integrable_const _).indicator (measurableSet_Iic.preimage hm).compl

theorem offersI (n : ℕ) (D : ℕ → ℝ) (i : Fin n) :
    Integrable (offers n D i) (samples n) :=
  integrable_finsetSum (Finset.range n) (fun j _ => prizeI _ (drawM n i) n D j)

theorem prizeMean (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : Measurable Y)
    (n : ℕ) (D : ℕ → ℝ) (j : ℕ) :
    (∫ w, prize n D j (Y w) ∂μ) = gap n D j*(1-μ.real (Y ⁻¹' Iic (D j))) := by
  have he := integral_indicator_const (μ:=μ) (s:=(Y ⁻¹' Iic (D j))ᶜ)
    (gap n D j) (measurableSet_Iic.preimage hm).compl
  rw [← prizeAs,smul_eq_mul,measureReal_compl (measurableSet_Iic.preimage hm),
    probReal_univ,mul_comm] at he
  exact he

theorem swapEarlier (hk : k ≤ n) (a g : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, if j < k then a j else g j) =
    (∑ j ∈ Finset.range k, a j) + ((∑ j ∈ Finset.range n, g j)-(∑ j ∈ Finset.range k, g j)) := by
  rw [← prefixSum a hk,← prefixSum g hk,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  split <;> ring

variable {b : ℝ} {y : ℕ → ℝ} (h : Design b n y D)
include h

theorem Design.oneDraw (i : Fin n) (hk : k < n) :
    option (samples n) (offers n D) i (level n D k) = level n D (k+1) := by
  let A := fun (j : ℕ) w => if j < k then Sharp.gain n D j else prize n D j (draw n i w)
  have hi : ∀ j, Integrable (A j) (samples n) := by
    intro j
    by_cases hj : j < k
    · simp only [A,if_pos hj]
      exact integrable_const _
    simp only [A,if_neg hj]
    exact prizeI _ (drawM _ _) _ _ _
  have he : (fun w => max (level n D k) (offers n D i w)) =
      fun w => ∑ j ∈ Finset.range n, A j w := funext fun w => h.stopAt hk (draw n i w)
  rw [option,he,MeasureTheory.integral_finsetSum _ (fun j _ => hi j)]
  have ht : ∀ j ∈ Finset.range n, (∫ w, A j w ∂samples n) =
      if j < k then Sharp.gain n D j else gap n D j*(1-D j) := by
    intro j hj
    by_cases h' : j < k
    · simp only [A,if_pos h',MeasureTheory.integral_const,probReal_univ,one_smul]
    simp only [A,if_neg h']
    rw [prizeMean _ (drawM _ _),drawCdf (h.active j (Finset.mem_range.mp hj))]
  rw [Finset.sum_congr rfl ht,swapEarlier hk.le (Sharp.gain n D) (fun j => gap n D j*(1-D j)),
    h.telescoping le_rfl,h.telescoping hk.le,h.terminal,levelNext,level]
  ring

theorem Design.benchmarkLo [NeZero n] :
    (1+b)*level n D n ≤ ∫ w, prophet (offers n D) w ∂samples n := by
  have he := funext (peakOffer h)
  have hm := prophetM (drawM n)
  rw [he]
  unfold offer
  rw [MeasureTheory.integral_finsetSum _ (fun j _ => prizeI _ hm n D j)]
  refine h.total.trans_eq (Finset.sum_congr rfl ?_)
  intro j hj
  rw [prizeMean _ hm,extremeCdf (h.active j (Finset.mem_range.mp hj))]

end Cert.Sharp
end

/-! ## Information -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


open ProbabilityTheory

variable {Ω I : Type*} {X : I → Ω → ℝ} {S T : Finset I} {A B : Set Ω} {i : I}

/-- Information obtainable from exactly the coordinates indexed by S. -/
def Known (X : I → Ω → ℝ) (S : Finset I) (A : Set Ω) : Prop :=
  ∃ B : Set (S → ℝ), MeasurableSet B ∧ A = (fun w (i : S) => X i.val w) ⁻¹' B

theorem allKnown (X : I → Ω → ℝ) (S : Finset I) : Known X S univ :=
  ⟨univ,MeasurableSet.univ,rfl⟩

theorem Known.lift (h : Known X S A) (ht : S ⊆ T) : Known X T A := by
  obtain ⟨B,hb,rfl⟩ := h
  let f := fun (z : T → ℝ) (j : S) => z ⟨j.val,ht j.property⟩
  have hf : Measurable f := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  exact ⟨f ⁻¹' B,hb.preimage hf,rfl⟩

theorem Known.inter (ha : Known X S A) (hb : Known X S B) : Known X S (A ∩ B) := by
  obtain ⟨C,hc,rfl⟩ := ha
  obtain ⟨D,hd,rfl⟩ := hb
  exact ⟨C ∩ D,hc.inter hd,rfl⟩

theorem observed (X : I → Ω → ℝ) (hi : i ∈ S) (x : ℝ) : Known X S {w | X i w < x} :=
  ⟨{z | z ⟨i,hi⟩ < x},measurableSet_lt (measurable_pi_apply _) measurable_const,rfl⟩

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem Known.meas (h : Known X S A) (hm : ∀ i, Measurable (X i)) : MeasurableSet A := by
  obtain ⟨_,hb,rfl⟩ := h
  exact hb.preimage (measurable_pi_lambda _ (fun j => hm j.val))

theorem Known.split (h : Known X S A) (hm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hi : i ∉ S) (x : ℝ) :
    IndepFun (A.indicator (fun _ => (1:ℝ))) (fun w => max x (X i w)) μ := by
  classical
  obtain ⟨B,hb,rfl⟩ := h
  let R : Finset I := {i}
  let f := B.indicator (fun _ => (1:ℝ))
  let g := fun z : R → ℝ => max x (z ⟨i,Finset.mem_singleton_self i⟩)
  have hf : Measurable f := measurable_const.indicator hb
  have hg : Measurable g := measurable_const.max (measurable_pi_apply _)
  have he : IndepFun (fun w => f (fun j : S => X j.val w)) (fun w => max x (X i w)) μ :=
    (hX.indepFun_finset S R (Finset.disjoint_singleton_right.mpr hi) hm).comp hf hg
  convert he using 1
  funext w
  simp [f,Set.indicator]

theorem Known.price (h : Known X S A) (hm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hi : i ∉ S) (x : ℝ) :
    (∫ w, A.indicator (fun w => max x (X i w)) w ∂μ) = μ.real A*option μ X i x := by
  have ha := h.meas hm
  have hh := (h.split hm hX hi x).integral_mul_eq_mul_integral
    (measurable_const.indicator ha).aestronglyMeasurable
    (measurable_const.max (hm i)).aestronglyMeasurable
  rw [integral_indicator_const _ ha,smul_eq_mul,mul_one] at hh
  refine Eq.trans ?_ hh
  apply MeasureTheory.integral_congr_ae
  refine ae_of_all μ fun w => ?_
  by_cases hw : w ∈ A <;> simp [Set.indicator,hw]

end Cert.Order
end

/-! ## Strategies -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


open ProbabilityTheory

variable {Ω I : Type*} [DecidableEq I] {X : I → Ω → ℝ}
variable {S : Finset I} {R A B : Set Ω} {f g : Ω → ℝ}

/-- Payoffs from a single selection, restricted to an event R on which play
    is in progress. S records offers already observed. A branch may use any
    measurable function of all values so far, including when deciding the
    next index. Only fresh indices can be inspected. -/
inductive Play (X : I → Ω → ℝ) : Finset I → Set Ω → (Ω → ℝ) → Prop where
  | leave (S : Finset I) (R : Set Ω) : Play X S R (fun _ => 0)
  | branch {S : Finset I} {R A B : Set Ω} {f g : Ω → ℝ} : Known X S A → Known X S B → Disjoint A B → R = A ∪ B →
      Play X S A f → Play X S B g → Play X S R (fun w => f w+g w)
  | look {S : Finset I} {R C : Set Ω} {i : I} {f : Ω → ℝ} : i ∉ S → C ⊆ R → Known X (insert i S) C →
      Play X (insert i S) C f → Play X S R (fun w => (R \ C).indicator (X i) w+f w)

theorem admissible (T : I → ℝ → ℝ) {o : List I} (ho : o.Nodup)
    (hs : ∀ i ∈ o, i ∉ S) (hr : Known X S R) :
    Play X S R (R.indicator (receipt T X o)) := by
  induction o generalizing S R with
  | nil =>
    have he : R.indicator (receipt T X []) = fun _ => (0:ℝ) := by
      funext w
      simp [Set.indicator,receipt,inspect]
    rw [he]
    exact Play.leave _ _
  | cons i o ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp ho
    have hi := hs i (List.mem_cons_self ..)
    have ht : ∀ j ∈ o, j ∉ insert i S := by
      intro j hj hj'
      rcases Finset.mem_insert.mp hj' with h|h
      · exact hn (h ▸ hj)
      exact hs j (List.mem_cons_of_mem i hj) h
    let C := R ∩ {w | X i w < evaluate T o}
    have hc : Known X (insert i S) C :=
      (hr.lift (Finset.subset_insert i _)).inter
        (observed X (Finset.mem_insert_self i S) (evaluate T o))
    have he : R.indicator (receipt T X (i::o)) =
        fun w => (R \ C).indicator (X i) w+C.indicator (receipt T X o) w := by
      funext w
      by_cases ha : w ∈ R <;> by_cases hb : X i w < evaluate T o <;>
        simp [C,ha,hb,Set.indicator,receipt,inspect]
    rw [he]
    exact Play.look hi inter_subset_left hc (ih hl ht hc)

theorem playReceipt (T : I → ℝ → ℝ) (X : I → Ω → ℝ) {o : List I} (ho : o.Nodup) :
    Play X ∅ univ (receipt T X o) := by
  simpa only [Set.indicator_univ] using
    admissible T ho (fun _ _ => Finset.notMem_empty _) (allKnown X ∅)

end Cert.Order
end

/-! ## StrategyBound -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators

open ProbabilityTheory

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable [DecidableEq I] {X : I → Ω → ℝ}
variable {S : Finset I} {R C : Set Ω} {i : I} {f : Ω → ℝ}

omit [DecidableEq I] in
theorem localBound (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hX : iIndepFun X μ) (hr : Known X S R) (hj : i ∉ S) (hc : C ⊆ R)
    (hC : MeasurableSet C) (x : ℝ) :
    (∫ w, (R \ C).indicator (X i) w ∂μ) + μ.real C*x ≤ μ.real R*option μ X i x := by
  have hR := hr.meas hm
  have h₁ := (hi i).indicator (hR.diff hC)
  have h₂ := (integrable_const (μ:=μ) x).indicator hC
  have h₃ : Integrable (fun w => max x (X i w)) μ := (integrable_const _).sup (hi i)
  have ha := integral_indicator_const (μ:=μ) x hC
  rw [smul_eq_mul] at ha
  rw [← ha,← MeasureTheory.integral_add h₁ h₂,← hr.price hm hX hj x]
  apply integral_mono (h₁.add h₂) (h₃.indicator hR)
  intro w
  by_cases h : w ∈ C
  · simp [Set.indicator,h,hc h]
  by_cases h' : w ∈ R <;> simp [Set.indicator,h,h']

/-- The continuation bound may depend on which indices have been used. -/
structure Ceiling (μ : Measure Ω) (X : I → Ω → ℝ) (B : Finset I → ℝ) : Prop where
  nn : ∀ S, 0 ≤ B S
  step : ∀ S i, i ∉ S → option μ X i (B (insert i S)) ≤ B S

theorem Play.bound {B : Finset I → ℝ} (hp : Play X S R f)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hX : iIndepFun X μ) (hb : Ceiling μ X B) (hr : Known X S R) :
    Integrable f μ ∧ (∫ w, f w ∂μ) ≤ μ.real R*B S := by
  induction hp with
  | leave S R =>
    refine ⟨integrable_const _,?_⟩
    rw [integral_zero]
    exact mul_nonneg measureReal_nonneg (hb.nn _)
  | branch ha hc hd he _ _ ih jh =>
    obtain ⟨hf,h₁⟩ := ih ha
    obtain ⟨hg,h₂⟩ := jh hc
    refine ⟨hf.add hg,?_⟩
    rw [MeasureTheory.integral_add hf hg,he,measureReal_union hd (hc.meas hm),add_mul]
    exact add_le_add h₁ h₂
  | @look S R C i f hj hc hC _ ih =>
    obtain ⟨hf,h₁⟩ := ih hC
    have ha := (hi i).indicator ((hr.meas hm).diff (hC.meas hm))
    refine ⟨ha.add hf,?_⟩
    rw [MeasureTheory.integral_add ha hf]
    exact (add_le_add le_rfl h₁).trans ((localBound hm hi hX hr hj hc (hC.meas hm) _).trans
      (mul_le_mul_of_nonneg_left (hb.step S i hj) measureReal_nonneg))

theorem Play.start {B : Finset I → ℝ} (hp : Play X ∅ univ f)
    (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hX : iIndepFun X μ) (hb : Ceiling μ X B) :
    Integrable f μ ∧ (∫ w, f w ∂μ) ≤ B ∅ := by
  simpa only [probReal_univ,one_mul] using hp.bound hm hi hX hb (allKnown X ∅)

end Cert.Order
end

/-! ## BestOrder -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators

open ProbabilityTheory

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable [DecidableEq I] [Fintype I] {X : I → Ω → ℝ}

def Fresh (S : Finset I) (l : List I) := l.Nodup ∧ ∀ i ∈ l, i ∉ S

def skip (T : I → ℝ → ℝ) (S : Finset I) (i : I) (x : ℝ) := if i ∈ S then x else T i x

omit [Fintype I] in
theorem skipValue (T : I → ℝ → ℝ) (S : Finset I) (l : List I) :
    evaluate (skip T S) l = evaluate T (l.filter fun i => decide (i ∉ S)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i ∈ S
    · simp [evaluate,skip,h,ih]
    rw [evaluate,skip,if_neg h,ih,List.filter_cons_of_pos (by simp [h]),evaluate]

omit [Fintype I] in
theorem freshValue (T : I → ℝ → ℝ) (S : Finset I) (l : List I)
    (h : ∀ i ∈ l, i ∉ S) : evaluate (skip T S) l = evaluate T l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [evaluate,evaluate,skip,if_neg (h _ (List.mem_cons_self ..)),
      ih (fun j hj => h _ (List.mem_cons_of_mem i hj))]

theorem bestFresh (T : I → ℝ → ℝ) (ht : ∀ i x, x ≤ T i x) (S : Finset I) :
    ∃ o, Fresh S o ∧ ∀ a, Fresh S a → evaluate T a ≤ evaluate T o := by
  have h : ∀ i x, x ≤ skip T S i x := by
    intro i x
    rw [skip]
    split
    · exact le_rfl
    exact ht _ _
  obtain ⟨o,ho,hm⟩ := bestOrder h
  refine ⟨o.filter (fun i => decide (i ∉ S)),⟨ho.1.filter _,
    fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2⟩,?_⟩
  intro a ha
  rw [← skipValue,← freshValue T S a ha.2]
  exact hm _ ha.1

theorem bestBound (hi : ∀ i, Integrable (X i) μ) :
    ∃ B : Finset I → ℝ, Ceiling μ X B ∧ ∃ a : List I, a.Nodup ∧ B ∅ = evaluate (option μ X) a := by
  choose o ho hm using bestFresh (option μ X) (priceOption hi)
  refine ⟨fun S => evaluate (option μ X) (o S),⟨?_,?_⟩,o ∅,(ho ∅).1,rfl⟩
  · intro S
    exact hm S [] ⟨List.nodup_nil,by simp⟩
  intro S i hj
  have hn := ho (insert i S)
  have he : i ∉ o (insert i S) := fun h => hn.2 _ h (Finset.mem_insert_self i S)
  refine hm S (i::o (insert i S)) ⟨List.nodup_cons.mpr ⟨he,hn.1⟩,?_⟩
  intro j h
  rcases List.mem_cons.mp h with h|h
  · rwa [h]
  exact fun h' => hn.2 _ h (Finset.mem_insert_of_mem h')

/-- A single permutation of continuation thresholds attains at least the
    expected reward of every admissible history-dependent inspection plan. -/
theorem optimalOrder (hm : ∀ i, Measurable (X i)) (hi : ∀ i, Integrable (X i) μ)
    (hX : iIndepFun X μ) :
    ∃ o : List I, Full o ∧ Play X ∅ univ (receipt (option μ X) X o) ∧
      Integrable (receipt (option μ X) X o) μ ∧
      ∀ f, Play X ∅ univ f → Integrable f μ ∧
        (∫ w, f w ∂μ) ≤ ∫ w, receipt (option μ X) X o w ∂μ := by
  obtain ⟨B,hb,a,ha,he⟩ := bestBound hi
  obtain ⟨o,ho,h⟩ := bestOrder (priceOption hi)
  obtain ⟨hint,hv⟩ := realized hm hi hX ho.1
  refine ⟨o,ho,playReceipt _ _ ho.1,hint,fun f hf => ?_⟩
  obtain ⟨h₁,h₂⟩ := hf.start hm hi hX hb
  exact ⟨h₁,h₂.trans (he.le.trans ((h a ha).trans_eq hv.symm))⟩

end Cert.Order
end

/-! ## Sharpness -/
noncomputable section
namespace Cert.Sharp
open RealBridge Path Scalar Order Set Filter Real MeasureTheory intervalIntegral ProbabilityTheory
open scoped Topology BigOperators


variable {b ρ : ℝ} {n : ℕ} {y D : ℕ → ℝ}

theorem Design.value (h : Design b n y D) (o : List (Fin n)) (hl : o.length ≤ n) :
    evaluate (option (samples n) (offers n D)) o = level n D o.length := by
  induction o with
  | nil => exact (level0 _ _).symm
  | cons i l ih =>
    rw [List.length_cons] at hl
    rw [evaluate,ih (by omega),List.length_cons]
    exact h.oneDraw i hl

theorem fullLength {o : List (Fin n)} (ho : Full o) : o.length = n := by
  have he : o.toFinset = Finset.univ := by ext i;simp [ho.2 i]
  rw [← List.toFinset_card_of_nodup ho.1,he,Finset.card_univ,Fintype.card_fin]

theorem Design.online (h : Design b n y D) (f : State n → ℝ)
    (hf : Play (offers n D) ∅ univ f) :
    Integrable f (samples n) ∧ (∫ w, f w ∂samples n) ≤ level n D n := by
  obtain ⟨o,ho,_,_,hh⟩ := optimalOrder (offersM n D) (offersI n D) (iid n D)
  obtain ⟨h₁,h₂⟩ := hh f hf
  rw [(realized (offersM n D) (offersI n D) (iid n D) ho.1).2,
    h.value o (fullLength ho).le,fullLength ho] at h₂
  exact ⟨h₁,h₂⟩

def Hard (ρ : ℝ) (n : ℕ) [NeZero n] : Prop :=
  ∃ X : Fin n → State n → ℝ,
    (∀ i, Measurable (X i) ∧ Integrable (X i) (samples n) ∧
      (∀ w, 0 ≤ X i w) ∧ (Set.range (X i)).Finite) ∧
    (∀ i j, (samples n).map (X i) = (samples n).map (X j)) ∧
    iIndepFun X (samples n) ∧
    0 < (∫ w, prophet X w ∂samples n) ∧
    ∀ f, Play X ∅ univ f → Integrable f (samples n) ∧
      (∫ w, f w ∂samples n) < ρ*(∫ w, prophet X w ∂samples n)

theorem Design.hard [NeZero n] (h : Design b n y D)
    (hb : 0 < b) (hp : 0 < ρ) (hr : 1 < ρ*(1+b)) : Hard ρ n := by
  have h₀ := h.levelP
  have h₁ := h.benchmarkLo
  refine ⟨offers n D,fun i => ⟨offersM _ _ _,offersI _ _ _,fun _ => h.offerN _,
    (finiteSupport n D).subset ?_⟩,fun i j => (sameLaw n D i).trans (sameLaw n D j).symm,
    iid n D,lt_of_lt_of_le (mul_pos (by positivity) h₀) h₁,fun f hf => ?_⟩
  · rintro _ ⟨w,rfl⟩
    exact ⟨draw n i w,rfl⟩
  obtain ⟨hi,hu⟩ := h.online f hf
  have hs := mul_lt_mul_of_pos_right hr h₀
  rw [one_mul,mul_assoc] at hs
  exact ⟨hi,hu.trans_lt (hs.trans_le (mul_le_mul_of_nonneg_left h₁ hp.le))⟩

theorem chooseRate (hr : fraction < ρ) :
    0 < ρ ∧ ∃ b, 0 < b ∧ b < Scalar.root ∧ 1 < ρ*(1+b) := by
  have hp := (γpos calibrated).trans hr
  have hh : 1 < ρ*(1+Scalar.root) := (div_lt_iff₀ (add_pos zero_lt_one calibrated.pos)).mp hr
  have ht : max 0 (1/ρ-1) < Scalar.root := by
    apply max_lt calibrated.pos
    rw [sub_lt_iff_lt_add,div_lt_iff₀ hp,add_comm,mul_comm]
    exact hh
  obtain ⟨b,hb,hu⟩ := exists_between ht
  obtain ⟨hl,h₁⟩ := max_lt_iff.mp hb
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hp,add_comm,mul_comm] at h₁
  exact ⟨hp,b,hl,hu,h₁⟩

/-- For every better proposed ratio, every sufficiently large horizon
    admits an independent identical finite-support counterexample. -/
theorem sharp (hr : fraction < ρ) : ∀ᶠ n : ℕ in atTop, Hard ρ (n+1) := by
  obtain ⟨hp,b,hb,hu,hh⟩ := chooseRate hr
  have ht : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  filter_upwards [ht.eventually (designs hb hu)] with n h
  obtain ⟨y,D,hD⟩ := h
  exact hD.hard hb hp hh

end Cert.Sharp
end

/-! ## Comparison -/
noncomputable section
namespace Cert.Order
open RealBridge Path Set Filter Real MeasureTheory intervalIntegral
open scoped Topology BigOperators


open ProbabilityTheory Scalar
open Large hiding root
open Sharp

/-- A uniform guarantee by fixed-order, deterministic continuation thresholds. -/
def Guaranteed (r : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) [NeZero n] (X : Fin n → Ω → ℝ), (∀ i, Measurable (X i)) →
    (∀ i, Integrable (X i) μ) → (∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) → iIndepFun X μ →
    ∃ o : List (Fin n), Full o ∧ Integrable (receipt (option μ X) X o) μ ∧
      r*(∫ w, prophet X w ∂μ) ≤ ∫ w, receipt (option μ X) X o w ∂μ

/-- The more permissive benchmark for comparing constants. Only i.i.d.
    finite-support laws need be handled. Full-history strategies may adapt
    both the next index and the acceptance decision. -/
def AdaptiveIID (r : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) [NeZero n] (X : Fin n → Ω → ℝ), (∀ i, Measurable (X i)) →
    (∀ i, Integrable (X i) μ) → (∀ i w, 0 ≤ X i w) → iIndepFun X μ →
    (∀ i, (Set.range (X i)).Finite) → (∀ i j, μ.map (X i) = μ.map (X j)) →
    0 < (∫ w, prophet X w ∂μ) →
    ∃ f, Play X ∅ univ f ∧ Integrable f μ ∧
      r*(∫ w, prophet X w ∂μ) ≤ ∫ w, f w ∂μ

theorem weakest {r : ℝ} (h : Guaranteed r) : AdaptiveIID r := by
  intro Ω m μ hp n hn X hm hi hN hX _ _ _
  obtain ⟨o,ho,hj,hh⟩ := h Ω μ n X hm hi (fun i => ae_of_all _ (hN i)) hX
  exact ⟨_,playReceipt _ _ ho.1,hj,hh⟩

/-- The upper bound and finite examples use no storage assumptions. -/
theorem noLarger {r : ℝ} (h : AdaptiveIID r) : r ≤ fraction := by
  by_contra! h'
  obtain ⟨n,X,hp,hs,hX,ht,hf⟩ := (Sharp.sharp h').exists
  obtain ⟨f,hl,_,hg⟩ := h _ (samples (n+1)) _ X (fun i => (hp i).1)
    (fun i => (hp i).2.1) (fun i => (hp i).2.2.1) hX (fun i => (hp i).2.2.2) hs ht
  exact (hf f hl).2.not_ge hg

/-- Equality of the sharp constants, including the comparison of different
    admissible strategy classes. The only two numerical hypotheses are
    fixed, executable, input-independent Boolean tests. -/
theorem exactConstant
    (small : accepted makeTable = true) (bigOK : verify make panels = true) :
    IsGreatest {r : ℝ | Guaranteed r} fraction ∧
    IsGreatest {r : ℝ | AdaptiveIID r} fraction := by
  have hg : Guaranteed fraction := by
    intro Ω m μ hp n hn X hm hi hN hX
    exact stopBound calibrated calibratedMean small bigOK hm hi hN hX
  exact ⟨⟨hg,fun _ h => noLarger (weakest h)⟩,⟨weakest hg,fun _ h => noLarger h⟩⟩

end Cert.Order
end
