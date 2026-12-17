import FreeOrder.Upper.GainContinuity

/-! One amplitude works for all rows. We close the family of feasible
tuples by retaining a whole interval of admissible slopes at a possible
atom. At a null profile the relevant cutoff lies in the smooth region. -/
noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology
namespace FreeOrder.Upper.Pooling

abbrev State := ProfileScale × ℝ × ℝ × ℝ

def admissible (b₀ a : ℝ) : Set State := {z |
  z.1.2 ∈ Icc b₀ (1/4) ∧ z.2.1 ∈ Icc (0:ℝ) 1 ∧ z.2.2.1 ∈ Icc (0:ℝ) 1 ∧
    z.2.2.2 ∈ Icc (0:ℝ) 1 ∧
    z.2.1 + z.2.2.1 = 1-z.1.1.val a-z.2.2.2 ∧
    SupportsTail z.1.1.val a (z.2.2.2/a)}

theorem admissible_compact (b₀ a : ℝ) : IsCompact (admissible b₀ a) := by
  let H : Set State := (univ ×ˢ Icc b₀ (1/4)) ×ˢ
    (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
  have hH : IsCompact H := (isCompact_univ.prod isCompact_Icc).prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hfe (x : ℝ) : Continuous (fun z : State => z.1.1.val x) :=
    (continuous_apply x).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  have hc : IsClosed {z : State | z.2.1 + z.2.2.1 = 1-z.1.1.val a-z.2.2.2 ∧
      SupportsTail z.1.1.val a (z.2.2.2/a)} := by
    apply IsClosed.and
    · exact isClosed_eq (by fun_prop) ((continuous_const.sub (hfe a)).sub (by fun_prop))
    simp only [SupportsTail,setOf_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le ((hfe a).add (by fun_prop)) (hfe y)
  have he : admissible b₀ a = H ∩ {z : State | z.2.1 + z.2.2.1 = 1-z.1.1.val a-z.2.2.2 ∧
      SupportsTail z.1.1.val a (z.2.2.2/a)} := by
    ext z
    simp only [admissible,H,mem_setOf_eq,mem_inter_iff,mem_prod,mem_univ,true_and,and_assoc]
  rw [he]
  exact hH.inter_right hc

def baseScore (η a p q e K : ℝ) (z : State) :=
  netGain z.1.1.val z.1.2 η a p q e K z.2.1 z.2.2.1 z.2.2.2

def projectedScore (η : ℝ) (z : State) := prefixGain η (observed z.1)

variable {η a b₀ p q e K κ ζ : ℝ}

lemma baseScore_continuous (hb₀ : 0 < b₀) (ha : 0 < a) (hη : η ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (baseScore η a p q e K) (admissible b₀ a) := by
  intro z hz
  have hb := hb₀.trans_le hz.1.1
  have hg := (profile_gain_continuous (z:=z.1) (Ioo_subset_Ioc_self hη) hb).comp
    (continuousAt_fst (p:=z))
  have hl' : ContinuousAt (fun y : ProfileScale => profileLoss y.1.val y.2 a) z.1 :=
    high_loss_continuous ha hb z.1.1
  have hl := hl'.comp (continuousAt_fst (p:=z))
  have hi := ((RegularPrefix.observe hη.1).integral (z:=z.1) hb).comp (continuousAt_fst (p:=z))
  have hc : Continuous (fun z : State => p*z.2.1 + q*z.2.2.1) := by fun_prop
  have hr : Continuous (fun z : State => K*(z.2.2.1+z.2.2.2)^2) := by fun_prop
  exact ((hg.sub hl).add
    (hc.continuousAt.mul ((continuousAt_const (y:=terminalCoefficient-e)).sub hi))
    |>.sub hr.continuousAt).continuousWithinAt

lemma projectedScore_continuous (hb₀ : 0 < b₀) (hη : η ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (projectedScore η) (admissible b₀ a) := by
  intro z hz
  have hb := hb₀.trans_le hz.1.1
  exact ((prefix_gain_continuous (z:=z.1) hη hb).comp (continuousAt_fst (p:=z))).continuousWithinAt

theorem uniform_adjustment {X : Type*} [TopologicalSpace X] [T2Space X] {S : Set X} (hS : IsCompact S)
    {f g : X → ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hn : ∀ x ∈ S, 0 ≤ g x) (hκ : 0 < κ)
    (hnull : ∀ x ∈ S, g x = 0 → κ ≤ f x) (hζ : 0 < ζ) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ S, κ/2 ≤ f x + ζ*m*g x := by
  let A := {x | x ∈ S ∧ f x ≤ κ/2}
  have hA : IsCompact A :=
    hS.of_isClosed_subset (hS.isClosed.isClosed_le hf continuousOn_const) (fun _ h => h.1)
  by_cases hne : A.Nonempty
  · have hsub : A ⊆ S := fun _ h => h.1
    obtain ⟨x,hx,hx'⟩ := hA.exists_isMinOn hne (hg.mono hsub)
    obtain ⟨y,hy,hy'⟩ := hA.exists_isMinOn hne (hf.mono hsub)
    have hx0 : 0 < g x := lt_of_le_of_ne (hn _ hx.1) (by
      intro he
      linarith only [hnull x hx.1 he.symm,hκ,hx.2])
    obtain ⟨m,hm⟩ := exists_nat_gt ((κ/2-f y)/(ζ*g x))
    have hbig := (div_lt_iff₀ (mul_pos hζ hx0)).mp hm
    refine ⟨m+1,Nat.succ_pos _,?_⟩
    intro z hz
    have hm0 : 0 ≤ ζ*((m+1:ℕ):ℝ) := by positivity
    by_cases he : f z ≤ κ/2
    · have hmem : z ∈ A := ⟨hz,he⟩
      have hxy := mul_le_mul_of_nonneg_left (show g x ≤ g z from hx' hmem) hm0
      rw [Nat.cast_add,Nat.cast_one] at hxy ⊢
      linarith only [hxy,hbig,mul_pos hζ hx0,show f y ≤ f z from hy' hmem]
    exact (not_le.mp he).le.trans (le_add_of_nonneg_right (mul_nonneg hm0 (hn _ hz)))
  refine ⟨1,Nat.one_pos,?_⟩
  intro z hz
  have hh : κ/2 < f z := lt_of_not_ge fun he => hne ⟨z,hz,he⟩
  exact hh.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hn z hz)))

lemma null_state (hb₀ : 0 < b₀) (hη : η ∈ Ioo (0:ℝ) 1)
    (ha : η < a) (ha' : a ≤ b₀/4) {z : State} (hz : z ∈ admissible b₀ a)
    (hnull : projectedScore η z = 0) :
    z.2.2.2 = a * profileTail z.1.1.val a := by
  have hb : z.1.2 ∈ Ioc (0:ℝ) (1/4) := ⟨hb₀.trans_le hz.1.1,hz.1.2⟩
  obtain ⟨s,_,hs⟩ := null_shape hb.1 hη z.1.1.convex z.1.1.continuous
    z.1.1.mono (fun _ h => z.1.1.top h) hnull
  obtain ⟨hlow,hup⟩ := reference_endpoints hb hη.1
  have hmid : a ∈ Ioo (referencePath z.1.2 η) (referencePath z.1.2 1) :=
    ⟨hlow.trans_lt ha,by linarith only [ha',hb₀,hz.1.1,hup]⟩
  have hp := hη.1.trans ha
  have hder := ((refOption_deriv hb.1 ⟨hp,hmid.2⟩).sub_const z.1.2).const_mul s
  have hf : HasDerivAt z.1.1.val (s * -refIntensity z.1.2 a) a := by
    apply hder.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hmid.1 hmid.2] with x hx
    exact shape_values hb.1 hη hs hx
  have h := ProfileSpace.support_unique (p:=z.1.1) hp hz.2.2.2.2.2 hf.differentiableAt
  rw [← h,mul_div_cancel₀ _ hp.ne']

theorem positive_all_profiles (hK : 0 ≤ K) (hq : 0 < q) (hb₀ : 0 < b₀)
    (hpay : 2*K+1 ≤ terminalCoefficient*q/2) :
    ∃ ε η₀ a₀ : ℝ, 0 < ε ∧ 0 < η₀ ∧ 0 < a₀ ∧
    ∀ p ∈ Ioc (0:ℝ) q, ∃ κ > 0,
    ∀ η ∈ Ioo (0:ℝ) η₀, ∀ a ∈ Ioc η a₀, ∀ e ∈ Icc (0:ℝ) ε,
    ∀ ζ > 0, ∃ m : ℕ, 0 < m ∧ ∀ z ∈ admissible b₀ a,
      κ ≤ baseScore η a p q e K z + ζ*m*projectedScore η z := by
  obtain ⟨ε,u,w,hε,hu,hw,hnull⟩ := null_surplus hK hq hb₀ hpay
  refine ⟨ε,min 1 u,min (b₀/4) w,hε,by positivity,by positivity,?_⟩
  intro p hp
  obtain ⟨k,hk,hh⟩ := hnull p hp
  refine ⟨k/2,half_pos hk,?_⟩
  intro η hη a ha e he ζ hζ
  have hη' : η ∈ Ioo (0:ℝ) 1 := ⟨hη.1,hη.2.trans_le (min_le_left _ _)⟩
  apply uniform_adjustment (admissible_compact _ _) (baseScore_continuous hb₀ (hη.1.trans ha.1) hη')
    (projectedScore_continuous hb₀ hη') _ hk _ hζ
  · intro z hz
    exact (prefix_affine (Ioo_subset_Ico_self hη')
      (observed_time z.1 (hb₀.trans_le hz.1.1) hη.1)).1
  · intro z hz hzero
    exact hh η ⟨hη.1,hη.2.trans_le (min_le_right _ _)⟩ a
      ⟨ha.1,ha.2.trans (min_le_right _ _)⟩ z.1.2 hz.1 e he z.1.1.val z.1.1.convex
      z.1.1.continuous z.1.1.mono (fun _ h => z.1.1.top h) hzero _ _ _ hz.2.1.1 hz.2.2.1.1
      (null_state hb₀ hη' ha.1 (ha.2.trans (min_le_left _ _)) hz hzero) hz.2.2.2.2.1

end FreeOrder.Upper.Pooling
end
