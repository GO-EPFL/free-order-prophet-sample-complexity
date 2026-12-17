import FreeOrder.Upper.CutoffRoot

/-! The empirical threshold is a measurable function of the pilot, bonus
rate and inspection time. This follows by inverting the elapsed-time
integral with a strict sublevel test. -/
noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock FreeOrder.Upper.Selector
variable {N M : ℝ → ℝ} {b b' t : ℝ} {Ω : Type*} [MeasurableSpace Ω]

def threshold (N : ℝ → ℝ) (b : ℝ) : ℝ → ℝ :=
  Function.invFun (elapsedTime (comparisonRate N b))

def objective (N : ℝ → ℝ) (b : ℝ) := surplus N b (threshold N b 1)

theorem threshold_flow (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u) (hb : 0 < b) :
    Continuous (threshold N b) ∧ StrictMono (threshold N b) ∧ threshold N b 0 = 0 ∧
      (∀ u, elapsedTime (comparisonRate N b) (threshold N b u) = u) ∧
      ∀ u, HasDerivAt (threshold N b) (comparisonRate N b (threshold N b u)) u := by
  obtain ⟨v,hv,hs,h0,he,hd⟩ := global_flow (rate_continuous hN b)
    (fun x => hb.trans_le (rate_lower hn b x)) (rate_upper hN hn b)
  have hm := clock_strict (rate_continuous hN b) (fun x => hb.trans_le (rate_lower hn b x))
  have eq : threshold N b = v := by
    funext u
    exact (congrArg (threshold N b) (he u).symm).trans (Function.leftInverse_invFun hm.injective _)
  rw [eq]
  exact ⟨hv,hs,h0,he,hd⟩

variable {P : Ω → ℝ → ℝ} {B T : Ω → ℝ}

theorem rate_joint (hP : Measurable (fun z : Ω × ℝ => P z.1 z.2))
    (hB : Measurable B) :
    Measurable (fun z : Ω × ℝ => comparisonRate (P z.1) (B z.1) z.2) := by
  let H := fun z : (Ω × ℝ) × ℝ => if max 0 z.1.2 < z.2 then P z.1.1 z.2 else 0
  have hm : Measurable H :=
    Measurable.ite (measurableSet_lt (measurable_const.max (measurable_snd.comp measurable_fst))
      measurable_snd) (hP.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      measurable_const
  have hi := (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  have he : (fun z : Ω × ℝ => comparisonRate (P z.1) (B z.1) z.2) =
      fun z => B z.1 + ∫ x, H (z,x) := by
    funext z
    rw [comparisonRate,← integral_indicator measurableSet_Ioi]
    simp only [H,Set.indicator,mem_Ioi]
  rw [he]
  exact (hB.comp measurable_fst).add hi

theorem elapsed_measurable (hP : Measurable (fun z : Ω × ℝ => P z.1 z.2))
    (hB : Measurable B) (x : ℝ) :
    Measurable (fun ω => elapsedTime (comparisonRate (P ω) (B ω)) x) := by
  have h := (measurable_const (a := (1:ℝ))).div (rate_joint hP hB)
  unfold elapsedTime
  rcases le_total 0 x with hx|hx
  · simp only [intervalIntegral.integral_of_le hx]
    exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 x))).measurable
  · simp only [intervalIntegral.integral_of_ge hx]
    exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc x 0))).measurable.neg

theorem threshold_measurable (hP : Measurable (fun z : Ω × ℝ => P z.1 z.2))
    (hi : ∀ ω, IntegrableOn (P ω) (Ioi 0)) (hn : ∀ ω u, 0 ≤ P ω u)
    (hB : Measurable B) (hp : ∀ ω, 0 < B ω) (hT : Measurable T) :
    Measurable (fun ω => threshold (P ω) (B ω) (T ω)) := by
  apply measurable_of_Ioi
  intro x
  have he : (fun ω => threshold (P ω) (B ω) (T ω)) ⁻¹' Ioi x =
      {ω | elapsedTime (comparisonRate (P ω) (B ω)) x < T ω} := by
    ext ω
    have ht := (threshold_flow (hi ω) (hn ω) (hp ω)).2.2.2.1 (T ω)
    have hm := clock_strict (rate_continuous (hi ω) (B ω))
      (fun x => (hp ω).trans_le (rate_lower (hn ω) (B ω) x))
    simp only [mem_preimage,mem_Ioi,mem_setOf_eq]
    rw [← hm.lt_iff_lt,ht]
  rw [he]
  exact measurableSet_lt (elapsed_measurable hP hB _) hT

theorem value_measurable (hP : Measurable (fun z : Ω × ℝ => P z.1 z.2)) :
    Measurable (fun ω => poissonValue (P ω)) :=
  ((measurable_const.sub hP.neg.exp).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioi 0))).measurable

theorem objective_measurable (hP : Measurable (fun z : Ω × ℝ => P z.1 z.2))
    (hi : ∀ ω, IntegrableOn (P ω) (Ioi 0)) (hn : ∀ ω u, 0 ≤ P ω u)
    (hB : Measurable B) (hp : ∀ ω, 0 < B ω) :
    Measurable (fun ω => objective (P ω) (B ω)) :=
  (threshold_measurable hP hi hn hB hp measurable_const).sub
    (measurable_const.mul ((value_measurable hP).add hB))

theorem threshold_lipschitz (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hb : 0 < b) (hb' : 0 < b') (ht : t ∈ Icc (0:ℝ) 1) :
    |threshold N b t - threshold N b' t| ≤ |b-b'| * t := by
  obtain ⟨hv,_,h0,_,hd⟩ := threshold_flow hN hn hb
  obtain ⟨hv',_,h0',_,hd'⟩ := threshold_flow hN hn hb'
  exact path_stability (abs_nonneg _) hv.continuousOn hv'.continuousOn (h0.trans h0'.symm)
    (fun u _ => hd u) (fun u _ => hd' u) (rate_antitone hN hn b) (rate_antitone hN hn b')
    (fun z => by simp only [comparisonRate,add_sub_add_right_eq_sub,le_refl]) ht

theorem objective_continuous (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    {s : Set ℝ} (hs : ∀ b ∈ s, 0 < b) : ContinuousOn (objective N) s := by
  have hc : ContinuousOn (fun b => threshold N b 1) s := by
    apply LipschitzOnWith.continuousOn (K := 1)
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul,mul_one] using
      threshold_lipschitz hN hn (hs x hx) (hs y hy) (right_mem_Icc.mpr zero_le_one)
  exact hc.sub (continuousOn_const.mul (continuousOn_const.add continuousOn_id))

def optimalRate (N : ℝ → ℝ) (l r : ℝ) := leftmost (Icc l r) (objective N)
def minimized (N : ℝ → ℝ) (l r : ℝ) := minimum (Icc l r) (objective N)
variable {l r : ℝ}

theorem minimizing_rate (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hl : 0 < l) (hlr : l ≤ r) :
    optimalRate N l r ∈ Icc l r ∧
    objective N (optimalRate N l r) = minimized N l r ∧
    (∀ b ∈ Icc l r, minimized N l r ≤ objective N b) ∧
    ∀ b ∈ Icc l r, objective N b = minimized N l r → optimalRate N l r ≤ b := by
  have hc : ContinuousOn (objective N) (Icc l r) :=
    objective_continuous hN hn (fun _ hx => hl.trans_le hx.1)
  have h := leftmost_spec isCompact_Icc (nonempty_Icc.mpr hlr) hc
  have hmin := minimum_isLeast isCompact_Icc (nonempty_Icc.mpr hlr) hc
  exact ⟨h.1.1,h.1.2,fun _ hx => hmin.2 (mem_image_of_mem _ hx),
    fun _ hx he => h.2 ⟨hx,he⟩⟩

theorem optimal_rate_measurable (hP : Measurable (fun z : Ω × ℝ => P z.1 z.2))
    (hi : ∀ ω, IntegrableOn (P ω) (Ioi 0)) (hn : ∀ ω u, 0 ≤ P ω u)
    (hl : 0 < l) (hlr : l ≤ r) :
    Measurable (fun ω => optimalRate (P ω) l r) ∧
    Measurable (fun ω => minimized (P ω) l r) := by
  have hc (ω : Ω) : ContinuousOn (objective (P ω)) (Icc l r) :=
    objective_continuous (hi ω) (hn ω) (fun _ hx => hl.trans_le hx.1)
  have hm (b : ℝ) (hb : b ∈ Icc l r) : Measurable (fun ω => objective (P ω) b) :=
    objective_measurable hP hi hn measurable_const (fun _ => hl.trans_le hb.1)
  exact ⟨leftmost_measurable isCompact_Icc (nonempty_Icc.mpr hlr) hc hm,
    minimum_measurable isCompact_Icc (nonempty_Icc.mpr hlr) hc hm⟩

theorem minimized_positive (hN : IntegrableOn N (Ioi 0)) (hn : ∀ u, 0 ≤ N u)
    (hm : Antitone N) (hl : 0 < l) (hlr : l ≤ r) : 0 < minimized N l r := by
  obtain ⟨hmem,heq,_,_⟩ := minimizing_rate hN hn hl hlr
  have hb := hl.trans_le hmem.1
  have he := (threshold_flow hN hn hb).2.2.2.1 1
  have hF := (entropy_comparison hN hn hm.measurable hb he).1
  rw [← heq]
  refine hF.lt_of_ne ?_
  intro hz
  have h := low_cdf hN hn hm hb he (le_refl 0)
  rw [← hz,Real.sqrt_zero,add_zero,mul_zero] at h
  exact not_le.mpr (Real.exp_pos _) h

end FreeOrder.Upper.Pooling
end
