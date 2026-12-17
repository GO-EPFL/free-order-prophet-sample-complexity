import FreeOrder.Upper.PilotRisk
import FreeOrder.Upper.ThresholdMovement

/-! A band carrying a fixed mass is forced by the low-CDF inequality
and Markov's inequality at the upper end. This needs neither a weak
limit nor any density assumption on the input laws. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Pooling
variable {n : ℕ} {P : Instance n} {B b b₀ u l y : ℝ}

lemma cdf_floor (hP : ∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) (hB : P.totalFirstMoment ≤ B)
    (hu : 0 < u) : Real.exp (-(B/u)) ≤ Real.exp (-P.tailCount u) := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  rw [le_div_iff₀ hu,mul_comm,Instance.tailCount,Finset.mul_sum]
  refine (Finset.sum_le_sum (g:=fun i => ∫ x, x ∂P.law i) ?_).trans hB
  intro i _
  have hi := (P.integrable_maximum_iff.mp (P.integrable_maximum_of_bounded hP)) i
  have he := mul_meas_ge_le_integral_of_nonneg (f:=id) (P.nonnegative i) hi u
  exact (mul_le_mul_of_nonneg_left
    (measureReal_mono (show Ioi u ⊆ {x : ℝ | u ≤ id x} from fun x h => show u ≤ x from le_of_lt h)) hu.le).trans he

lemma mass_difference (P : Instance n) (hl : l ≤ u) :
    Real.exp (-P.tailCount u) - Real.exp (-P.tailCount l) ≤
      ∑ i, (P.law i).real (Icc l u) := by
  have h := FreeOrder.Lower.exp_neg_lipschitz (P.tailCount_nonnegative u)
    (P.tailCount_nonnegative l)
  rw [abs_of_nonpos (sub_nonpos.mpr (P.tailCount_antitone hl)),neg_sub] at h
  refine ((le_abs_self _).trans h).trans ?_
  unfold Instance.tailCount
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  change (P.law i).real (Ioi l) - (P.law i).real (Ioi u) ≤ _
  have hsub : Ioi l ⊆ Icc l u ∪ Ioi u := by
    intro x hx
    rcases le_or_gt x u with h|h
    · exact Or.inl ⟨le_of_lt hx,h⟩
    exact Or.inr h
  exact sub_le_iff_le_add.mpr ((measureReal_mono hsub).trans (measureReal_union_le _ _))

theorem fixed_band (hb₀ : 0 < b₀) (B : ℝ) :
    ∃ l u d τ : ℝ, 0 < l ∧ l < u ∧ 2*u < b₀ ∧ 0 < d ∧ 0 < τ ∧
      ∀ n : ℕ, ∀ P : Instance n,
      (∀ i, ∀ᵐ x ∂P.law i, x ≤ 1) → P.totalFirstMoment ≤ B →
      ∀ b ≥ b₀, objective P.tailCount b ≤ τ →
        d ≤ ∑ i, (P.law i).real (Icc l u) := by
  let u := b₀/4
  let d := Real.exp (-(B/u))/2
  let K := 8*(1+2/b₀)
  let l := min (u/2) (d/(2*K))
  have hu : 0 < u := by unfold u; positivity
  have hd : 0 < d := by unfold d; positivity
  have hK : 0 < K := by unfold K; positivity
  have hl : 0 < l := by unfold l; positivity
  have hl' : l < u := (min_le_left _ _).trans_lt (half_lt_self hu)
  refine ⟨l,u,d,l^2,hl,hl',by unfold u; linarith,hd,by positivity,?_⟩
  intro n P hP hB b hb hF
  have hp := hb₀.trans_le hb
  have hN := tail_supported P hP
  have hn := P.tailCount_nonnegative
  have hm := P.tailCount_antitone
  have he := (threshold_flow hN hn hp).2.2.2.1 1
  have hc := low_cdf hN hn hm hp he hl.le
  have hlb : Real.sqrt (objective P.tailCount b) ≤ l := Real.sqrt_le_iff.mpr ⟨hl.le,hF⟩
  have hK' : 8 * (1+2/b) ≤ K := by
    unfold K
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hb₀ hb]
  have hq : Real.exp (-P.tailCount l) ≤ d := by
    refine hc.trans ((mul_le_mul hK' (add_le_add (le_refl l) hlb) (by positivity) hK.le).trans ?_)
    have h := (le_div_iff₀ (by positivity : 0 < 2*K)).mp
      (show l ≤ d/(2*K) from min_le_right _ _)
    linarith only [h]
  have hq' : 2*d ≤ Real.exp (-P.tailCount u) := by
    unfold d
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact cdf_floor hP hB hu
  exact le_trans (by linarith only [hq,hq']) (mass_difference P hl'.le)

lemma reversed_threshold {M : ℝ → ℝ}
    (hM : IntegrableOn M (Ioi 0)) (hm : ∀ x, 0 ≤ M x)
    (hB : b + (∫ u in Ioi 0, M u) ≤ B) (hb : 0 < b) (hu : 2*u ≤ b) :
    let v := fun t => threshold M b (1-t)
    Measurable v ∧ ContinuousOn v (Icc 0 1) ∧ StrictAntiOn v (Icc 0 1) ∧
    2*u ≤ v 0 ∧ v 1 = 0 ∧
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t → v s - v t ≤ B*(t-s) := by
  obtain ⟨hc,hs,h0,_,hd⟩ := threshold_flow hM hm hb
  have hv : Continuous (fun t => threshold M b (1-t)) := hc.comp (continuous_const.sub continuous_id)
  refine ⟨hv.measurable,hv.continuousOn,fun _ _ _ _ h => hs (sub_lt_sub_left h _),?_,?_,?_⟩
  · simpa only [sub_zero,mul_one] using hu.trans (show b ≤ threshold M b 1 by
      simpa only [mul_one] using (path_time_bounds hM hm hB hc h0 hd zero_le_one).1)
  · simpa only [sub_self] using h0
  intro s _ t _ hst
  have hp (x : ℝ) (_ : x ∈ Icc (1-t) (1-s)) : |comparisonRate M b (threshold M b x)| ≤ B := by
    rw [abs_of_nonneg (hb.le.trans (rate_lower hm b _))]
    exact (rate_upper hM hm b _).trans hB
  have h := step_abs (sub_le_sub_left hst 1) hc hd hp
  rw [show 1-s-(1-t)=t-s by ring] at h
  exact (le_abs_self _).trans h


open Checkpoint
theorem movement_from_band {Ω : Type*} [MeasurableSpace Ω]
    (R : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (R i)]
    (g : Fin n → ℝ × Ω → ℝ) (hg : ∀ i, Measurable (g i))
    (x t : Fin n → Ω → ℝ) (ν ρ : Fin n → Measure ℝ)
    [∀ i, IsFiniteMeasure (ν i)] [∀ i, IsFiniteMeasure (ρ i)]
    (hpair : ∀ i, MeasurePreserving (fun z ↦ (x i z,t i z)) (R i) ((ν i).prod (ρ i)))
    {r s₁ s₂ w d : ℝ} (hr : 0 ≤ r)
    (hdens : ∀ i, ∀ y z : ℝ, 0 ≤ y → y ≤ z → z ≤ 1 → r*(z-y) ≤ (ρ i).real (Ioo y z))
    {M : ℝ → ℝ} (hM : IntegrableOn M (Ioi 0)) (hm : ∀ x, 0 ≤ M x)
    (hB : b + (∫ u in Ioi 0, M u) ≤ B) (hb : 0 < b) (hu : 2*u ≤ b)
    (hl : 0 < l) (ha : 1/2 ≤ s₁) (hab : s₁ ≤ s₂) (hb2 : s₂ ≤ 2)
    (hw : 1-l/(2*B) ≤ w)
    (hcross : ∀ i z, t i z < w → s₁*threshold M b (1-t i z) < x i z →
      x i z < s₂*threshold M b (1-t i z) → s₁ < g i (w,z) ∧ g i (w,z) ≤ s₂)
    (hband : d ≤ ∑ i, (P.law i).real (Icc l u))
    (hactive : ∀ i, (P.law i).real (Icc l u)/2 ≤ (ν i).real (Icc l u)) :
    (d/2 * r * (l / (4*B))) * (s₂-s₁) ≤
      ∑ i, (factor R g s₂ i w - factor R g s₁ i w) := by
  obtain ⟨hvm,hv,hanti,h0,h1,hsp⟩ := reversed_threshold hM hm hB hb hu
  have hbp := hb.trans_le ((le_add_of_nonneg_right (integral_nonneg hm)).trans hB)
  refine aggregate_movement R g hg x t ν ρ hpair hr hdens hvm hv hanti hbp h0 h1 hsp
    hl ha hab hb2 hw hcross ?_
  refine le_trans (div_le_div_of_nonneg_right hband (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => hactive i

end FreeOrder.Upper.Pooling
end
