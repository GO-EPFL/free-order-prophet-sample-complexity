import FreeOrder.Upper.InspectionErrors

/-! Choose the cutoff multiplier before the neighborhood in which
the clock comparison is used. No constant depends on the horizon. -/
noncomputable section
open Set MeasureTheory Filter FreeOrder.Model FreeOrder.Statistics
open scoped Topology
namespace FreeOrder.Upper.Clock.TimeLaw
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main
local notation "C₀" => Cert.IID.Scalar.fraction
variable {l η K ξ p q x A τ ε : ℝ}

structure InspectionLimits (l η K ξ p q x A τ ε : ℝ) : Prop where
  positive : 0 < τ
  small : τ ≤ 1/4
  path : (6/l+1)*τ ≤ 1/2
  cutoff : A*τ ≤ x
  means : K*τ ≤ 1/1000
  caps : K*(6*τ) ≤ terminalSplit ξ*ξ/2
  error : inspectionCost l K*τ ≤ ε/2
  terminal : inspectionCost l K*τ + ξ/16 + (p*6+q*(32*8/A+smallRemainder 8 x+3*τ)) ≤ ξ/2
  reach : ε ∈ Ioc (0:ℝ) (1/1000)
  factor : K*ε ≤ 1/100
  prefix_limit : ∀ N : ℝ → ℝ, ∀ b ≥ l, IntegrableOn N (Ioi 0) → (∀ t, 0 ≤ N t) → Antitone N →
    (∀ u > 1, N u = 0) → b+(∫ t in Ioi 0, N t) ≤ 8 → objective N b ≤ 7*τ →
    ∀ t ∈ Icc η 1, |flowSurvival N (threshold N b) t - referenceSurvival t| ≤ ε/2
  terminal_limit : ∀ N : ℝ → ℝ, ∀ b ≥ l, ∀ a > 0, IntegrableOn N (Ioi 0) → (∀ t, 0 ≤ N t) →
    Antitone N → b+(∫ t in Ioi 0, N t) ≤ 8 → (∀ t ∈ Ioc 0 a, N t = N 0) →
    a = A*objective N b → objective N b ≤ τ →
    |flowSurvival N (threshold N b) 0-(1-C₀)| ≤ ξ/16

private lemma small_affine {a b c : ℝ} (h : c < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), a*t+c ≤ b := by
  have hc : Continuous (fun t : ℝ => a*t+c) := continuous_const.mul continuous_id |>.add continuous_const
  have hv := hc.continuousAt (x:=0) |>.eventually (gt_mem_nhds (by simpa using h :
    (fun t : ℝ => a*t+c) 0 < b))
  exact (hv.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le

private lemma small_linear (a : ℝ) {b : ℝ} (h : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), a*t ≤ b := by
  simpa only [add_zero] using small_affine (a:=a) h

theorem inspection_limits (hl : 0 < l) (hη : η ∈ Ioc (0:ℝ) 1) (hξ : 0 < ξ)
    (hx : 0 < x) (hs : p*6+q*smallRemainder 8 x ≤ ξ/4) (K : ℝ) :
    ∃ A₀ > 0, ∀ A ≥ A₀, ∃ τ ε : ℝ, InspectionLimits l η K ξ p q x A τ ε := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) (1/1000) ∧ K*t ≤ 1/100 := by
    filter_upwards [self_mem_nhdsWithin,small_linear 1 (by norm_num : (0:ℝ) < 1/1000),
      small_linear K (by norm_num : (0:ℝ) < 1/100)] with t ht hu hk
    exact ⟨⟨ht,by simpa only [one_mul] using hu⟩,hk⟩
  obtain ⟨ε,hε,hK⟩ := he.exists
  obtain ⟨u,hu,hnear⟩ := near_equality hl (by norm_num : (0:ℝ) < 8) (half_pos hε.1) hη
  obtain ⟨v,hv,hterm⟩ := terminal_limit hl (by norm_num : (0:ℝ) < 8)
    (show 0 < ξ/16 by positivity)
  refine ⟨max v (q*(32*8)/(ξ/16)),lt_of_lt_of_le hv (le_max_left _ _),?_⟩
  intro A hA
  have ha := hv.trans_le ((le_max_left _ _).trans hA)
  obtain ⟨w,hw,hw'⟩ := hterm A ((le_max_left _ _).trans hA)
  have hqA : q*(32*8/A) ≤ ξ/16 := by
    rw [← mul_div_assoc,div_le_iff₀ ha,mul_comm (ξ/16)]
    exact (div_le_iff₀ (by positivity : 0 < ξ/16)).mp ((le_max_right _ _).trans hA)
  have hp : 0 < terminalSplit ξ*ξ/2 := by
    have h := sub_pos.mpr fraction_lt
    have h' := fraction_pos
    unfold terminalSplit
    positivity
  have hr : ∀ᶠ τ in 𝓝[>] (0:ℝ), InspectionLimits l η K ξ p q x A τ ε := by
    filter_upwards [self_mem_nhdsWithin,small_linear 1 (by norm_num : (0:ℝ) < 1/4),
      small_linear (6/l+1) (by norm_num : (0:ℝ) < 1/2),small_linear A hx,
      small_linear K (by norm_num : (0:ℝ) < 1/1000),small_linear (K*6) hp,
      small_linear (inspectionCost l K) (half_pos hε.1),
      small_linear (inspectionCost l K + 3*q) (show 0 < ξ/16 by positivity),
      small_linear 7 hu,small_linear 1 hw] with τ ht ht₀ hpath hcut hmean hcap herr hcost ht₁ ht₂
    rw [one_mul] at ht₀ ht₂
    rw [mul_assoc] at hcap
    refine ⟨ht,ht₀,hpath,hcut,hmean,hcap,herr,?_,hε,hK,?_,?_⟩
    · linarith only [hcost,hs,hqA,hξ]
    · intro N b hb hi hn hm hsup hB ho t h
      obtain ⟨hc,_,hz,htime,hd⟩ := threshold_flow hi hn (hl.trans_le hb)
      exact ((hnear N _ b hi hn hm.measurable hsup hb hc hz hd htime hB (ho.trans ht₁)).2 t h).1
    intro N b hb a ha' hi hn hm hB hf hr ho
    obtain ⟨hc,_,hz,htime,hd⟩ := threshold_flow hi hn (hl.trans_le hb)
    exact hw' N _ b a hi hn hm hb hc hz hd htime hB ha' hf hr (ho.trans ht₂)
  obtain ⟨τ,hτ⟩ := hr.exists
  exact ⟨τ,ε,hτ⟩

end FreeOrder.Upper.Clock.TimeLaw
end
