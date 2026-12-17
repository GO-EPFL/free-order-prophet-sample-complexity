import FreeOrder.Upper.SmallMarks

/-! Terminal survival of the censored pilot. All estimates are in terms
of the integrated surplus, the prescribed cutoff and fixed scale bounds. -/
noncomputable section
open Set MeasureTheory
namespace FreeOrder.Upper.Pooling
open FreeOrder.Upper.DualClock
variable {N v : ℝ → ℝ} {b B A a η δ t x : ℝ}

lemma path_time_bounds (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hB : b + (∫ u in Ioi 0, N u) ≤ B) (hv : Continuous v) (h0 : v 0 = 0)
    (hd : ∀ u, HasDerivAt v (comparisonRate N b (v u)) u) (ht : 0 ≤ t) :
    b*t ≤ v t ∧ v t ≤ B*t := by
  rcases ht.eq_or_lt with he|he
  · subst t; simp [h0]
  obtain ⟨u,_,h⟩ := exists_hasDerivAt_eq_slope v (fun u => comparisonRate N b (v u))
    he hv.continuousOn (fun t _ => hd t)
  rw [h0,sub_zero,sub_zero] at h
  exact ⟨(le_div_iff₀ he).mp ((rate_lower hn b _).trans_eq h),
    (div_le_iff₀ he).mp (h.symm.trans_le ((rate_upper hN hn b _).trans hB))⟩

lemma terminal_increment (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (hb : 0 < b) (hv : Continuous v) (h0 : v 0 = 0)
    (hd : ∀ u, HasDerivAt v (comparisonRate N b (v u)) u)
    (hη : η ∈ Icc (0:ℝ) 1) (hx : v η ≤ x) :
    |flowSurvival N v 0 - flowSurvival N v η| ≤ (∫ t in Ioc 0 x, N t)/b := by
  let g := fun t => comparisonRate N b (v t)
  have hp (t : ℝ) : 0 < g t := hb.trans_le (rate_lower hn _ _)
  have hmono : StrictMono v := strictMono_of_hasDerivAt_pos hd hp
  have ham : Antitone (fun u => N (v u)) := hm.comp_monotone hmono.monotone
  have hi (a b : ℝ) : IntegrableOn (fun u => N (v u)) (Ioc a b) :=
    ((ham.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hsplit := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl η)) measurableSet_Ioc
    (hi 0 η) (hi η 1)
  rw [Ioc_union_Ioc_eq_Ioc hη.1 hη.2] at hsplit
  have hu : (∫ t in Ioc 0 η, N (v t)) ≤ (∫ t in Ioc 0 x, N t)/b := by
    have hdi (u : ℝ) (_ : u ∈ Ioo 0 η) : HasDerivAt v (g u) u := hd u
    have hp' (u : ℝ) (_ : u ∈ Ioo 0 η) : 0 ≤ g u := (hp u).le
    have hJ := integral_Icc_deriv_smul_of_deriv_nonneg (g:=N) hv.continuousOn hdi hp' hη.1
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,h0] at hJ
    simp only [smul_eq_mul] at hJ
    have hg : Continuous g := (rate_continuous hN b).comp hv
    have hgi : IntegrableOn (fun t => g t * N (v t)) (Ioc 0 η) := by
      simpa only [mul_comm] using (hi 0 η).mul_continuousOn_of_subset
        hg.continuousOn measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
    rw [le_div_iff₀ hb,mul_comm,← integral_const_mul]
    refine le_trans ?_ (hJ.trans_le (setIntegral_mono_set
      (hN.mono_set Ioc_subset_Ioi_self) (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall fun _ h => ⟨h.1,h.2.trans hx⟩)))
    exact integral_mono ((hi _ _).const_mul _) hgi
      (fun u => mul_le_mul_of_nonneg_right (rate_lower hn b _) (hn _))
  rw [flowSurvival,flowSurvival,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
  refine (FreeOrder.Lower.exp_neg_lipschitz (integral_nonneg fun u => hn (v u))
    (integral_nonneg fun u => hn (v u))).trans ?_
  rw [hsplit,add_sub_cancel_right,abs_of_nonneg
    (show 0 ≤ ∫ t in Ioc 0 η, N (v t) from integral_nonneg fun u => hn (v u))]
  exact hu

theorem terminal_bound (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (hb : 0 < b) (hv : Continuous v) (h0 : v 0 = 0)
    (hd : ∀ u, HasDerivAt v (comparisonRate N b (v u)) u)
    (he : ∀ u, elapsedTime (comparisonRate N b) (v u) = u)
    (hB : b + (∫ u in Ioi 0, N u) ≤ B)
    (ha : 0 < a) (hflat : ∀ t ∈ Ioc 0 a, N t = N 0)
    (hA : 0 < A) (hroot : a = A * surplus N b (v 1))
    (hη : η ∈ Ioc (0:ℝ) 1) (hδ : 0 < δ) (hx : a ≤ B*η) (hx' : B*η ≤ b) :
    |flowSurvival N v 0 - (1-Cert.IID.Scalar.fraction)| ≤
      (32*B/A + 2*(B*η)*(2+Real.log (4*B)-Real.log (B*η))) / b +
      stabilityError N b (v 1) η δ + |referenceSurvival η - referenceSurvival 0| := by
  have hV : b ≤ v 1 := by simpa only [mul_one] using
    (path_time_bounds hN hn hB hv h0 hd zero_le_one).1
  have hM := small_marks_root hN hn hm.measurable hb (he 1) hB ha hflat hx
    (hx'.trans hV) hA hroot
  have hη' := (path_time_bounds hN hn hB hv h0 hd hη.1.le).2
  have hh := (terminal_increment hN hn hm hb hv h0 hd (Ioc_subset_Icc_self hη)
    hη').trans (div_le_div_of_nonneg_right hM hb.le)
  have hq := uniform_survival hN hn hm.measurable hb hv h0 hd he hη hδ (left_mem_Icc.mpr hη.2)
  rw [← reference_end]
  exact (abs_sub_le _ (referenceSurvival η) _).trans (add_le_add
    ((abs_sub_le _ (flowSurvival N v η) _).trans (add_le_add hh hq)) le_rfl)

end FreeOrder.Upper.Pooling
end
