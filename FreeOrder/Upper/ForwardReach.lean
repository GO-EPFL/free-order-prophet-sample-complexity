import FreeOrder.Upper.RaisedReach
import FreeOrder.Upper.MainSurvival

/-! Apply the reversed prefix argument on the actual forward clock.
Only the assigned row's qualification intensity is compared with the
raised threshold. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Main
open FreeOrder.Upper.Pooling
variable {η r t D ε : ℝ} {X ρ f : ℝ → ℝ}
variable {n : ℕ} (P : Instance n) (i : Fin n)

lemma reverse_integral (f : ℝ → ℝ) (ht : t ≤ 1) :
    (∫ u in Icc t 1, f (1-u)) = (∫ u in (0:ℝ)..1-t, f u) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left f 1,sub_self]

lemma pay_raised (hX : Measurable X) (hη : 0 ≤ η) (ht : t ∈ Icc η 1)
    (hf : IntervalIntegrable f volume 0 1)
    (hqual : ∀ u ∈ Ioo (0:ℝ) (1-η), 997/1000*tail P (X (1-u)) i ≤ f u)
    (hr : 999/1000 ≤ ρ (1-t)) :
    99/100*raisedHazard P i X t ≤ ρ (1-t)*(∫ u in (0:ℝ)..1-t, f u) := by
  have htt := hη.trans ht.1
  have hfi : IntervalIntegrable f volume 0 (1-t) := hf.mono_set (by
    rw [uIcc_of_le zero_le_one,uIcc_of_le (sub_nonneg.mpr ht.2)]
    exact Icc_subset_Icc le_rfl (sub_le_self _ htt))
  have hF := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
    (raised_tail_integrable P i hX t)
  have hFi : IntervalIntegrable (fun u => tail P (X (1-u)) i) volume 0 (1-t) := by
    simpa only [sub_self] using (hF.comp_sub_left 1).symm
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (sub_nonneg.mpr ht.2)
    (hFi.const_mul (997/1000:ℝ)) hfi
    (fun u hu => hqual u ⟨hu.1,hu.2.trans_le (sub_le_sub_left ht.1 _)⟩)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left
    (fun u => tail P (X u) i) 1,sub_sub_cancel,sub_zero,intervalIntegral.integral_of_le ht.2,
    ← integral_Icc_eq_integral_Ioc] at h
  have ha : 0 ≤ raisedHazard P i X t := integral_nonneg fun _ => measureReal_nonneg
  change 997/1000*raisedHazard P i X t ≤ _ at h
  exact (show 99/100*raisedHazard P i X t ≤ 999/1000*(997/1000*raisedHazard P i X t) by
    linarith only [ha]).trans (mul_le_mul hr h (by positivity) (by linarith only [hr]))

lemma qualification_lower {x y p r w : ℝ} (hy : x ≤ y) (hw : 999/1000 ≤ w)
    (hr : r ≤ 1/1000) (hp : p = (1-r)*w*tail P x i) :
    997/1000*tail P y i ≤ p := by
  rw [hp]
  have hu : 999/1000 ≤ 1-r := by linarith only [hr]
  have hm := mul_le_mul hu hw (by norm_num) (by linarith only [hu])
  exact mul_le_mul ((show (997:ℝ)/1000 ≤ 999/1000*(999/1000) by norm_num).trans hm)
    (measureReal_mono (Ioi_subset_Ioi hy)) measureReal_nonneg (by linarith only [hm])

lemma split_integral_le {g : ℝ → ℝ} (hη : η ∈ Icc (0:ℝ) 1)
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (h₁ : (∫ t in Icc η 1, f (1-t)) ≤ ∫ t in Icc η 1, g (1-t))
    (h₂ : ∀ u ∈ Ioo (1-η) 1, f u ≤ g u) :
    (∫ u in (0:ℝ)..1, f u) ≤ ∫ u in (0:ℝ)..1, g u := by
  rw [reverse_integral f hη.2,reverse_integral g hη.2] at h₁
  have hleft : uIcc (0:ℝ) (1-η) ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le zero_le_one,uIcc_of_le (sub_nonneg.mpr hη.2)]
    exact Icc_subset_Icc le_rfl (sub_le_self _ hη.1)
  have hright : uIcc (1-η) 1 ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le zero_le_one,uIcc_of_le (sub_le_self _ hη.1)]
    exact Icc_subset_Icc (sub_nonneg.mpr hη.2) le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.mono_set hleft) (hf.mono_set hright),
    ← intervalIntegral.integral_add_adjacent_intervals (hg.mono_set hleft) (hg.mono_set hright)]
  exact add_le_add h₁ (intervalIntegral.integral_mono_on_of_le_Ioo (sub_le_self _ hη.1)
    (hf.mono_set hright) (hg.mono_set hright) h₂)

theorem main_reach (c : Fin n → ℝ) (d : Fin n → ℝ → ℝ)
    (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1)
    (hη : η ∈ Icc (0:ℝ) (1/100)) (hX : Measurable X) (hx : ∀ t ∈ Icc η 1, 0 ≤ X t)
    (hd : ∀ j, IntervalIntegrable (d j) volume 0 1) (hρ : IntervalIntegrable ρ volume 0 1)
    (hp : ∀ u ∈ Icc (0:ℝ) 1, ∀ j, c j + cumulative d j u ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ c i) (hd₀ : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ cumulative d i u)
    (he : ε ∈ Icc (0:ℝ) (1/1000))
    (hclose : ∀ t ∈ Icc η 1, |alive c d (1-t)-referenceSurvival t| ≤ ε)
    (hsmall : 2*|D| *projectionNorm η*ε ≤ 1/100)
    (hr : ∀ t ∈ Icc η 1, ρ (1-t) = 1 + raisedTilt P i X η D t)
    (hr₀ : ∀ t ∈ Icc η 1, 999/1000 ≤ ρ (1-t))
    (hr₁ : ∀ u ∈ Ioo (1-η) 1, ρ u = 1)
    (hqual : ∀ u ∈ Ioo (0:ℝ) (1-η), 997/1000*tail P (X (1-u)) i ≤ d i u) :
    (∫ u in (0:ℝ)..1, alive c d u) ≤ ∫ u in (0:ℝ)..1, ρ u * omitOne c d i u := by
  have hq : ContinuousOn (alive c d) (uIcc (0:ℝ) 1) :=
    (ac_survival c d hd Finset.univ).continuousOn
  have hu : ContinuousOn (omitOne c d i) (uIcc (0:ℝ) 1) :=
    (ac_survival c d hd (Finset.univ.erase i)).continuousOn
  have ht (t : ℝ) (ht : t ∈ Icc η 1) : 1-t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ (hη.1.trans ht.1)⟩
  have hs : MapsTo (fun t => 1-t) (Icc η 1) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ht
  have hm : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id
  refine split_integral_le ⟨hη.1,hη.2.trans (by norm_num)⟩ hq.intervalIntegrable
    (hρ.mul_continuousOn hu) ?_ ?_
  · exact raised_reach P i (d:=fun t => cumulative d i (1-t))
      (ρ:=fun t => ρ (1-t)) hP hη hX hx (hq.comp hm.continuousOn hs) (hu.comp hm.continuousOn hs)
      he hclose hsmall hr (fun t ht => (by norm_num : (0:ℝ) ≤ 999/1000).trans (hr₀ t ht))
      hc (fun t h => hd₀ _ (ht t h))
      (fun t h => by
        unfold omitOne survival
        apply Finset.prod_nonneg
        intro j _
        linarith only [(hp _ (ht t h) j).2])
      (fun t _ => survival_erase (Finset.mem_univ i) c (cumulative d) (1-t))
      (fun t h => pay_raised P i hX hη.1 h (hd i) hqual (hr₀ t h))
  intro u hu
  rw [hr₁ u hu,one_mul]
  exact (omitted_error c d u (hp u ⟨(sub_nonneg.mpr
    (hη.2.trans (by norm_num))).trans hu.1.le,hu.2.le⟩) i).1

end FreeOrder.Upper.Main
end
