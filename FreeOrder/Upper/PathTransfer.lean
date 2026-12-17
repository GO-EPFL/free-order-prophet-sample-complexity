import Mathlib.MeasureTheory.Function.JacobianOneDim
import FreeOrder.Statistics.Censor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Stability of the reversed continuation path. A one-sided comparison
uses the last time the two trajectories were in the opposite order. -/
noncomputable section
open Set MeasureTheory
namespace FreeOrder.Upper

variable {f g x y : ℝ → ℝ} {D t : ℝ}

theorem path_le (hD : 0 ≤ D) (hx : ContinuousOn x (Icc 0 1))
    (hy : ContinuousOn y (Icc 0 1)) (h0 : x 0 ≤ y 0)
    (hdx : ∀ u ∈ Ioo 0 1, HasDerivAt x (f (x u)) u)
    (hdy : ∀ u ∈ Ioo 0 1, HasDerivAt y (g (y u)) u)
    (hdec : Antitone f) (hdiff : ∀ z, f z - g z ≤ D) (ht : t ∈ Icc (0:ℝ) 1) :
    x t - y t ≤ D*t := by
  by_cases hh : x t ≤ y t
  · exact (sub_nonpos.mpr hh).trans (mul_nonneg hD ht.1)
  have hsub : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  let s := Icc 0 t ∩ {u | x u ≤ y u}
  have hs : IsCompact s := by
    exact isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le (hx.mono hsub) (hy.mono hsub)) inter_subset_left
  obtain ⟨a,ha,hlast⟩ := hs.exists_isGreatest
    (show s.Nonempty from ⟨0,⟨⟨le_rfl,ht.1⟩,h0⟩⟩)
  have hat : a < t := lt_of_le_of_ne ha.1.2 (fun h => hh (h ▸ ha.2))
  have hinc : Icc a t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha.1.1 ht.2
  have hder (u : ℝ) (hu : u ∈ Ioo a t) :
      HasDerivAt (fun u => x u - y u) (f (x u) - g (y u)) u := by
    have hv : u ∈ Ioo (0:ℝ) 1 := ⟨ha.1.1.trans_lt hu.1,hu.2.trans_le ht.2⟩
    exact (hdx u hv).sub (hdy u hv)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope _ _ hat
    ((hx.sub hy).mono hinc) hder
  have hlt : y u < x u := by
    apply lt_of_not_ge
    intro h
    exact (not_le_of_gt hu.1) (hlast (show u ∈ s from
      ⟨⟨ha.1.1.trans hu.1.le,hu.2.le⟩,h⟩))
  have hle : f (x u) - g (y u) ≤ D := (sub_le_sub (hdec hlt.le) (le_refl (g (y u)))).trans (hdiff (y u))
  rw [he] at hle
  have hstep := (div_le_iff₀ (sub_pos.mpr hat)).mp hle
  have ha' : x a ≤ y a := ha.2
  simp only [Pi.sub_apply] at hstep
  linarith only [hstep,ha',mul_nonneg hD ha.1.1]

theorem path_stability (hD : 0 ≤ D) (hx : ContinuousOn x (Icc 0 1))
    (hy : ContinuousOn y (Icc 0 1)) (h0 : x 0 = y 0)
    (hdx : ∀ u ∈ Ioo 0 1, HasDerivAt x (f (x u)) u)
    (hdy : ∀ u ∈ Ioo 0 1, HasDerivAt y (g (y u)) u)
    (hf : Antitone f) (hg : Antitone g) (hdiff : ∀ z, |f z - g z| ≤ D)
    (ht : t ∈ Icc (0:ℝ) 1) : |x t - y t| ≤ D*t := by
  exact abs_sub_le_iff.mpr ⟨path_le hD hx hy h0.le hdx hdy hf
    (fun z => (abs_sub_le_iff.mp (hdiff z)).1) ht, path_le hD hy hx h0.ge hdy hdx hg
    (fun z => (abs_sub_le_iff.mp (hdiff z)).2) ht⟩

open FreeOrder.Statistics

def rateFromTail (N : ℝ → ℝ) (b x : ℝ) : ℝ :=
  b + ∫ t in Ioi x, N t ∂timeLaw

def distance (N M : ℝ → ℝ) := ∫ t, |N t - M t| ∂timeLaw

theorem generator_antitone {N : ℝ → ℝ} (hn : ∀ t, 0 ≤ N t) (hi : Integrable N timeLaw)
    (b : ℝ) : Antitone (rateFromTail N b) := by
  intro x y hxy
  exact add_le_add le_rfl (setIntegral_mono_set hi.integrableOn
    (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall fun _ h => hxy.trans_lt h))

theorem generator_transfer {N M : ℝ → ℝ} (hN : Integrable N timeLaw)
    (hM : Integrable M timeLaw) (b z : ℝ) :
    |rateFromTail N b z - rateFromTail M b z| ≤ distance N M := by
  unfold rateFromTail distance
  rw [add_sub_add_left_eq_sub, ← integral_sub hN.integrableOn hM.integrableOn]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral (hN.sub hM).abs (Filter.Eventually.of_forall fun _ => abs_nonneg _))

theorem path_transfer {N M : ℝ → ℝ} (hN : Integrable N timeLaw)
    (hM : Integrable M timeLaw) (hn : ∀ t, 0 ≤ N t) (hm : ∀ t, 0 ≤ M t)
    (b : ℝ) (hx : ContinuousOn x (Icc 0 1))
    (hy : ContinuousOn y (Icc 0 1)) (h0 : x 0 = y 0)
    (hdx : ∀ u ∈ Ioo 0 1, HasDerivAt x (rateFromTail N b (x u)) u)
    (hdy : ∀ u ∈ Ioo 0 1, HasDerivAt y (rateFromTail M b (y u)) u)
    (ht : t ∈ Icc (0:ℝ) 1) : |x t - y t| ≤ distance N M * t :=
  path_stability (integral_nonneg fun _ => abs_nonneg _) hx hy h0 hdx hdy
    (generator_antitone hn hN b) (generator_antitone hm hM b) (generator_transfer hN hM b) ht

theorem along_path {d v : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hx : ContinuousOn x (Icc 0 1)) (h0 : x 0 = 0)
    (hdx : ∀ u ∈ Ioo 0 1, HasDerivAt x (v u) u)
    (hs : ∀ u ∈ Ioo 0 1, b ≤ v u) (hd : Integrable d volume)
    (hn : ∀ t, 0 ≤ d t) :
    (∫ u in Icc (0:ℝ) 1, d (x u)) ≤ (∫ t, d t) / b := by
  have hp : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ v u := fun u hu => hb.le.trans (hs u hu)
  have hi := (integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg (g := d)
    hx hdx hp zero_le_one).mpr hd.integrableOn
  have he := integral_Icc_deriv_smul_of_deriv_nonneg (g := d) hx hdx hp zero_le_one
  rw [h0] at he
  rw [le_div_iff₀ hb,mul_comm,← integral_const_mul]
  refine le_trans ?_ (he.trans_le (setIntegral_le_integral hd (Filter.Eventually.of_forall hn)))
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => mul_nonneg hb.le (hn (x u))) hi ?_
  have hu : ∀ᵐ u ∂volume.restrict (Icc (0:ℝ) 1), u ∈ Ioo (0:ℝ) 1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hu] with u hu'
  exact mul_le_mul_of_nonneg_right (hs u hu') (hn _)

end FreeOrder.Upper
end
