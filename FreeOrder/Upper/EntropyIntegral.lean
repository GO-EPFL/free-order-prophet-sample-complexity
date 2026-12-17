import FreeOrder.Upper.PathTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integration by parts with measurable tails. The proof integrates over
the triangle 0 < s ≤ t ≤ V, so atoms of the reward law cause no exception. -/
noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper
variable {N z D : ℝ → ℝ} {V : ℝ}

lemma tail_triangle (hN : IntegrableOn N (Ioc 0 V))
    (hD : IntegrableOn D (Ioc 0 V))
    (hz : ∀ t ∈ Ioc 0 V, z t = ∫ s in Ioc 0 t, D s) :
    (∫ t in Ioc 0 V, z t * N t) =
      ∫ s in Ioc 0 V, D s * (∫ t in Ioc s V, N t) := by
  let m := (volume : Measure ℝ).restrict (Ioc 0 V)
  haveI : IsFiniteMeasure m :=
    ⟨by rw [show m = volume.restrict (Ioc 0 V) from rfl,Measure.restrict_apply_univ,
         Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F := fun t s => if s < t then D s * N t else 0
  have hi : Integrable (Function.uncurry F) (m.prod m) := by
    have hp : Integrable (fun p : ℝ × ℝ => N p.1 * D p.2) (m.prod m) :=
      Integrable.mul_prod hN hD
    have he : Function.uncurry F = {p : ℝ × ℝ | p.2 < p.1}.indicator
        (fun p => N p.1 * D p.2) := by
      ext p
      simp [Function.uncurry,F,Set.indicator,mul_comm]
    rw [he]
    exact hp.indicator (measurableSet_lt measurable_snd measurable_fst)
  calc
    _ = ∫ t, ∫ s, F t s ∂m ∂m := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have he : F t = (Iio t).indicator (fun s => D s * N t) := by
        ext s
        simp [F,Set.indicator]
      have hs : Iio t ∩ Ioc 0 V = Ioo 0 t := by
        ext s
        exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩⟩
      dsimp only
      rw [he,integral_indicator measurableSet_Iio,integral_mul_const,hz t ht]
      unfold m
      rw [Measure.restrict_restrict measurableSet_Iio,hs,integral_Ioc_eq_integral_Ioo]
    _ = ∫ s, ∫ t, F t s ∂m ∂m := integral_integral_swap hi
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      have he : (fun t => F t s) = (Ioi s).indicator (fun t => D s * N t) := by
        ext t
        simp [F,Set.indicator]
      have hset : Ioi s ∩ Ioc 0 V = Ioc s V := by
        ext t
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans h.1,h.2⟩⟩
      dsimp only
      rw [he,integral_indicator measurableSet_Ioi,integral_const_mul]
      unfold m
      rw [Measure.restrict_restrict measurableSet_Ioi,hset]

/-- The dual curve z is expressed in reward coordinates. Its slope D
obeys D(s)g(s) = C⁻¹-1+z(s)(1-log z(s)). -/
theorem entropy_on_interval {C b : ℝ} (hV : 0 ≤ V)
    (hN : IntegrableOn N (Ioc 0 V)) (hD : IntegrableOn D (Ioc 0 V))
    (hz : ∀ t ∈ Ioc 0 V, z t = ∫ s in Ioc 0 t, D s)
    (he : (∫ s in Ioc 0 V, D s) = 1)
    (hr : ∀ t ∈ Ioc 0 V, 0 < z t)
    (hDN : IntegrableOn (fun t => z t * N t) (Ioc 0 V))
    (hG : IntegrableOn (fun t => Real.exp (-N t)) (Ioc 0 V))
    (hg : ∀ s ∈ Ioc 0 V,
      D s * (b + ∫ t in Ioc s V, N t) = C⁻¹-1+z s * (1-Real.log (z s))) :
    (∫ t in Ioc 0 V, Real.exp (-N t) - z t +
          z t * Real.log (z t / Real.exp (-N t))) =
      V*C⁻¹ - ((∫ t in Ioc 0 V, 1-Real.exp (-N t)) + b) := by
  let H := fun s => D s * (∫ t in Ioc s V, N t)
  have him : IntegrableOn H (Ioc 0 V) := by
    let m := (volume : Measure ℝ).restrict (Ioc 0 V)
    have hm : ContinuousOn (fun s => ∫ t in Ioc s V, N t) (Icc 0 V) := by
      have hi : IntegrableOn N (Ioi 0) m := Integrable.integrableOn hN
      apply (hi.continuousOn_Ici_primitive_Ioi.mono Icc_subset_Ici_self).congr
      intro s hs
      dsimp only
      unfold m
      rw [Measure.restrict_restrict measurableSet_Ioi]
      have heq : Ioi s ∩ Ioc 0 V = Ioc s V := by
        ext t
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans_lt h.1,h.2⟩⟩
      rw [heq]
    exact hD.mul_continuousOn_of_subset hm measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
  have hh : (∫ s in Ioc 0 V, H s) = (∫ t in Ioc 0 V, z t * N t) :=
    (tail_triangle hN hD hz).symm
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 V)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let f := fun t => (C⁻¹ - (1-Real.exp (-N t))) - D t*b - H t + z t*N t
  have heq : (∫ t in Ioc 0 V, Real.exp (-N t) - z t +
          z t * Real.log (z t / Real.exp (-N t))) = ∫ t in Ioc 0 V, f t := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [Real.log_div (hr t ht).ne' (Real.exp_pos _).ne',Real.log_exp]
    unfold f H
    linarith only [hg t ht]
  rw [heq]
  have hJ : IntegrableOn (fun t => 1-Real.exp (-N t)) (Ioc 0 V) := (integrable_const (μ:=volume.restrict (Ioc 0 V)) (1:ℝ)).sub hG
  have hK : IntegrableOn (fun t => C⁻¹-(1-Real.exp (-N t))) (Ioc 0 V) := (integrable_const (μ:=volume.restrict (Ioc 0 V)) C⁻¹).sub hJ
  have hL := hD.mul_const b
  have hP : IntegrableOn (fun t => C⁻¹-(1-Real.exp (-N t))-D t*b) (Ioc 0 V) := hK.sub hL
  have hR : IntegrableOn (fun t => C⁻¹-(1-Real.exp (-N t))-D t*b-H t) (Ioc 0 V) := hP.sub him
  unfold f
  rw [integral_add hR hDN,integral_sub hP him,
    integral_sub hK hL,integral_sub (integrable_const _) hJ,integral_mul_const,
    he,hh,setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hV,smul_eq_mul]
  ring


lemma split_tail (N : ℝ → ℝ) (hN : IntegrableOn N (Ioi 0))
    {u V : ℝ} (hu : 0 ≤ u) (hv : u ≤ V) :
    (∫ t in Ioi u, N t) = (∫ t in Ioi V, N t) + ∫ t in Ioc u V, N t := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi
    (hN.mono_set (Ioi_subset_Ioi hu)) hv
  rw [intervalIntegral.integral_of_le hv] at h
  exact (sub_eq_iff_eq_add'.mp h)

theorem entropy_global {C b : ℝ} (hC : 0 < C) (hV : 0 ≤ V)
    (hN : IntegrableOn N (Ioi 0)) (hD : IntegrableOn D (Ioc 0 V))
    (hz : ∀ t ∈ Ioc 0 V, z t = ∫ s in Ioc 0 t, D s)
    (he : (∫ s in Ioc 0 V, D s) = 1)
    (hr : ∀ t ∈ Ioc 0 V, 0 < z t)
    (hDN : IntegrableOn (fun t => z t * N t) (Ioc 0 V))
    (hG : IntegrableOn (fun t => Real.exp (-N t)) (Ioc 0 V))
    (hM : IntegrableOn (fun t => 1 - Real.exp (-N t)) (Ioi 0))
    (hg : ∀ s ∈ Ioc 0 V,
      D s * (b + ∫ t in Ioi s, N t) = C⁻¹-1+z s * (1-Real.log (z s))) :
    (∫ t in Ioc 0 V, Real.exp (-N t) - z t + z t * Real.log (z t / Real.exp (-N t))) +
      (∫ t in Ioi V, N t - (1 - Real.exp (-N t))) =
      (V - C * ((∫ t in Ioi 0, 1-Real.exp (-N t)) + b))/C := by
  have h' (s : ℝ) (hs : s ∈ Ioc 0 V) :
      D s * ((b + ∫ t in Ioi V, N t) + ∫ t in Ioc s V, N t) =
      C⁻¹-1+z s * (1-Real.log (z s)) := by
    rw [add_assoc, ← split_tail N hN hs.1.le hs.2]
    exact hg s hs
  have hloc := entropy_on_interval hV (hN.mono_set Ioc_subset_Ioi_self)
    hD hz he hr hDN hG h'
  rw [hloc, integral_sub (hN.mono_set (Ioi_subset_Ioi hV))
    (hM.mono_set (Ioi_subset_Ioi hV)),split_tail _ hM le_rfl hV]
  field_simp
  ring

end FreeOrder.Upper
end
