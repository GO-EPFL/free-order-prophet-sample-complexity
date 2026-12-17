import FreeOrder.Upper.RaisedTransfer

/-! Rewrite the compact comparison in the original reward scale. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model
namespace FreeOrder.Upper.Pooling
variable {η b a x p q D δ r m : ℝ} {z : State}

theorem idealNet_integral (hη : η ∈ Ioo (0:ℝ) 1) (hb : 0 < z.1.2)
    (hd : 0 < 1+δ) (hr : m*(p*z.2.1+q*z.2.2.1) = r) (D : ℝ) :
    m^2 * idealNet η p q D δ z =
      ∫ t in Icc η 1, m*observed z.1 t *
        (m*integratedTail z.1 t+m*idealTilt (liftPair δ z).2 η D t-r) := by
  let y := (liftPair δ z).2
  let A := fun t => observed z.1 t*(integratedTail z.1 t +
    2/5*(integratedTail y t-meanHazard y.1.val y.2 η))
  let B := fun t => observed z.1 t *
    adjustment (prefixLaw η) (prefixWeight η) referenceSurvival (observed y) t
  let C := p*z.2.1+q*z.2.2.1
  have hy : 0 < y.2 := mul_pos hd hb
  have hf := observed_time z.1 hb hη.1
  have hg := observed_time y hy hη.1
  have hi : IntegrableOn A (Icc η 1) := (hf.mul
    ((integrated_time z.1 hb (Ioo_subset_Ioc_self hη)).add (continuousOn_const.mul
      ((integrated_time y hy (Ioo_subset_Ioc_self hη)).sub continuousOn_const)))).integrableOn_Icc
  have hj : IntegrableOn B (Icc η 1) := IntegrableOn.continuousOn_mul hf
    (prefix_adjustment_integrable hg.integrableOn_Icc) isCompact_Icc
  have hk : IntegrableOn (observed z.1) (Icc η 1) := hf.integrableOn_Icc
  change m^2*((∫ t in Icc η 1, A t)+D*(∫ t in Icc η 1, B t)-
    C*(∫ t in Icc η 1, observed z.1 t)) = _
  have hAB : IntegrableOn (fun t => A t + D*B t) (Icc η 1) := hi.add (hj.const_mul D)
  rw [← integral_const_mul D,← integral_const_mul C,← integral_add hi (hj.const_mul _),
    ← integral_sub hAB (hk.const_mul _),← integral_const_mul,← hr]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only [A,B,C,y,idealTilt]
  ring

variable {n : ℕ} (P : Instance n) (i : Fin n)

theorem row_net_integral (hP : ∀ j, ∀ᵐ y ∂P.law j, y ≤ 1) (hp : 0 < moment P i)
    (hη : η ∈ Ioo (0:ℝ) 1) (hb : 0 < b) (hd : 0 < 1+δ) (a x p q D : ℝ) :
    let z := rowState P i hP hp a x b
    (moment P i)^2 * idealNet η p q D δ z =
      ∫ t in Icc η 1, moment P i*observed z.1 t *
        (moment P i*integratedTail z.1 t+moment P i*idealTilt (liftPair δ z).2 η D t-
          reserveChance P i a x p q) := by
  intro z
  refine idealNet_integral hη hb hd ?_ D
  dsimp only [z,rowState,reserveChance]
  field_simp

end FreeOrder.Upper.Pooling
end
