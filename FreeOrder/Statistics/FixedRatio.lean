import FreeOrder.Statistics.BoundedReduction
import FreeOrder.Lower.NearCritical

/-! Horizon-specific known-law benchmark. The additive converse has
no computation hypotheses and also holds for the learning model. -/
noncomputable section
open FreeOrder.Model FreeOrder.FullInfo FreeOrder.Upper.Bottom MeasureTheory
namespace FreeOrder

def KnownAt (n : ℕ) (r : ℝ) : Prop :=
  ∀ P : Instance n, P.HasPositiveFiniteMaximum →
    ∃ π : Plan n Unit, r*P.expectedMaximum ≤ π.payoff P (Measure.dirac ())

def ratioAt (n : ℕ) := sSup {r : ℝ | KnownAt n r}

theorem fixed_converse :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ r, KnownAt n r → r ≤ Cert.IID.Scalar.fraction + K/n := by
  obtain ⟨D,K,_,hK,h⟩ := Lower.HillKertz.finite_iid_rate
  refine ⟨K,hK,?_⟩
  intro n hn r hr
  obtain ⟨P,hP,_,_,_,hbad⟩ := h n hn
  obtain ⟨π,hπ⟩ := hr P hP
  let L : Learner n 0 :=
    { Seed := Unit, seedLaw := Measure.dirac ()
      policy := π.changeSeed (fun _ => ()) measurable_const }
  have he : L.expectedReward P = π.payoff P (Measure.dirac ()) := by
    have hp := (MeasurePreserving.id P.valuesLaw).prod
      (show MeasurePreserving (fun _ : Reservoir n 0 × Unit => ())
        ((P.reservoirLaw 0).prod (Measure.dirac ())) (Measure.dirac ()) from
        ⟨measurable_const,by simp⟩)
    have hh := integral_map (μ:=P.valuesLaw.prod ((P.reservoirLaw 0).prod (Measure.dirac ())))
      hp.measurable.aemeasurable π.measurable_reward.aestronglyMeasurable
    rw [hp.map_eq] at hh
    change (∫ z, (π.changeSeed (fun _ => ()) measurable_const).reward z
      ∂P.valuesLaw.prod ((P.reservoirLaw 0).prod (Measure.dirac ()))) = _
    simp_rw [Plan.changeSeed_reward]
    exact hh.symm
  exact le_of_mul_le_mul_right ((hπ.trans_eq he.symm).trans (hbad 0 L)) hP.2

theorem fixed_ratio_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      ratioAt n ≤ Cert.IID.Scalar.fraction + K/n := by
  obtain ⟨K,hK,h⟩ := fixed_converse
  refine ⟨K,hK,fun n hn => Real.sSup_le (fun r hr => h n hn r hr) ?_⟩
  have hp : 0 < Cert.IID.Scalar.fraction := by linarith [Cert.IID.Scalar.fractionBounds.1]
  positivity

theorem fixed_ratio_of_outer {C ρ A E : ℝ} (hρ : 0 < ρ) (hE : 1 ≤ E)
    (hout : OuterRate C ρ A E) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, C + (ρ/4)/n ≤ ratioAt n := by
  obtain ⟨K,_,h⟩ := fixed_converse
  have hE' := zero_lt_one.trans_le hE
  let D := ⌈4*E/ρ⌉₊
  have hd : 0 < D := Nat.ceil_pos.mpr (by positivity)
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  have hdE : 4*E ≤ D*ρ := (div_le_iff₀ hρ).mp (Nat.le_ceil _)
  refine ⟨max 1 ⌈Real.log (D:ℝ)⌉₊,?_⟩
  intro n hn
  have hn' : 1 ≤ n := (le_max_left _ _).trans hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
  let m := D*n
  have hm : 1 ≤ m := Nat.mul_pos hd hn'
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hlogD : Real.log (D:ℝ) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hm' : (m:ℝ) = D*(n:ℝ) := Nat.cast_mul _ _
  have hlog : 1 + Real.log (m:ℝ) ≤ 2*n := by
    rw [hm',Real.log_mul hd'.ne' hn0.ne']
    linarith only [hlogD,Real.log_le_sub_one_of_pos hn0]
  have hp := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  have hs : 1/(2*(n:ℝ)) ≤ min (1/(n:ℝ)) (1/(1+Real.log (m:ℝ))) :=
    le_min (one_div_le_one_div_of_le hn0 (by linarith))
      (one_div_le_one_div_of_le (by positivity) hlog)
  have herr : E/m ≤ ρ/4/n := by
    rw [div_le_div_iff₀ hm0 hn0,hm']
    linarith only [mul_le_mul_of_nonneg_right hdE hn0.le]
  obtain ⟨k,_,L,hL⟩ := hout n m hn' hm
  apply le_csSup (s := {r | KnownAt n r}) ⟨Cert.IID.Scalar.fraction + K/n, fun r hr => h n hn' r hr⟩
  intro P hP
  obtain ⟨π,hπ⟩ := learner_purification L P hP.1
  refine ⟨π,le_trans ?_ ((hL P hP).trans hπ)⟩
  apply mul_le_mul_of_nonneg_right _ hP.2.le
  have he : ρ*(1/(2*(n:ℝ))) = 2*(ρ/4/n) := by ring
  linarith only [he,herr,mul_le_mul_of_nonneg_left hs hρ.le]

theorem fixed_ratio_of_branches (h : BranchRates Cert.IID.Scalar.fraction) :
    ∃ a A : ℝ, ∃ n₀ : ℕ, 0 < a ∧ 0 < A ∧ ∀ n ≥ n₀,
      a/n ≤ ratioAt n - optimalCompetitiveRatio ∧ ratioAt n - optimalCompetitiveRatio ≤ A/n := by
  obtain ⟨hl,hu⟩ := Cert.IID.Scalar.fractionBounds
  obtain ⟨ρ,K,E,hρ,_,hE,_,hout⟩ := outer_of_bounded (by linarith)
    (bounded_of_branches (by linarith) h)
  obtain ⟨m,hm⟩ := fixed_ratio_of_outer hρ hE hout
  obtain ⟨A,hA,hup⟩ := fixed_ratio_upper
  refine ⟨ρ/4,A,max m 1,by positivity,hA,?_⟩
  intro n hn
  rw [(reduce_to_branches h).1]
  have hl' := hm n ((le_max_left _ _).trans hn)
  have hu' := hup n ((le_max_right _ _).trans hn)
  constructor <;> linarith only [hl',hu']

end FreeOrder
end
