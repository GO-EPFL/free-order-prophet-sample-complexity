import FreeOrder.Certificate.Comparison
import FreeOrder.FullInfo.PlanRecursion
import FreeOrder.FullInfo.ListPlan

/-! # Every free-order guarantee must hold in the harder finite i.i.d. test family -/

open Set MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace FreeOrder.FullInfo
open FreeOrder.Model
open Cert.Order

theorem plan_is_play {Ω : Type} {n : ℕ} (X : Fin n → Ω → ℝ) (π : FreeOrder.Model.Plan n Unit) :
    Play X ∅ univ (realizationPayoff X π) := by
  apply plan_induction X π (Play X) (Play.leave)
  intro S R A i f hi hsub hk ht
  exact Play.look hi hsub hk ht

theorem maximum_eq_prophet {Ω : Type} {n : ℕ} [NeZero n]
    (X : Fin n → Ω → ℝ) (hn : ∀ i ω, 0 ≤ X i ω) :
    (fun ω => Instance.maximum (realization X ω)) = prophet X := by
  funext ω
  rw [prophet, Finset.sup'_apply]
  have h (i : Fin n) : X i ω ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) :=
    Finset.le_sup' (fun i => X i ω) (Finset.mem_univ i)
  exact le_antisymm (Instance.maximum_le _ ((hn 0 ω).trans (h 0)) h)
    (Finset.sup'_le _ _ fun i _ => Instance.le_maximum (realization X ω) i)

theorem known_to_iid {r : ℝ} (h : KnownGuarantee r) : AdaptiveIID r := by
  intro Ω _ μ _ n _ X hm hi hn hX _ _ hp
  rw [← maximum_eq_prophet X hn] at hp ⊢
  obtain ⟨π,hint,hπ⟩ := known_realization X h hm hi hn hX hp
  exact ⟨_, plan_is_play X π, hint, hπ⟩

theorem optimalCompetitiveRatio_le : optimalCompetitiveRatio ≤ Cert.Scalar.fraction := by
  exact Real.sSup_le (fun _ hr => Cert.Order.noLarger (known_to_iid hr))
    (le_trans (by norm_num) Cert.Scalar.fractionBounds.1.le)
end FreeOrder.FullInfo
end


namespace FreeOrder.FullInfo
open FreeOrder.Model Cert.Order MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section

theorem scan_eq_inspect {n : ℕ} (T : Fin n → ℝ → ℝ) (o : List (Fin n))
    (x : Values n) : scan (evaluate T) o x = inspect T o x := by
  induction o with
  | nil => rfl
  | cons i o ih =>
    rw [scan, inspect, ih]

theorem ordered_payoff {n : ℕ} (P : Instance n) (T : Fin n → ℝ → ℝ) (o : List (Fin n))
    (ho : Full o) :
    (listPlan o ho (evaluate T)).payoff P (Measure.dirac ()) =
      ∫ x : Values n, receipt T (fun i x => x i) o x ∂P.valuesLaw := by
  rw [FreeOrder.Model.Plan.payoff, Measure.prod_dirac, integral_map measurable_prodMk_right.aemeasurable
      (FreeOrder.Model.Plan.measurable_reward _).aestronglyMeasurable]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [listPlan_reward, scan_eq_inspect]
  rfl

theorem input_nonempty {n : ℕ} {P : Instance n} (hp : P.HasPositiveFiniteMaximum) :
    NeZero n := by
  constructor
  intro he
  subst n
  have hzero : ∀ x : Values 0, Instance.maximum x = 0 := by
    intro x
    exact le_antisymm (Instance.maximum_le _ le_rfl (fun i => Fin.elim0 i))
      (Instance.maximum_nonnegative _)
  have hh := hp.2
  simp [Instance.expectedMaximum,hzero] at hh

theorem prophet_eq_expectation {n : ℕ} [NeZero n] (P : Instance n) :
    (∫ x : Values n, prophet (fun i x => x i) x ∂P.valuesLaw) = P.expectedMaximum := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards [P.ae_nonnegative] with x hx
  rw [prophet, Finset.sup'_apply]
  have h (i : Fin n) : x i ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => x i) :=
    Finset.le_sup' (fun i => x i) (Finset.mem_univ i)
  exact le_antisymm (Finset.sup'_le _ _ fun i _ => Instance.le_maximum x i)
    (Instance.maximum_le x ((hx 0).trans (h 0)) h)

theorem guaranteed_to_known {r : ℝ} (h : Guaranteed r) : KnownGuarantee r := by
  intro n P hp
  haveI : NeZero n := input_nonempty hp
  have indep : iIndepFun (fun i (x : Values n) => x i) P.valuesLaw :=
    iIndepFun_pi (μ := P.law) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  obtain ⟨o,ho,_,hpay⟩ := h (Values n) P.valuesLaw n (fun i x => x i)
    (fun i => measurable_pi_apply i) (P.integrable_coordinate_of_maximum hp.1)
    (fun i => P.ae_nonnegative.mono (fun _ ha => ha i)) indep
  refine ⟨listPlan o ho (evaluate (option P.valuesLaw (fun i x => x i))), ?_⟩
  rw [ordered_payoff]
  rwa [prophet_eq_expectation P] at hpay

/-- Conditional only on the two explicitly identified interval checks. -/
theorem actual_ratio_eq
    (small : Cert.accepted Cert.makeTable = true)
    (large : Cert.Large.verify Cert.Large.make Cert.panels = true) :
    optimalCompetitiveRatio = Cert.Scalar.fraction := by
  have h := guaranteed_to_known (Cert.Order.exactConstant small large).1.1
  exact le_antisymm optimalCompetitiveRatio_le
    (le_csSup ⟨Cert.Scalar.fraction,fun _ h' => noLarger (known_to_iid h')⟩ h)

end
end FreeOrder.FullInfo
