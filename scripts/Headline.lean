import FreeOrder
import Lean.Util.CollectAxioms

/-!
The proof passes only if a term has this precise closed type. The constants
in the bounds are existentially quantified here. No gap guarantee, successful
computation, or correctness hypothesis may be added as an argument.
-/

open FreeOrder.Model

def FreeOrderRatioStatement : Prop :=
  optimalCompetitiveRatio = Cert.IID.Scalar.fraction

def FreeOrderUniformStatement : Prop :=
  ∃ c K ε₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      sampleComplexity ε < ⊤ ∧
      c / ε ≤ ((sampleComplexity ε).toNat : ℝ) ∧
      ((sampleComplexity ε).toNat : ℝ) ≤ K / ε

def FreeOrderFiniteStatement : Prop :=
  ∃ c K ε₀ : ℝ, ∃ n₀ : ℕ, 0 < c ∧ 0 < K ∧ 0 < ε₀ ∧
    ∀ n ≥ n₀, ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      let scale := if ε = 0 then (n : ℝ) else min (n : ℝ) (1 / ε)
      sampleComplexityAt ε n < ⊤ ∧
      c * scale ≤ ((sampleComplexityAt ε n).toNat : ℝ) ∧
      ((sampleComplexityAt ε n).toNat : ℝ) ≤ K * scale

open Lean Elab Command Meta

/-- Look up a closed declaration by name without making the checker's own
type depend on it. Missing, conditional and axiom-dependent claims fail. -/
private def checkClaim (decl target : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some ci := env.find? decl | throwError "Missing theorem {decl}"
  unless ci.isTheorem do throwError "{decl} is not a theorem."
  let ok ← liftTermElabM do
    Meta.withTransparency .all do
      Meta.isDefEq ci.type (mkConst target)
  unless ok do throwError "Incorrect statement or additional hypotheses in {decl}"
  let deps ← liftCoreM (collectAxioms decl)
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let bad := deps.filter fun n => !allowed.contains n
  unless bad.isEmpty do throwError "Nonstandard axioms in {decl}: {bad}"
  logInfo m!"Checked the exact statement of {decl}."

run_cmd do
  checkClaim (Name.str (Name.str .anonymous "FreeOrder") "uniform_budget_bounds")
    (Name.str .anonymous "FreeOrderUniformStatement")

run_cmd do
  checkClaim (Name.str (Name.str .anonymous "FreeOrder") "finite_budget_bounds")
    (Name.str .anonymous "FreeOrderFiniteStatement")

run_cmd do
  checkClaim (Name.str (Name.str .anonymous "FreeOrder") "full_information_constant")
    (Name.str .anonymous "FreeOrderRatioStatement")

#print axioms FreeOrder.full_information_constant
#print axioms FreeOrder.uniform_budget_bounds
#print axioms FreeOrder.finite_budget_bounds
