import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.ExactPayment

/-! Specialize the payment check to the same packed multiplication as
the direct leaves. Reuse previously proved equations for all shared
subexpressions. -/
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
namespace FreeOrder.FullInfo.Packed
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

run_cmd liftTermElabM do
  let mut m : ChangeMixed.Memo := {}
  m := m.insert ``multiply (some (``mixedProduct,``mixedProduct_eq))
  let env ← getEnv
  for (name, _) in env.constants.toList do
    if `FreeOrder.FullInfo.Packed.Mixed |>.isPrefixOf name then
      let eqn := name ++ `correct
      if env.contains eqn then
        let old := name.replacePrefix `FreeOrder.FullInfo.Packed.Mixed `FreeOrder.FullInfo.Packed
        m := m.insert old (some (name,eqn))
  for key in [``ExactPayment.tiny, ``ExactPayment.basic] do
    m ← ChangeMixed.process key m
  pure ()

variable {n depth : Nat} {a : LeafData} {u : Cubes} {b : BasicRead}
    {p : Cert.Panel} {j : Cert.Large.Kind}

theorem Mixed.ExactPayment.basic_sound (h : a.Valid n) (hb : b.Valid n)
    (ht : Mixed.ExactPayment.basic a n p j u b = true) : Solved p j (depth+1) n u := by
  rw [Mixed.ExactPayment.basic.correct] at ht
  exact FreeOrder.FullInfo.Packed.ExactPayment.basic_sound h hb ht

theorem Mixed.ExactPayment.tiny_sound (h : a.Valid n) (hb : b.Valid n)
    (ht : Mixed.ExactPayment.tiny a n p j u b = true) : Solved p j (depth+1) n u := by
  rw [Mixed.ExactPayment.tiny.correct] at ht
  exact FreeOrder.FullInfo.Packed.ExactPayment.tiny_sound h hb ht

end FreeOrder.FullInfo.Packed
