import FreeOrder.FullInfo.QuickMeta
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
namespace FreeOrder.FullInfo.Packed
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
run_cmd liftTermElabM do
  let mut m : ChangeProduct.Memo := {}
  m := m.insert ``multiply (some (``Ternary.quickProduct,``Ternary.quickProduct_eq))
  for key in [``ContractData.empty,``ContractData.branchTo,
    ``LeafData.direct,``LeafData.basic,``LeafData.refined] do
    m ← ChangeProduct.process key m
  pure ()

theorem Quick.direct {a : LeafData} {u : Cubes} {n depth : Nat} {p : Cert.Panel} {j : Cert.Large.Kind}
    (h : a.Valid n) (ht : Quick.LeafData.direct a n p j u = true) : Solved p j (depth+1) n u := by
  rw [Quick.LeafData.direct.correct] at ht
  exact h.direct ht

theorem Quick.basic {a : LeafData} {b : BasicRead} {u : Cubes} {n depth : Nat}
    {p : Cert.Panel} {j : Cert.Large.Kind} (h : a.Valid n) (hb : b.Valid n)
    (ht : Quick.LeafData.basic a n p j u b = true) : Solved p j (depth+1) n u := by
  rw [Quick.LeafData.basic.correct] at ht
  exact h.basic hb ht

theorem Quick.refined {a : LeafData} {b : RefinedRead} {u : Cubes} {n depth : Nat}
    {p : Cert.Panel} {j : Cert.Large.Kind} (h : a.Valid n) (hb : b.Valid n)
    (ht : Quick.LeafData.refined a n p j u b = true) : Solved p j (depth+1) n u := by
  rw [Quick.LeafData.refined.correct] at ht
  exact h.refined hb ht

theorem Quick.empty {a : ContractData} {u : Cubes} {n depth : Nat} {p : Cert.Panel}
    {j : Cert.Large.Kind} (h : a.Valid n)
    (ht : Quick.ContractData.empty a n j u = true) : Solved p j (depth+1) n u := by
  rw [Quick.ContractData.empty.correct] at ht
  exact h.empty ht

theorem Quick.branchTo {a : ContractData} {u left right : Cubes} {n depth : Nat} {p : Cert.Panel}
    {j : Cert.Large.Kind} {d : Cert.Large.Coord} {x y : Number}
    (h : a.Valid n) (ht : Quick.ContractData.branchTo a n j u d x y left right = true)
    (hl : Solved p j depth n left) (hr : Solved p j depth n right) :
    Solved p j (depth+1) n u := by
  rw [Quick.ContractData.branchTo.correct] at ht
  exact h.branchTo ht hl hr

end FreeOrder.FullInfo.Packed
