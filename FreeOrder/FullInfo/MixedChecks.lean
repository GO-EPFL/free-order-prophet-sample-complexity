import FreeOrder.FullInfo.MixedMeta
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
namespace FreeOrder.FullInfo.Packed
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
run_cmd liftTermElabM do
  let mut m : ChangeMixed.Memo := {}
  m := m.insert ``multiply (some (``mixedProduct,``mixedProduct_eq))
  for key in [``ContractData.empty,``ContractData.branchTo,
    ``LeafData.direct,``LeafData.basic,``LeafData.refined, ``Tiny.direct, ``Tiny.basic, ``Crossing.direct, ``Crossing.basic] do
    m ← ChangeMixed.process key m
  pure ()

theorem Mixed.direct {a : LeafData} {u : Cubes} {n depth : Nat} {p : Cert.Panel} {j : Cert.Large.Kind}
    (h : a.Valid n) (ht : Mixed.LeafData.direct a n p j u = true) : Solved p j (depth+1) n u := by
  rw [Mixed.LeafData.direct.correct] at ht
  exact h.direct ht

theorem Mixed.basic {a : LeafData} {b : BasicRead} {u : Cubes} {n depth : Nat}
    {p : Cert.Panel} {j : Cert.Large.Kind} (h : a.Valid n) (hb : b.Valid n)
    (ht : Mixed.LeafData.basic a n p j u b = true) : Solved p j (depth+1) n u := by
  rw [Mixed.LeafData.basic.correct] at ht
  exact h.basic hb ht

theorem Mixed.refined {a : LeafData} {b : RefinedRead} {u : Cubes} {n depth : Nat}
    {p : Cert.Panel} {j : Cert.Large.Kind} (h : a.Valid n) (hb : b.Valid n)
    (ht : Mixed.LeafData.refined a n p j u b = true) : Solved p j (depth+1) n u := by
  rw [Mixed.LeafData.refined.correct] at ht
  exact h.refined hb ht

theorem Mixed.Tiny.direct_sound {a : LeafData} {u : Cubes} {n depth : Nat} {p : Cert.Panel} {j : Cert.Large.Kind}
    (h : a.Valid n) (ht : Mixed.Tiny.direct a n p j u = true) : Solved p j (depth+1) n u := by
  rw [Mixed.Tiny.direct.correct] at ht
  exact FreeOrder.FullInfo.Packed.Tiny.direct_sound h ht

theorem Mixed.Tiny.basic_sound {a : LeafData} {b : BasicRead} {u : Cubes} {n depth : Nat}
    {p : Cert.Panel} {j : Cert.Large.Kind} (h : a.Valid n) (hb : b.Valid n)
    (ht : Mixed.Tiny.basic a n p j u b = true) : Solved p j (depth+1) n u := by
  rw [Mixed.Tiny.basic.correct] at ht
  exact FreeOrder.FullInfo.Packed.Tiny.basic_sound h hb ht

theorem Mixed.Crossing.direct_sound {a : LeafData} {u : Cubes} {n depth : Nat} {p : Cert.Panel} {j : Cert.Large.Kind}
    (h : a.Valid n) (ht : Mixed.Crossing.direct a n p j u = true) : Solved p j (depth+1) n u := by
  rw [Mixed.Crossing.direct.correct] at ht
  exact FreeOrder.FullInfo.Packed.Crossing.direct_sound h ht

theorem Mixed.Crossing.basic_sound {a : LeafData} {b : BasicRead} {u : Cubes} {n depth : Nat}
    {p : Cert.Panel} {j : Cert.Large.Kind} (h : a.Valid n) (hb : b.Valid n)
    (ht : Mixed.Crossing.basic a n p j u b = true) : Solved p j (depth+1) n u := by
  rw [Mixed.Crossing.basic.correct] at ht
  exact FreeOrder.FullInfo.Packed.Crossing.basic_sound h hb ht

end FreeOrder.FullInfo.Packed
