import FreeOrder.FullInfo.UniformMeta
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
namespace FreeOrder.FullInfo.Packed
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
run_cmd liftTermElabM do
  let mut m : ChangeUniform.Memo := {}
  m := m.insert ``multiply (some (``uniformProduct,``uniformProduct_eq))
  for key in [``ContractData.empty,``ContractData.branchTo,
    ``LeafData.direct,``LeafData.basic,``LeafData.refined, ``Tiny.direct, ``Tiny.basic, ``Crossing.direct, ``Crossing.basic] do
    m ← ChangeUniform.process key m
  pure ()

theorem Uniform.direct {a : LeafData} {u : Cubes} {n depth : Nat} {p : Cert.Panel} {j : Cert.Large.Kind}
    (h : a.Valid n) (ht : Uniform.LeafData.direct a n p j u = true) : Solved p j (depth+1) n u := by
  rw [Uniform.LeafData.direct.correct] at ht
  exact h.direct ht

theorem Uniform.basic {a : LeafData} {b : BasicRead} {u : Cubes} {n depth : Nat}
    {p : Cert.Panel} {j : Cert.Large.Kind} (h : a.Valid n) (hb : b.Valid n)
    (ht : Uniform.LeafData.basic a n p j u b = true) : Solved p j (depth+1) n u := by
  rw [Uniform.LeafData.basic.correct] at ht
  exact h.basic hb ht

theorem Uniform.refined {a : LeafData} {b : RefinedRead} {u : Cubes} {n depth : Nat}
    {p : Cert.Panel} {j : Cert.Large.Kind} (h : a.Valid n) (hb : b.Valid n)
    (ht : Uniform.LeafData.refined a n p j u b = true) : Solved p j (depth+1) n u := by
  rw [Uniform.LeafData.refined.correct] at ht
  exact h.refined hb ht

theorem Uniform.Tiny.direct_sound {a : LeafData} {u : Cubes} {n depth : Nat} {p : Cert.Panel} {j : Cert.Large.Kind}
    (h : a.Valid n) (ht : Uniform.Tiny.direct a n p j u = true) : Solved p j (depth+1) n u := by
  rw [Uniform.Tiny.direct.correct] at ht
  exact FreeOrder.FullInfo.Packed.Tiny.direct_sound h ht

theorem Uniform.Tiny.basic_sound {a : LeafData} {b : BasicRead} {u : Cubes} {n depth : Nat}
    {p : Cert.Panel} {j : Cert.Large.Kind} (h : a.Valid n) (hb : b.Valid n)
    (ht : Uniform.Tiny.basic a n p j u b = true) : Solved p j (depth+1) n u := by
  rw [Uniform.Tiny.basic.correct] at ht
  exact FreeOrder.FullInfo.Packed.Tiny.basic_sound h hb ht

theorem Uniform.Crossing.direct_sound {a : LeafData} {u : Cubes} {n depth : Nat} {p : Cert.Panel} {j : Cert.Large.Kind}
    (h : a.Valid n) (ht : Uniform.Crossing.direct a n p j u = true) : Solved p j (depth+1) n u := by
  rw [Uniform.Crossing.direct.correct] at ht
  exact FreeOrder.FullInfo.Packed.Crossing.direct_sound h ht

theorem Uniform.Crossing.basic_sound {a : LeafData} {b : BasicRead} {u : Cubes} {n depth : Nat}
    {p : Cert.Panel} {j : Cert.Large.Kind} (h : a.Valid n) (hb : b.Valid n)
    (ht : Uniform.Crossing.basic a n p j u b = true) : Solved p j (depth+1) n u := by
  rw [Uniform.Crossing.basic.correct] at ht
  exact FreeOrder.FullInfo.Packed.Crossing.basic_sound h hb ht

end FreeOrder.FullInfo.Packed
