import Lean
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.FullInfo.UniformProduct
import FreeOrder.FullInfo.WideContract

/-! Generate extensionally equal checkers using the faster packed product.
The declarations are ordinary definitions and kernel-checked equality
theorems. The metaprogram contributes no assumptions to their proofs. -/
open Lean Lean.Meta Lean.Elab Lean.Elab.Command
namespace FreeOrder.FullInfo.Packed

namespace ChangeUniform
abbrev Memo := NameMap (Option (Name × Name))
def target (n : Name) := `FreeOrder.FullInfo.Packed.Uniform ++ n.replacePrefix `FreeOrder.FullInfo.Packed Name.anonymous

def rename (e : Expr) (n : Name) (v : Expr) : Expr :=
  e.replace fun z => if z.isConstOf n then some v else none

partial def process (n : Name) (m : Memo) : MetaM Memo := do
  if m.contains n || !(`FreeOrder.FullInfo.Packed).isPrefixOf n then return m
  let some (.defnInfo d) := (← getEnv).find? n | return m.insert n none
  let mut memo := m.insert n none
  let mut replacements := #[]
  for child in d.value.getUsedConstants do
    memo ← process child memo
    if let some (some p) := memo.get? child then
      replacements := replacements.push (child,p)
  if replacements.isEmpty then return memo
  unless d.levelParams.isEmpty do throwError "unexpected universe parameters in {n}"
  let fresh := target n
  let proof := fresh ++ `correct
  let mut body := d.value
  let mut path := none
  for (child,(alt,lemmaName)) in replacements do
    let type ← inferType (mkConst child)
    let eq ← withLocalDeclD `op type fun op => do
      let f ← mkLambdaFVars #[op] (rename body child op)
      mkCongrArg f (mkConst lemmaName)
    path ← match path with
      | none => pure (some eq)
      | some e => some <$> mkEqTrans eq e
    body := rename body child (mkConst alt)
  let some cert := path | throwError "missing proof for {n}"
  addDecl (.defnDecl {d with name:=fresh,value:=body,all:=[fresh]})
  let ty ← mkEq (mkConst fresh) (mkConst n)
  addDecl (.thmDecl {name:=proof,type:=ty,levelParams:=[],value:=cert})
  return memo.insert n (some (fresh,proof))

end ChangeUniform
end FreeOrder.FullInfo.Packed
