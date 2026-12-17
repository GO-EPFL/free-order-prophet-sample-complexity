import Lean

/-! A notation for expanding fixed-width hexadecimal coefficients to
128-bit lanes during elaboration. Each decoded natural number becomes
an ordinary numeral in the proof term. The verifier checks that numeral
in exactly the same way as an explicit literal. -/
open Lean Lean.Elab.Term
namespace FreeOrder.FullInfo.Packed

syntax "packedWord(" num "," num "," num "," num ")" : term

elab_rules : term
  | `(packedWord($n:num,$w:num,$bias:num,$raw:num)) => do
    let count := n.getNat
    let bits := w.getNat
    let offset := bias.getNat
    let code := raw.getNat
    unless bits ≤ 128 && count ≤ 65536 do
      throwError "invalid packed coefficient dimensions"
    let mut out := 0
    for j in [:count] do
      let digit := (code >>> (j*bits)) % (2^bits)
      out := out + ((offset+digit) <<< (128*j))
    return mkRawNatLit out

end FreeOrder.FullInfo.Packed
