import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.BatchRoute

/-! An indexed read can use the concatenation of several validated
pages. The previous decoder used a new proof at each change of page. -/
namespace FreeOrder.FullInfo.Packed.Source
open Cert Cert.Large

def block (s : Source) (m code : Nat) :=
  Source.mk (Routing.read s.keys m code) (Routing.read s.lo m code) (Routing.read s.hi m code)

theorem Valid.block {f : Sample → B} {s : Source} {n m code : Nat} (hs : s.Valid n f)
    (hc : Routing.fit n m code = true) :
    (Source.block s m code).Valid m f := by
  constructor
  · intro i hi
    simp only [Source.block,signed,Routing.read_get hi]
    exact hs.1 _ (Routing.address_lt hc hi)
  · intro i hi
    simp only [Source.block,signed,Routing.read_get hi]
    exact hs.2 _ (Routing.address_lt hc hi)

end FreeOrder.FullInfo.Packed.Source
