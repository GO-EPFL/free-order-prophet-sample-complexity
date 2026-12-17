import FreeOrder.FullInfo.FreeSplit

namespace FreeOrder.FullInfo.Packed
open Cert Cert.Large

theorem Fork.bisect {u : Cubes} {j : Kind} {n : Nat} {d : Coord}
    (h : ((halves n u d).1.ok && (halves n u d).2.ok) = true) :
    Fork j n u (halves n u d).1 (halves n u d).2 := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  intro i hi
  refine ⟨false,d,?_⟩
  rw [(halves_correct (u.valid n) d).1.get h₁ i hi,
    (halves_correct (u.valid n) d).2.get h₂ i hi]
  rfl

end FreeOrder.FullInfo.Packed
