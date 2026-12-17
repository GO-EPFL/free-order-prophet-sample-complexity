import FreeOrder.FullInfo.BatchRoute
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks

/-! A split is independent of the depth left in the search. Certify several
levels at once and apply the checked splits only to the lanes needed at
each level. The search depth still decreases along every edge. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.Large Oracle
variable {u b left right : Cubes} {j : Kind} {n m depth : Nat} {p : Panel}
  {d : Coord} {a : ContractData} {x y : Number}

def Links (j : Kind) (n : Nat) (u left right : Cubes) : Prop :=
  ∀ i < n, let b := (evalregion table j (u.get i)).box
           split b (splitCoord j b) = (left.get i,right.get i)

theorem Links.from_halves
    (h : b.Valid n (fun i => (evalregion table j (u.get i)).box))
    (hw : branchesOK n b j d x y = true)
    (hl : left.equal n (halves n b d).1 = true)
    (hr : right.equal n (halves n b d).2 = true) :
    Links j n u left right := by
  simp only [branchesOK,Bool.and_eq_true] at hw
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hw
  intro i hi
  have idx := (widths_correct h h1 i hi).symm.trans (compareWidths_correct h2 i hi)
  dsimp only
  rw [Cubes.equal_sound hl hi,Cubes.equal_sound hr hi,
    (halves_correct h d).1.get h3 i hi,(halves_correct h d).2.get h4 i hi,idx]

theorem Links.checked (h : a.Valid n) (ht : a.branchTo n j u d x y left right = true) :
    Links j n u left right := by
  simp only [ContractData.branchTo,ContractData.branch,Bool.and_eq_true] at ht
  exact from_halves (h.eval (u.valid n) ht.1.1.1 j).box ht.1.1.2 ht.1.2 ht.2

theorem Links.quick (h : a.Valid n)
    (ht : Quick.ContractData.branchTo a n j u d x y left right = true) :
    Links j n u left right := by
  rw [Quick.ContractData.branchTo.correct] at ht
  exact checked h ht

theorem Links.wide (h : a.Valid n) (ht : Wide.branchTo a n j u d x y left right = true) :
    Links j n u left right := by
  simp only [Wide.branchTo,Wide.branch,Bool.and_eq_true] at ht
  exact from_halves (Wide.eval_correct h (u.valid n) ht.1.1.1 j).box ht.1.1.2 ht.1.2 ht.2

theorem Links.slice {offset : Nat} (h : Links j n u left right) (hs : offset+m ≤ n) :
    Links j m (u.drop offset) (left.drop offset) (right.drop offset) := by
  intro i hi
  simp only [Cubes.drop,Cubes.mapWords_get (fun x => lane_right x i offset)]
  exact h (i+offset) (by omega)

theorem Links.apply (h : Links j n u left right) (hl : Solved p j depth n left)
    (hr : Solved p j depth n right) : Solved p j (depth+1) n u := by
  intro i hi
  apply Oracle.pair rfl <;> rw [h i hi]
  · exact hl i hi
  · exact hr i hi

theorem Solved.of_first (h : Solved p j 1 n u) : Solved p j (depth+1) n u := by
  intro i hi
  have ht := h i hi
  unfold Done at *
  rw [search] at ht ⊢
  split
  · rfl
  · rename_i hn
    rw [if_neg hn] at ht
    simp only [search] at ht
    contradiction

end FreeOrder.FullInfo.Packed
