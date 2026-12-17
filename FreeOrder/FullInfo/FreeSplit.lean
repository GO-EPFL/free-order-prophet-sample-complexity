import FreeOrder.FullInfo.BatchLinks

/-! A subdivision proof need not follow the heuristic of the original
search. The verifier checks both children of every split. The choice
of axis, and whether to contract before splitting, can vary by node. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.Large Oracle

def beforeSplit (j : Kind) (b : Cube) (trim : Bool) :=
  if trim then (evalregion table j b).box else b

inductive Certified (p : Panel) (j : Kind) : Cube → Prop where
  | leaf {b : Cube} {d : Nat} (h : Done p j b d) : Certified p j b
  | branch {b : Cube} (trim : Bool) (d : Coord)
      (hl : Certified p j (split (beforeSplit j b trim) d).1)
      (hr : Certified p j (split (beforeSplit j b trim) d).2) : Certified p j b

def Cover (p : Panel) (j : Kind) (n : Nat) (u : Cubes) : Prop :=
  ∀ i < n, Certified p j (u.get i)

def Fork (j : Kind) (n : Nat) (u left right : Cubes) : Prop :=
  ∀ i < n, ∃ trim d, split (beforeSplit j (u.get i) trim) d = (left.get i,right.get i)

variable {n m depth : Nat} {p : Panel} {j : Kind} {a : ContractData}
  {u v b left right : Cubes} {d : Coord}

theorem Solved.cover (h : Solved p j depth n u) : Cover p j n u :=
  fun i hi => Certified.leaf (h i hi)

theorem Cover.append (hu : Cover p j n u) (hv : Cover p j m v) :
    Cover p j (n+m) (u.append n v) := by
  intro i hi
  by_cases h : i < n
  · rw [Cubes.append,Cubes.zipWords_get_left (joinWord_left h)]
    exact hu i h
  rw [Cubes.append,Cubes.zipWords_get_right (joinWord_right (by omega : n ≤ i))]
  exact hv (i-n) (by omega)

theorem Cover.routeTo {code : Nat} (h : Cover p j n u) (hc : Routing.fit n m code = true)
    (he : (u.route m code).equal m v = true) : Cover p j m v := by
  intro i hi
  rw [← Cubes.equal_sound he hi,Cubes.route,Cubes.mapWords_get (Routing.read_get hi code)]
  exact h _ (Routing.address_lt hc hi)

theorem Cover.root (h : Cover p j n u) {i : Nat} (hi : i < n)
    (he : EqualBox (u.get i) (start p j) = true) : Certified p j (start p j) := by
  rw [← equalBox_sound he]
  exact h i hi

def checkHalves (n : Nat) (b : Cubes) (d : Coord) (l r : Cubes) : Bool :=
  let t := halves n b d
  t.1.ok && t.2.ok && l.equal n t.1 && r.equal n t.2

theorem Fork.of_halves {trim : Bool}
    (h : b.Valid n (fun i => beforeSplit j (u.get i) trim))
    (ht : checkHalves n b d left right = true) : Fork j n u left right := by
  simp only [checkHalves,Bool.and_eq_true] at ht
  intro i hi
  refine ⟨trim,d,?_⟩
  rw [Cubes.equal_sound ht.1.2 hi,Cubes.equal_sound ht.2 hi,
    (halves_correct h d).1.get ht.1.1.1 i hi,(halves_correct h d).2.get ht.1.1.2 i hi]

theorem Fork.raw (ht : checkHalves n u d left right = true) : Fork j n u left right :=
  Fork.of_halves (trim:=false) (u.valid n) ht

def checkTrim (a : ContractData) (n : Nat) (j : Kind) (u : Cubes) (d : Coord) (l r : Cubes) :=
  a.test n u && checkHalves n (a.eval n j u).box d l r

def checkWide (a : ContractData) (n : Nat) (j : Kind) (u : Cubes) (d : Coord) (l r : Cubes) :=
  a.test n u && checkHalves n (Wide.eval a n j u).box d l r

theorem Fork.trim (h : a.Valid n) (ht : checkTrim a n j u d left right = true) :
    Fork j n u left right := by
  obtain ⟨ht,hs⟩ := Bool.and_eq_true_iff.mp ht
  exact Fork.of_halves (trim:=true) (h.eval (u.valid n) ht j).box hs

theorem Fork.wide (h : a.Valid n) (ht : checkWide a n j u d left right = true) :
    Fork j n u left right := by
  obtain ⟨ht,hs⟩ := Bool.and_eq_true_iff.mp ht
  exact Fork.of_halves (trim:=true) (Wide.eval_correct h (u.valid n) ht j).box hs

theorem Fork.slice {offset : Nat} (h : Fork j n u left right) (hs : offset+m ≤ n) :
    Fork j m (u.drop offset) (left.drop offset) (right.drop offset) := by
  intro i hi
  simp only [Cubes.drop,Cubes.mapWords_get (fun x => lane_right x i offset)]
  exact h (i+offset) (by omega)

theorem Fork.apply (h : Fork j n u left right) (hl : Cover p j n left)
    (hr : Cover p j n right) : Cover p j n u := by
  intro i hi
  obtain ⟨trim,d,he⟩ := h i hi
  apply Certified.branch trim d <;> rw [he]
  · exact hl i hi
  · exact hr i hi

end FreeOrder.FullInfo.Packed
