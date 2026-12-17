import FreeOrder.Statistics.BothSmall

/-! Delete a verified region from any position in the remaining list.
There is no need to recheck any earlier search. -/
namespace FreeOrder.FullInfo
open Cert Cert.Large Packed

def Outstanding (xs : List (Panel × Kind)) := ∀ r ∈ xs, Adaptive r

theorem Outstanding.insert {xs ys : List (Panel × Kind)} {r : Panel × Kind}
    (h : Outstanding (xs ++ ys)) (hr : Adaptive r) : Outstanding (xs ++ r :: ys) := by
  intro t ht
  rcases List.mem_append.mp ht with hx|hy
  · exact h t (List.mem_append_left _ hx)
  rcases List.mem_cons.mp hy with rfl|hy
  · exact hr
  exact h t (List.mem_append_right _ hy)

theorem Outstanding.append {xs ys : List (Panel × Kind)}
    (h : Outstanding xs) (k : Outstanding ys) : Outstanding (xs ++ ys) :=
  fun r hr => (List.mem_append.mp hr).elim (h r) (k r)

theorem Outstanding.cases {f : Panel} {js : List Kind}
    (h : ∀ j ∈ js, Certified f j (start f j)) :
    Outstanding (js.map fun j => (f,j)) := by
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  exact Or.inr (h j hj)

def interior := regions [p01,p02,p03,p04,p05,p06,p07,p08]

def edges (l r : List Kind) :=
  interior ++ l.map (fun j => (pMiddleZero,j)) ++ r.map (fun j => (pMidNine,j))

theorem edges_size (l r : List Kind) :
    (edges l r).length = 24 + l.length + r.length := by
  simp only [edges,List.length_append,List.length_map]
  rfl

theorem restore_edges {l r : List Kind}
    (hl : ∀ j ∈ [Kind.post,.long], j ∉ l → Certified pMiddleZero j (start pMiddleZero j))
    (hr : ∀ j ∈ [Kind.post,.long], j ∉ r → Certified pMidNine j (start pMidNine j))
    (h : Outstanding (edges l r)) : Outstanding pending28 := by
  have hi : Outstanding interior :=
    fun t ht => h t (List.mem_append_left _ (List.mem_append_left _ ht))
  have h₁ : Outstanding ([Kind.post,.long].map (fun j => (pMiddleZero,j))) := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    by_cases hs : j ∈ l
    · exact h _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j,hs,rfl⟩)))
    exact Or.inr (hl j hj hs)
  have h₂ : Outstanding ([Kind.post,.long].map (fun j => (pMidNine,j))) := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    by_cases hs : j ∈ r
    · exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨j,hs,rfl⟩))
    exact Or.inr (hr j hj hs)
  exact (hi.append h₁).append h₂

end FreeOrder.FullInfo
