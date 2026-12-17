import FreeOrder.Certificate.PassSound
import FreeOrder.Certificate.PanelData

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

variable {J σ : K} {f : Panel} {b : Cube}

theorem exhaustive (hp : Smooth p log) (hc : Reliable c p log)
    (hs : Admissible p s) (hm : Mode j s) (ha : Alive p j s σ) (hj : Saving p s J)
    (n : Nat) (hb : Within j b s) (ok : search c f j b n = none) :
    Bounds f p log s j σ J := by
  induction n generalizing b with
  | zero => simp [search] at ok
  | succ n ih =>
    have hl := regionSound hp hc hs hm hb
    rw [search] at ok
    by_cases h : pass c f j (region c j b) = true
    · exact passSound hp hc hs hm hl ha hj rfl rfl h
    simp only [hl.retain,Bool.false_or,if_neg h] at ok
    let pair := split (region c j b).box (splitCoord j (region c j b).box)
    cases he : search c f j pair.1 n with
    | some z => simp only [pair] at he; simp only [he] at ok; contradiction
    | none =>
      simp only [pair] at he
      simp only [he] at ok
      rcases splitSound hl.box (splitCoord j (region c j b).box) with h₁|h₂
      · exact ih h₁ he
      · exact ih h₂ ok

def works (f : Panel) (p : Clock K) (log : K → K) (a : K) : Prop :=
  f.Good K ∧ (f.low:K)/1000 ≤ a ∧ a ≤ (f.high:K)/1000 ∧
  ∀ (s : State K) (j : Kind) (σ J : K), s.a = a → Admissible p s →
    Mode j s → Alive p j s σ → Saving p s J → Bounds f p log s j σ J

theorem panelSound (hp : Smooth p log) (hc : Reliable c p log)
    {a : K} (hlo : (f.low:K)/1000 ≤ a) (hhi : a ≤ (f.high:K)/1000)
    (ok : doneWith c f = true) : works f p log a := by
  simp only [doneWith,Bool.and_eq_true,checked,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨hf,hs⟩,hl⟩,ht⟩ := ok
  refine ⟨Panel.good hf,hlo,hhi,?_⟩
  intro s j σ J he h hm ha hj
  subst a
  apply exhaustive hp hc h hm ha hj 90 (startSound hp h hm hf hlo hhi)
  cases j
  · exact hs
  · exact hl
  · exact ht

def adjacent (start : Int) : List Panel → Bool
  | [] => start = 1000
  | h::t => start = h.low && adjacent h.high t

theorem locate {ps : List Panel} {a : K} {i : Int}
    (h : adjacent i ps = true) (hl : (i:K)/1000 ≤ a) (hu : a ≤ 1) (hh : i < 1000 ∨ (i:K)/1000 < a) :
    ∃ f ∈ ps, (f.low:K)/1000 ≤ a ∧ a ≤ (f.high:K)/1000 := by
  induction ps generalizing i with
  | nil =>
    simp only [adjacent,decide_eq_true_eq] at h
    subst i
    norm_num at hh
    exact (hu.not_gt hh).elim
  | cons f t ih =>
    simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_or_gt a ((f.high:K)/1000) with h₁|h₁
    · exact ⟨f,List.mem_cons_self,by rwa [← h.1],h₁⟩
    · obtain ⟨g,hg,hl',hu'⟩ := ih h.2 h₁.le (Or.inr h₁)
      exact ⟨g,List.mem_cons_of_mem _ hg,hl',hu'⟩

theorem adjacentData : adjacent 2 panels = true := by decide

/-- If all declared panels pass, the same polynomial works for every
    admissible state of a fixed weight. No assumption about splitting
    order, the proposed coefficients, or the cache generator is required. -/
theorem largeCorrect {ps : List Panel} (h : adjacent 2 ps = true) (ok : verify c ps = true)
    (hp : Smooth p log) {a : K} (hl : 1/500 ≤ a) (hu : a ≤ 1) :
    ∃ f ∈ ps, works f p log a := by
  have ht : ((2:Int):K)/1000 ≤ a := by norm_num; linarith only [hl]
  obtain ⟨f,hf,h₁,h₂⟩ := locate h ht hu (Or.inl (by decide))
  simp only [verify,Bool.and_eq_true,List.all_eq_true] at ok
  exact ⟨f,hf,panelSound hp (cacheSound hp ok.1) h₁ h₂ (ok.2 f hf)⟩

theorem proposedLarge (ok : verify make panels = true)
    (hp : Smooth p log) {a : K} (hl : 1/500 ≤ a) (hu : a ≤ 1) :
    ∃ f ∈ panels, works f p log a :=
  largeCorrect adjacentData ok hp hl hu

end Cert.Large
