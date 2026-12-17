import FreeOrder.Certificate.LoadTerms

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

def xy : Horner → Bool
  | .num _ => true
  | .arm i a b => (i == .x || i == .y) && xy a && xy b

theorem arityCheck : panels.all (fun f => xy f.a) = true := by decide

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem aritySound (f : Horner) (v : Four K) (h : xy f = true) :
    f.partialD v .h = 0 ∧ f.partialD v .l = 0 := by
  induction f with
  | num n => exact ⟨rfl,rfl⟩
  | arm i a b ha hb =>
    simp only [xy,Bool.and_eq_true] at h
    obtain ⟨ha₀,ha₁⟩ := ha h.1.2
    obtain ⟨hb₀,hb₁⟩ := hb h.2
    cases i <;> simp [Horner.partialD,ha₀,ha₁,hb₀,hb₁] at h ⊢

def panelData (f : Panel) (p : Clock K) (s : State K) (j : Kind) : Data K :=
  let u := Panel.center (s.X p) (s.Y j) s.U (s.L p)
  ⟨f.a.value u,f.a.partialD u .x,f.a.partialD u .y,
    f.b.value u,f.b.partialD u .x,f.b.partialD u .y,
    f.b.partialD u .h,f.b.partialD u .l,f.pen (s.Y j),f.penD (s.Y j),
    val f.η,f.charge (s.Y j-1/2)⟩

variable {f : Panel} {σ J : K}

theorem storeMatches (f : Panel) (j : Kind) (hr : Rank p s) :
    let d := panelData f p s j
    (store f p s j).1 = d.D0 p s j - preFactor j*d.S ∧
    (store f p s j).2 = d.D1 p s j := by
  have h₀ : s.g p j*s.rho p j*(p.v s.r/s.a) = (s.g p j)^2/s.h := by
    rw [← hr.ratio]
    unfold State.rho
    have hw := hr.wp
    have hh := hr.hp
    field_simp
  dsimp only [store,Panel.gradient,Data.D0,Data.D1,panelData,preFactor]
  rw [hr.ratio,hr.e]
  split
  · constructor
    · linear_combination - f.penD (s.Y j) * h₀
    · ring
  · rename_i hm
    have h₁ : s.rho p j = 1 := by
      rw [State.rho,hr.post (by simpa using hm),div_self hr.wp.ne']
    simp only [h₁]
    constructor <;> ring

theorem Bounds.pointwise (hr : Rank p s) (hb : Bounds f p log s j σ J) :
    Pointwise (panelData f p s j) p log s j σ J := by
  let d := panelData f p s j
  obtain ⟨h₀,h₁⟩ := storeMatches f j hr
  have he : zeroBase f p s j = d.D0 p s j - preFactor j*d.S + d.η*p.v s.r-loss p s j := by
    unfold zeroBase
    rw [h₀]
    rfl
  have ha := hb.no
  have hy := hb.yes
  rw [he] at ha hy
  rw [h₁,← hr.save] at hy
  constructor
  · unfold firstRate
    change _+d.η*p.v s.r+d.D0 p s j-preFactor j*d.S ≤ 0
    linarith only [ha]
  · unfold secondRate
    change s.h*(_+d.η*p.v s.r+d.D0 p s j-preFactor j*d.S)+d.D1 p s j ≤ 0
    change _+d.D1 p s j+_ ≤ _ at hy
    linarith only [hy]

/-- One polynomial choice for the entire profile of each given weight.
    The arity property justifies the two-variable chain rule in Data.prime. -/
theorem uniformLarge (ok : verify make panels = true) (hp : Smooth p log) {a : K}
    (hl : 1/500 ≤ a) (hu : a ≤ 1) :
    ∃ f ∈ panels, f.Good K ∧ (∀ v : Four K, f.a.partialD v .h = 0 ∧ f.a.partialD v .l = 0) ∧
    ∀ (s : State K) (j : Kind) (σ J z : K), s.a = a → Admissible p s →
      Mode j s → Alive p j s σ → Saving p s J → 0 ≤ z → z ≤ 1 →
        flow p log s j σ J z ≤ (panelData f p s j).bound p s j z := by
  obtain ⟨f,hf,hg,_,_,hw⟩ := proposedLarge ok hp hl hu
  refine ⟨f,hf,hg,fun v => aritySound f.a v (List.all_eq_true.mp arityCheck f hf),?_⟩
  intro s j σ J z he hs hm ha hj hz hz'
  exact ((hw s j σ J he hs hm ha hj).pointwise (hs.rank hp)).all (hs.rank hp) hz hz'

end Cert.Large
