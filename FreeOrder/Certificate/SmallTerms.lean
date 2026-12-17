import FreeOrder.Certificate.FlowBounds

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {t : Four K}
variable {s : State K} {l : Local} {j : Kind} {x : Vars}

def fixed (p : Clock K) (s : State K) (j : Kind) : Data K :=
  let y := s.Y j
  let b := -3/1000-76/1000*y
  let a := 45/1000-191/1000*s.X p
  ⟨(1-y)*a,(1-y)*(-191/1000),-a,(1-y)*b,0,-b-76/1000*(1-y),0,0,
    (75/1000)*y^2,(150/1000)*y,1570/1000,bernstein y⟩

def Qb (p : Clock K) (s : State K) := D p s+3/8*s.w p

def Eb (p : Clock K) (s : State K) (j : Kind) :=
  Qb p s-(994/1000)*s.tariff p j*Tb p s j+(1570/1000)*p.v s.r-bernstein (s.Y j)
    +(fixed p s j).D0 p s j

structure Pair (p : Clock K) (s : State K) (j : Kind) : Prop where
  fst : Eb p s j-bonus (s.w p) (s.Y j) (Qb p s) s.h ≤ 0
  snd : Eb p s j+(fixed p s j).b/s.h -
    (75/1000)*(s.Y j)^2*s.w p*s.rho p j*(2-s.rho p j)/s.h^2 ≤ 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem headEq (p : Clock K) (s : State K) :
    s.head p = 1/(p.a+(1+s.r)*p.v s.r) := by
  unfold State.head H F
  rw [show 1+p.a-(1-(1+s.r)*p.v s.r) = p.a+(1+s.r)*p.v s.r by ring]

theorem signsPair (h : signs p (asPoint p s)) (hj : j.pre = true) : Pair p s j := by
  have hQ : Qb p s = s.r*p.v s.r*((1/(p.a+(1+s.r)*p.v s.r))^2-3/8)+3/8*s.w p := by
    unfold Qb D slope
    change s.r*p.v s.r*(s.head p*s.head p-3/8)+3/8*s.w p = _
    rw [headEq,pow_two]
  have hy : s.Y j = s.W := by simp [State.Y,hj]
  let t := 45/1000-191/1000*s.X p
  let d := -(3/1000)-(76/1000)*s.W
  have hD : (fixed p s j).D0 p s j =
      -(1-s.W)*d+s.w p*(-d-(76/1000)*(1-s.W))
      -6*(p.v s.r*s.W/s.w p)*(1-s.X p)^2*(1-s.W)*(t-(191/1000)*s.X p)
      +s.X p*(1-2*s.W)*t-(150/1000)*s.W*max 0 (s.w p+s.W-1)^2/s.h := by
    simp only [Data.D0,fixed,preFactor,State.g,hj,hy,if_true,t,d,add_comm s.W (s.w p)]
    ring1
  have he : (fixed p s j).b = (1-s.W)*d := by
    simp only [fixed,hy,d];ring1
  dsimp only [signs,asPoint,target] at h
  constructor
  · rw [Eb,hD,hQ,hy,State.tariff,Tb,headEq,hy]
    unfold t d State.X F
    linarith only [h.1]
  · rw [Eb,hD,hQ,he,hy,State.tariff,Tb,headEq,hy,State.rho,State.g,hy,add_comm s.W (s.w p)]
    unfold t d State.X F
    linarith only [h.2]

theorem bernNN {y : K} (hl : 0 ≤ y) (hu : y ≤ 1) : 0 ≤ bernstein y := by
  have h := sub_nonneg.mpr hu
  unfold bernstein
  positivity

theorem bSmall (p : Clock K) (s : State K) (j : Kind) (hl : 0 ≤ s.Y j)
    (hu : s.Y j ≤ 1) : (fixed p s j).b ≤ 0 ∧ -(fixed p s j).b ≤ 79/1000 ∧
    (fixed p s j).by' ≤ 79/1000 := by
  have hn := sub_nonneg.mpr hu
  change (1-s.Y j)*(-3/1000-76/1000*s.Y j) ≤ 0 ∧ _
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hn (by linarith only [hl]),?_⟩
  dsimp only [fixed]
  exact ⟨by linarith only [hu,mul_nonneg hl (add_nonneg
    (by norm_num : (0:K) ≤ 3/1000) (mul_nonneg (by norm_num : (0:K) ≤ 76/1000) hl))],
    by linarith only [hu]⟩

theorem dataAMin (p : Clock K) (s : State K) (j : Kind) (hl : 0 ≤ s.Y j)
    (hu : s.Y j ≤ 1) (hx : 0 ≤ s.X p) (hx' : s.X p ≤ 1) :
    let d := fixed p s j
    (-(337/1000)) ≤ d.a+s.X p*d.ax ∧ s.X p*(d.a+s.Y j*d.ay) ≤ 146/1000 := by
  have h₁ : -(337/1000) ≤ (1-s.Y j)*(45/1000-382/1000*s.X p) := by
    linarith only [hl,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx')]
  have h₂ : |1-2*s.Y j| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
  have h₃ : |45/1000-191/1000*s.X p| ≤ 146/1000 :=
    abs_le.mpr ⟨by linarith only [hx'],by linarith only [hx]⟩
  have h₄ : s.X p*((1-2*s.Y j)*(45/1000-191/1000*s.X p)) ≤ 1*(1*(146/1000)) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_of_nonneg hx,abs_mul]
    exact mul_le_mul hx' (mul_le_mul h₂ h₃ (abs_nonneg _) zero_le_one)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
  dsimp only [fixed]
  exact ⟨by linarith only [h₁],by linarith only [h₄]⟩

end Cert.Large
