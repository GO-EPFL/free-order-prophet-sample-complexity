import FreeOrder.FullInfo.PriceSegment

/-! Rational cells covering the cost integral. The numerator of a
support line may use either moment separately or both together. -/
noncomputable section
open MeasureTheory Set Real Cert Cert.Path Cert.RealBridge
namespace FreeOrder.FullInfo.Direct

lemma step_discount :
    (7788:ℝ)/10000 ≤ v (1/4) ∧ v (1/4) ≤ 7789/10000 := by
  have he : v (1/4) = v (1/64)^16 := by
    have h := vSquare (1/64)
    have h₁ := vSquare (2*(1/64))
    have h₂ := vSquare (2*(2*(1/64)))
    have h₃ := vSquare (2*(2*(2*(1/64))))
    rw [h₂,h₁,h] at h₃
    rw [show (1:ℝ)/4 = 2*(2*(2*(2*(1/64)))) by ring,h₃]
    ring
  rw [he]
  constructor
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
      (vCubic (show (0:ℝ) ≤ 1/64 by norm_num)) 16)
  · exact (pow_le_pow_left₀ (vp _).le (vUpper (show (0:ℝ) ≤ 1/64 by norm_num)) 16).trans (by norm_num)

lemma step_pow (n : ℕ) :
    ((7788:ℝ)/10000)^n ≤ v (n/4) ∧ v (n/4) ≤ ((7789:ℝ)/10000)^n := by
  have he : v (n/4) = v (1/4)^n := by
    induction n with
    | zero => simp [v0]
    | succ n ih =>
      rw [Nat.cast_succ,add_div,vpAdd,ih,pow_succ]
  rw [he]
  exact ⟨pow_le_pow_left₀ (by norm_num) step_discount.1 _,
    pow_le_pow_left₀ (vp _).le step_discount.2 _⟩

structure Cell where
  n : ℕ
  start : ℚ
  stop : ℚ
  y : ℚ
  A : ℚ
  B : ℚ
  h : ℚ
  useLine : Bool

namespace Cell

def valid (c : Cell) : Prop :=
  0 ≤ c.start ∧ c.start ≤ c.stop ∧ c.stop ≤ 1 ∧ 0 ≤ c.h ∧
  (c.stop-c.start)/((1341/1000-c.start)*(1341/1000-c.stop)) - 3/8*(c.stop-c.start) ≤ c.h ∧
  (if c.useLine then
    0 ≤ c.A ∧ 0 ≤ c.B ∧ (1-c.A)^2 ≤ 8*c.B*(7788/10000)^c.n ∧
    1-(1+c.n/4)*(7788/10000)^c.n ≤ c.start ∧ c.y ≤ 1-(1+c.n/4)*(7789/10000)^c.n
   else True)
instance (c : Cell) : Decidable c.valid := by unfold valid; infer_instance

def line (c : Cell) (a x : ℝ) := if c.useLine then c.y-c.A*(1-x)-c.B*(1-a) else 0

def cost (c : Cell) (a x : ℝ) :=
  c.h * max 0 (x-c.line a x) + ((c.stop:ℝ)-c.start)*(3/8)*max 0 (x-a*c.start)

def costQ (c : Cell) (a x : ℚ) :=
  c.h * max 0 (x-(if c.useLine then c.y-c.A*(1-x)-c.B*(1-a) else 0)) +
    (c.stop-c.start)*(3/8)*max 0 (x-a*c.start)

lemma cast_cost (c : Cell) (a x : ℚ) : (c.costQ a x : ℝ) = c.cost a x := by
  unfold costQ cost line
  split <;> push_cast <;> rfl

variable (c : Cell) (hc : c.valid) (p : Profile) {α x a : ℝ}

include hc in
lemma line_le (ha : a ≤ p.a) (hx : x ≤ p.μ) :
    ∀ t ∈ Icc (c.start:ℝ) c.stop, c.line a x ≤ p.a*p.Wbar t := by
  obtain ⟨h0,_,h1,_,_,hv⟩ := hc
  have h₀ : 0 ≤ (c.start:ℝ) := by exact_mod_cast h0
  have h₁ : (c.stop:ℝ) ≤ 1 := by exact_mod_cast h1
  intro t ht
  unfold line
  split
  · rename_i hs
    rw [if_pos hs] at hv
    obtain ⟨hA,hB,hv,hu,hy⟩ := hv
    have hb : 0 ≤ (c.B:ℝ) := by exact_mod_cast hB
    have hr : 0 ≤ (c.n:ℝ)/4 := by positivity
    have hv' := (Rat.cast_le (K:=ℝ)).mpr hv
    have hu' := (Rat.cast_le (K:=ℝ)).mpr hu
    have hy' := (Rat.cast_le (K:=ℝ)).mpr hy
    push_cast at hv' hu' hy'
    obtain ⟨hs₁,hs₂⟩ := step_pow c.n
    have hF : F₀ (c.n/4) ≤ c.start := by
      unfold F₀
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hs₁ (by positivity : (0:ℝ) ≤ 1+c.n/4)) _).trans hu'
    have hF' : (c.y:ℝ) ≤ F₀ (c.n/4) := hy'.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hs₂ (by positivity : (0:ℝ) ≤ 1+c.n/4)) _)
    exact (le_max_right _ _).trans (lower p hr (by exact_mod_cast hA) hb
      (hv'.trans (mul_le_mul_of_nonneg_left hs₁ (by positivity))) ha hx hF'
      ⟨hF.trans ht.1,ht.2.trans h₁⟩)
  have hh := mul_le_mul_of_nonneg_left
    (p.barHigh (r:=0) le_rfl (u:=t) ⟨f0.trans_le (h₀.trans ht.1),ht.2.trans h₁⟩) p.ap.le
  rwa [p.aW,p.G0] at hh

include hc in
lemma integrated (hα : Params α) (ha : a ≤ p.a) (hx : x ≤ p.μ) :
    prefixCost p α x c.stop - prefixCost p α x c.start ≤ c.cost a x := by
  have h := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.2.2.1
  push_cast at h
  exact piece_step p hα (by exact_mod_cast hc.1) (by exact_mod_cast hc.2.1)
    (by exact_mod_cast hc.2.2.1) (c.line_le hc p ha hx) ha h

lemma convex_part {t x y : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    max 0 ((1-t)*x+t*y) ≤ (1-t)*max 0 x+t*max 0 y :=
  max_le (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (le_max_left _ _))
    (mul_nonneg ht.1 (le_max_left _ _))) (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1))

include hc in
lemma chord (a y z t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    c.cost a ((1-t)*y+t*z) ≤ (1-t)*c.cost a y+t*c.cost a z := by
  have hh : 0 ≤ (c.h:ℝ) := by exact_mod_cast hc.2.2.2.1
  have hu : 0 ≤ ((c.stop:ℝ)-c.start)*(3/8) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hc.2.1)) (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left (convex_part (x:=y-c.line a y) (y:=z-c.line a z) ht) hh
  have h₂ := mul_le_mul_of_nonneg_left (convex_part (x:=y-a*c.start) (y:=z-a*c.start) ht) hu
  rw [show (1-t)*(y-c.line a y)+t*(z-c.line a z) =
      (1-t)*y+t*z-c.line a ((1-t)*y+t*z) by unfold line; split <;> ring] at h₁
  rw [show (1-t)*(y-a*c.start)+t*(z-a*c.start)=(1-t)*y+t*z-a*c.start by ring] at h₂
  unfold cost
  linarith only [h₁,h₂]

end Cell
end FreeOrder.FullInfo.Direct
end
