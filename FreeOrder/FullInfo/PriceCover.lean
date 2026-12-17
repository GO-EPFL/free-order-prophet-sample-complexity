import FreeOrder.FullInfo.PriceCells

/-! A finite table of affine supports on the marker side and tangent
lines on the logarithmic side suffices for the entire mass interval. -/
open MeasureTheory Set Real Cert Cert.Path Cert.RealBridge
open scoped Classical
noncomputable section
namespace FreeOrder.FullInfo.Direct

def cover : List Cell → ℚ → Bool
  | [],u => decide (u = 1)
  | c::cs,u => decide (u = c.start) && decide c.valid && cover cs c.stop

def bill (a x : ℚ) : List Cell → ℚ
  | [] => 0
  | c::cs => c.costQ a x + bill a x cs

def amount (a x : ℝ) : List Cell → ℝ
  | [] => 0
  | c::cs => c.cost a x + amount a x cs

lemma amount_eq (a x : ℚ) (cs : List Cell) :
    (bill a x cs : ℝ) = amount a x cs := by
  induction cs with
  | nil => simp [bill,amount]
  | cons c cs ih => rw [bill,amount,Rat.cast_add,Cell.cast_cost,ih]

lemma cover_cost (p : Profile) {α x a : ℝ} (hα : Params α) (ha : a ≤ p.a)
    (hx : x ≤ p.μ) {cs : List Cell} {u : ℚ} (h : cover cs u = true) :
    prefixCost p α x 1 - prefixCost p α x u ≤ amount a x cs := by
  induction cs generalizing u with
  | nil =>
    simp only [cover,decide_eq_true_eq] at h
    simp [amount,h]
  | cons c cs ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [h.1.1,amount]
    linarith only [c.integrated h.1.2 p hα ha hx,ih h.2]

lemma cover_chord {cs : List Cell} {u : ℚ} (h : cover cs u = true) (a y z t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    amount a ((1-t)*y+t*z) cs ≤ (1-t)*amount a y cs+t*amount a z cs := by
  induction cs generalizing u with
  | nil => simp [amount]
  | cons c cs ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [amount]
    linarith only [c.chord h.1.2 a y z t ht,ih h.2]

def tangent (n : ℕ) (t y : ℚ) :=
  (∑ i ∈ Finset.range n, t^(i+1) / ((i:ℚ)+1)) +
    (∑ i ∈ Finset.range n, t^i)*(1999/2000*y-t)

lemma cast_tangent (n : ℕ) (t y : ℚ) : (tangent n t y : ℝ) =
    seriesPrice n t + (∑ i ∈ Finset.range n, (t:ℝ)^i)*(1999/2000*y-t) := by
  unfold tangent seriesPrice
  push_cast
  rfl

def endpoint (n : ℕ) (a : ℚ) (cs : List Cell) (t y : ℚ) :=
  (746/1000:ℚ)*y + bill a y cs ≤ tangent n t y
instance (n : ℕ) (a : ℚ) (cs : List Cell) (t y : ℚ) :
    Decidable (endpoint n a cs t y) := by unfold endpoint; infer_instance

lemma endpoint_le {n : ℕ} {a t y : ℚ} {cs : List Cell} (h : endpoint n a cs t y) :
    (746/1000:ℝ)*y + amount a y cs ≤
      seriesPrice n t + (∑ i ∈ Finset.range n, (t:ℝ)^i)*(1999/2000*y-t) := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr h
  rw [cast_tangent,Rat.cast_add,Rat.cast_mul,amount_eq] at hh
  push_cast at hh
  exact hh

theorem price (p : Profile) {α x : ℝ} {a y z t : ℚ} {n : ℕ} {cs : List Cell}
    (hα : Params α) (ha : (a:ℝ) ≤ p.a) (hx : x ∈ Icc 0 p.μ) (hc : cover cs 0 = true)
    (hy : (y:ℝ) ≤ x) (hz : x ≤ (z:ℝ)) (ht : 0 ≤ t) (hyz : y < z)
    (h₁ : endpoint n a cs t y) (h₂ : endpoint n a cs t z) :
    p.K α x ≤ seriesPrice n (1999/2000*x) := by
  have hpos : (y:ℝ) < z := Rat.cast_lt.mpr hyz
  let w := (x-y)/((z:ℝ)-y)
  have hw : w ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hpos.le),
    (div_le_one (sub_pos.mpr hpos)).mpr (sub_le_sub hz le_rfl)⟩
  have he : x = (1-w)*y+w*z := by
    have hh : (z:ℝ) - y ≠ 0 := (sub_pos.mpr hpos).ne'
    unfold w
    field_simp
    ring
  have hleft := cover_cost p hα ha hx.2 hc
  rw [prefixCost,prefixCost,Rat.cast_zero,pieceZero,mul_zero,sub_zero,
    pieceInt _ (right_mem_Icc.mpr zero_le_one)] at hleft
  have hs : Cert.Path.γ α ≤ 746/1000 :=
    (div_le_iff₀ (add_pos zero_lt_one hα.pos)).mpr (by linarith only [hα.lo])
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hs hx.1) hleft) ?_
  have hch := cover_chord hc a y z w hw
  rw [← he] at hch
  have ht' : 0 ≤ (t:ℝ) := by exact_mod_cast ht
  have hh : 1999/2000*x = (1-w)*(1999/2000*y)+w*(1999/2000*z) := by
    rw [he]; ring
  refine le_trans ?_ (series_chord n (by have := hx.1; positivity) ht' hh)
  linarith only [hch,he,mul_le_mul_of_nonneg_left (endpoint_le h₁) (sub_nonneg.mpr hw.2),
    mul_le_mul_of_nonneg_left (endpoint_le h₂) hw.1]

end FreeOrder.FullInfo.Direct
end
