import FreeOrder.Upper.RowIncome

/-! Comparing the row income with its limiting integrand. Keep the
action loss separate, since its time integral has a sharper order than
its pointwise bound. -/
noncomputable section
open MeasureTheory Set
namespace FreeOrder.Upper.Main
variable {u q c d ρ r h L H W A B m ε e t v x y : ℝ}

/-- The perturbed coefficient after subtracting the continuation cost.
A cap contribution can be dropped since the exact excess is nonnegative. -/
lemma row_on_prefix (hu : u ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hρ : ρ ∈ Icc (0:ℝ) 2) (hc : 0 ≤ c)
    (hq : q = u*(1-c-d)) (hh : h ∈ Icc 0 m) (hL : 0 ≤ L)
    (hpay : x-y*v = (1-r)*ρ*(h-L))
    (ha : |ρ-1+d-r-A| ≤ e) (hb : |r*(ρ-1)| ≤ t)
    (hw : |u*h-W| ≤ ε) (hA : |A| ≤ B) :
    W*A - ((e+t)*m+B*ε) - 2*L ≤ u*(x-y*v)-q*h := by
  have h0 := hh.1.trans hh.2
  have hem : 0 ≤ e+t := add_nonneg ((abs_nonneg _).trans ha) ((abs_nonneg _).trans hb)
  have hd : -(e+t) ≤ (1-r)*ρ-(1-c-d)-A := by
    linarith only [hc,(abs_le.mp ha).1,(abs_le.mp hb).2]
  have hmul : 0 ≤ u*h := mul_nonneg hu.1 hh.1
  have hm : u*h ≤ m := (mul_le_of_le_one_left hh.1 hu.2).trans hh.2
  have h1 := mul_le_mul_of_nonneg_left hd hmul
  have h2 := mul_le_mul_of_nonneg_left hm hem
  have h3 : |(u*h-W)*A| ≤ ε*B := by
    rw [abs_mul]
    exact mul_le_mul hw hA (abs_nonneg _) ((abs_nonneg _).trans hw)
  have h4 : u*((1-r)*ρ) ≤ 2 :=
    (mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hr.2) hρ.1) hu.2).trans
      ((mul_le_of_le_one_left hρ.1 (sub_le_self _ hr.1)).trans hρ.2)
  rw [hpay,hq]
  linarith only [h1,h2,(abs_le.mp h3).1,mul_le_mul_of_nonneg_right h4 hL]

/-- Outside the tilted prefix the entire possible negative drift comes
from the reserve and the action error. -/
lemma row_off_prefix (hu : u ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hq : q ≤ u) (hh : h ∈ Icc 0 m) (hL : 0 ≤ L)
    (hpay : x-y*v = (1-r)*(h-L)) :
    -(r*m) - 2*L ≤ u*(x-y*v) - q*h := by
  have h1 := mul_le_mul_of_nonneg_right hq hh.1
  have h2 := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hh.1 hu.2).trans hh.2) hr.1
  have h3 : u*(1-r) ≤ 1 := mul_le_one₀ hu.2 (sub_nonneg.mpr hr.2) (sub_le_self _ hr.1)
  rw [hpay]
  linarith only [hL,h1,h2,mul_le_mul_of_nonneg_right h3 hL]

/-- A direct transfer from the two pointwise comparisons to one row
over reversed time. The endpoint at η need not be assigned twice. -/
theorem integrate_row {R L G : ℝ → ℝ} {η E F : ℝ} (hη : η ∈ Icc (0:ℝ) 1)
    (hE : 0 ≤ E)
    (hR : IntegrableOn R (Icc 0 1)) (hL : IntegrableOn L (Icc 0 1))
    (hG : IntegrableOn G (Icc η 1))
    (hfirst : ∀ t ∈ Icc η 1, G t - E - 2*L t ≤ R t)
    (hlast : ∀ t ∈ Ico 0 η, -F - 2*L t ≤ R t) :
    (∫ t in Icc η 1, G t) - (E + η*F) - 2*(∫ t in Icc (0:ℝ) 1, L t) ≤
      ∫ t in Icc (0:ℝ) 1, R t := by
  let f := fun t => R t + 2*L t
  have hi : IntegrableOn f (Icc 0 1) := hR.add (hL.const_mul _)
  have h1 : Icc η 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hη.1 le_rfl
  have h2 : Ico 0 η ⊆ Icc (0:ℝ) 1 := fun _ ht => ⟨ht.1,ht.2.le.trans hη.2⟩
  have ha := setIntegral_mono_on (hG.sub' (integrable_const E)) (hi.mono_set h1) measurableSet_Icc
    (fun t ht => by dsimp only [f]; linarith only [hfirst t ht])
  have hb := setIntegral_mono_on (integrable_const (-F)) (hi.mono_set h2) measurableSet_Ico
    (fun t ht => by dsimp only [f]; linarith only [hlast t ht])
  rw [integral_sub hG (integrable_const _),setIntegral_const,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hη.2),smul_eq_mul] at ha
  rw [setIntegral_const,Real.volume_real_Ico,sub_zero,max_eq_left hη.1,smul_eq_mul] at hb
  have he := setIntegral_union (show Disjoint (Ico 0 η) (Icc η 1) from
    Set.disjoint_left.mpr (fun _ hx hy => hx.2.not_ge hy.1)) measurableSet_Icc
    (hi.mono_set h2) (hi.mono_set h1)
  rw [Ico_union_Icc_eq_Icc hη.1 hη.2] at he
  have hf : (∫ t in Icc (0:ℝ) 1, f t) = (∫ t in Icc (0:ℝ) 1, R t) +
      2*(∫ t in Icc (0:ℝ) 1, L t) := by
    rw [← integral_const_mul,← integral_add hR (hL.const_mul _)]
  linarith only [ha,hb,he,hf,mul_nonneg hη.1 hE]
end FreeOrder.Upper.Main
end
