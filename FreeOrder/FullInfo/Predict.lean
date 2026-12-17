import FreeOrder.Certificate.SmallSearch

/-!
# One-sided bounds on the binary proposal

If every mesh point at or above a witness passes a given test, the
proposed endpoint also passes the test and is no larger than the
witness. Nothing is assumed below the witness.
-/

namespace FreeOrder.FullInfo.Predict
open Cert Cert.B

def mesh : Int := 1073741824

def Good (f : Int → Bool) (k : Int) : Prop :=
  ∀ j : Int, k ≤ j → f (j*mesh) = true

theorem proposal {f : Int → Bool} {k : Int} (all : Good f k) (n : Nat)
    (l : Int) (hl : l < k) (hu : f ((l+2^n)*mesh) = true) :
    let v := propose f (l*mesh) ((l+2^n)*mesh) n
    f v = true ∧ v ≤ k*mesh := by
  induction n generalizing l with
  | zero =>
    rw [propose]
    exact ⟨hu,Int.mul_le_mul_of_nonneg_right (by rw [Int.pow_zero];omega) (by decide +kernel)⟩
  | succ n ih =>
    have h1 : l+2^(n+1) = (l+2^n)+2^n := by
      rw [Int.pow_succ]; omega
    have h2 : (l*mesh+(l+2^(n+1))*mesh)/2 = (l+2^n)*mesh := by
      rw [h1]
      unfold mesh
      omega
    rw [propose]
    dsimp only
    rw [h2]
    split
    · rename_i h
      exact ih l hl h
    · rename_i h
      have hl' : l+2^n < k := Int.lt_of_not_ge (fun hh => h (all _ hh))
      rw [h1] at hu ⊢
      exact ih _ hl' hu

theorem proposed_upper {f : Int → Bool} {k : Int} (hk : 0 < k) (hs : k ≤ 32768)
    (hg : Good f k) :
    let v := propose f 0 (32*unit) 15
    f v = true ∧ v ≤ k*mesh := by
  exact proposal hg 15 0 hk (hg _ hs)

theorem product_point {x : B} (m : Int) (hm : 0 ≤ m) (hx : x.lo ≤ x.hi) :
    (x * pt m).lo = x.lo*m / unit := by
  change min (min (x.lo*m) (x.lo*m)) (min (x.hi*m) (x.hi*m)) / unit = _
  rw [Int.min_self, Int.min_self, Int.min_eq_left (Int.mul_le_mul_of_nonneg_right hx hm)]

theorem good_linear {x : B} {u k : Int} (hk : 0 < k) (hx : 0 ≤ x.lo) (ho : x.lo ≤ x.hi)
    (hl : u ≤ x.lo*(k*mesh)/unit) {j : Int} (hj : k ≤ j) :
    u ≤ (x*pt (j*mesh)).lo := by
  rw [product_point _ (Int.mul_nonneg (by omega) (by decide +kernel)) ho]
  exact Int.le_trans hl (Int.ediv_le_ediv (by decide +kernel)
    (Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hj (by decide +kernel)) hx))

theorem good_of_linear {b : Band} {v w Y : B} {k : Int} (hk : 0 < k)
    (hl : (b.last < stop ∧ knot b.last ≤ k*mesh) ∨
          (0 ≤ v.lo ∧ v.lo ≤ v.hi ∧ (eps*w).hi ≤ v.lo*(k*mesh)/unit) ∨
          (0 ≤ w.lo ∧ w.lo ≤ w.hi ∧ (C 2*Y).hi ≤ w.lo*(k*mesh)/unit)) :
    Good (htest b v w Y) k := by
  intro j hj
  simp only [htest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨Int.mul_pos (by omega) (by decide +kernel),?_⟩
  rcases hl with h|h|h
  · exact .inl (.inl (.inl ⟨h.1,Int.le_trans h.2
      (Int.mul_le_mul_of_nonneg_right hj (by decide +kernel))⟩))
  · exact .inl (.inl (.inr (good_linear hk h.1 h.2.1 h.2.2 hj)))
  · exact .inl (.inr (good_linear hk h.1 h.2.1 h.2.2 hj))


def smallSq (j : Int) := (j*mesh)*(j*mesh)/unit
def factor (j : Int) := unit + (j*mesh)*d3.lo/unit + smallSq j*d12.lo/unit
def poly (j : Int) := pt (j*mesh)*pt (j*mesh)*
  (C 1+pt (j*mesh)*d3+pt (j*mesh)*pt (j*mesh)*d12)

theorem lower_of_product {x y : B} {a b : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a ≤ x.lo) (hx' : a ≤ x.hi)
    (hy : b ≤ y.lo) (hy' : b ≤ y.hi) :
    a*b/unit ≤ (x*y).lo ∧ a*b/unit ≤ (x*y).hi := by
  have hu : 0 < unit := by decide +kernel
  have ht := Int.mul_le_mul hx hy hb (Int.le_trans ha hx)
  have hl : a*b ≤ min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi)) :=
    Int.le_min.mpr ⟨Int.le_min.mpr ⟨ht, Int.mul_le_mul hx hy' hb (Int.le_trans ha hx)⟩,
      Int.le_min.mpr ⟨Int.mul_le_mul hx' hy hb (Int.le_trans ha hx'),
        Int.mul_le_mul hx' hy' hb (Int.le_trans ha hx')⟩⟩
  let z := max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))
  have hz : a*b ≤ z := Int.le_trans ht (Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _))
  refine ⟨Int.ediv_le_ediv hu hl,?_⟩
  change a*b/unit ≤ -(-z/unit)
  have h := Int.ediv_mul_le (a*b) (by omega : unit ≠ 0)
  have t := Int.ediv_mul_le (-z) (by omega : unit ≠ 0)
  unfold unit at *
  omega

theorem sq_shape (j : Int) : smallSq j = j*j*1048576 := by
  have hh : j*mesh*(j*mesh) = j*j*1048576*unit := by
    rw [Int.mul_assoc,Int.mul_left_comm mesh,← Int.mul_assoc j j,Int.mul_assoc (j*j)]
    rfl
  exact Int.ediv_eq_of_eq_mul_left (by decide +kernel : unit ≠ 0) hh

theorem factor_mono {k j : Int} (hk : 0 < k) (hk' : k ≤ j) :
    0 ≤ factor k ∧ factor k ≤ factor j := by
  have hu : 0 < unit := by decide +kernel
  have h3 : 0 ≤ d3.lo := by decide +kernel
  have h12 : 0 ≤ d12.lo := by decide +kernel
  have hm : 0 ≤ mesh := by decide +kernel
  have h1 := Int.mul_nonneg (Int.le_of_lt hk) hm
  have h2 : 0 ≤ smallSq k := Int.ediv_nonneg (Int.mul_nonneg h1 h1) (Int.le_of_lt hu)
  have hp := Int.ediv_nonneg (Int.mul_nonneg h1 h3) (Int.le_of_lt hu)
  have hq := Int.ediv_nonneg (Int.mul_nonneg h2 h12) (Int.le_of_lt hu)
  have hm' := Int.mul_le_mul_of_nonneg_right hk' hm
  have hs : smallSq k ≤ smallSq j :=
    Int.ediv_le_ediv hu (Int.mul_le_mul hm' hm' h1 (Int.le_trans h1 hm'))
  unfold factor
  exact ⟨by omega,Int.add_le_add
    (Int.add_le_add (Int.le_refl _) (Int.ediv_le_ediv hu (Int.mul_le_mul_of_nonneg_right hm' h3)))
    (Int.ediv_le_ediv hu (Int.mul_le_mul_of_nonneg_right hs h12))⟩

theorem poly_lower {k j g : Int} (hk : 0 < k) (hk' : k ≤ j)
    (hg : g*1048576 ≤ k*factor k) : j*g ≤ (poly j).lo ∧ j*g ≤ (poly j).hi := by
  have hu : 0 < unit := by decide +kernel
  let t := pt (j*mesh)
  have hj : 0 < j := by omega
  have hm := Int.mul_nonneg (Int.le_of_lt hj) (by decide +kernel : 0 ≤ mesh)
  have hsq := lower_of_product (x:=t) (y:=t) hm hm (Int.le_refl _) (Int.le_refl _)
      (Int.le_refl _) (Int.le_refl _)
  have hsq0 : 0 ≤ smallSq j := Int.ediv_nonneg (Int.mul_nonneg hm hm) (Int.le_of_lt hu)
  have h3 := lower_of_product (x:=t) (y:=d3) hm (by decide +kernel : 0 ≤ d3.lo)
     (Int.le_refl _) (Int.le_refl _) (Int.le_refl _) (by decide +kernel)
  have h12 := lower_of_product (x:=t*t) (y:=d12) hsq0 (by decide +kernel : 0 ≤ d12.lo)
     hsq.1 hsq.2 (Int.le_refl _) (by decide +kernel)
  have hf := factor_mono hk hk'
  have h := lower_of_product (x:=t*t) (y:=C 1+t*d3+t*t*d12)
    hsq0 (Int.le_trans hf.1 hf.2) hsq.1 hsq.2
    (Int.add_le_add (Int.add_le_add (Int.le_refl unit) h3.1) h12.1)
    (Int.add_le_add (Int.add_le_add (Int.le_refl unit) h3.2) h12.2)
  have he : j*g ≤ smallSq j*factor j/unit := by
    apply (Int.le_ediv_iff_mul_le hu).mpr
    have h1 := Int.le_trans hg (Int.mul_le_mul hk' hf.2 hf.1 (Int.le_of_lt hj))
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hj)
    have h3' := Int.mul_le_mul_of_nonneg_right h2 (by decide : (0:Int) ≤ 1048576)
    rw [sq_shape]
    rw [← Int.mul_assoc j j,← Int.mul_assoc j g, Int.mul_assoc (j*g),
        Int.mul_right_comm (j*j) (factor j)] at h3'
    exact h3'
  exact ⟨Int.le_trans he h.1, Int.le_trans he h.2⟩

end FreeOrder.FullInfo.Predict

namespace FreeOrder.FullInfo.Predict
open Cert Cert.B

theorem mul_scaled {a b c j m : Int} (hj : 0 < j) (hb : j*b ≤ c)
    (ha : 0 ≤ a) (hm : m*unit ≤ a*b) :
    j*m*unit ≤ a*c := by
  rw [Int.mul_assoc]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hm (Int.le_of_lt hj))
    (by rw [Int.mul_left_comm]; exact Int.mul_le_mul_of_nonneg_left hb ha)

theorem poly_lower_sub {k j g t : Int} {v : B}
    (hk : 0 < k) (hk' : k ≤ j) (hg : g*1048576 ≤ k*factor k)
    (ht : 0 ≤ t) (hv : v.lo ≤ k*t) (hv' : v.hi ≤ k*t) :
    j*(g-t) ≤ (poly j-v).lo ∧ j*(g-t) ≤ (poly j-v).hi := by
  have h := poly_lower hk hk' hg
  rw [Int.mul_sub]
  have hu := Int.mul_le_mul_of_nonneg_right hk' ht
  exact ⟨Int.sub_le_sub h.1 (Int.le_trans hv' hu), Int.sub_le_sub h.2 (Int.le_trans hv hu)⟩

theorem good_of_poly {b : Band} {v w Y : B} {k g t a m : Int} (hk : 0 < k)
    (hg : g*1048576 ≤ k*factor k) (ht : 0 ≤ t) (hv : v.lo ≤ k*t) (hv' : v.hi ≤ k*t)
    (hw : 0 ≤ w.lo) (hw' : 0 ≤ w.hi)
    (h₁ : a*unit ≤ (rhs v w Y).lo*mesh) (h₂ : a*unit ≤ (rhs v w Y).hi*mesh)
    (h₃ : m*unit ≤ w.lo*(g-t)) (h₄ : m*unit ≤ w.hi*(g-t)) (h₅ : 0 < a+m) :
    Good (htest b v w Y) k := by
  intro j hj
  have jp : 0 < j := by omega
  have hu : 0 < unit := by decide +kernel
  have ha : j*a ≤ (rhs v w Y*pt (j*mesh)).lo := by
    apply (Int.le_ediv_iff_mul_le hu).mpr
    rw [Int.mul_assoc]
    have hleft := Int.mul_le_mul_of_nonneg_left h₁ (Int.le_of_lt jp)
    have hright := Int.mul_le_mul_of_nonneg_left h₂ (Int.le_of_lt jp)
    rw [Int.mul_left_comm j (rhs v w Y).lo] at hleft
    rw [Int.mul_left_comm j (rhs v w Y).hi] at hright
    exact Int.le_min.mpr ⟨Int.le_min.mpr ⟨hleft,hleft⟩, Int.le_min.mpr ⟨hright,hright⟩⟩
  have hm : j*m ≤ (w*(poly j-v)).lo := by
    obtain ⟨hl,hr⟩ := poly_lower_sub hk hj hg ht hv hv'
    apply (Int.le_ediv_iff_mul_le hu).mpr
    exact Int.le_min.mpr ⟨Int.le_min.mpr ⟨mul_scaled jp hl hw h₃,mul_scaled jp hr hw h₃⟩,
      Int.le_min.mpr ⟨mul_scaled jp hl hw' h₄,mul_scaled jp hr hw' h₄⟩⟩
  have ep := Int.mul_pos jp h₅
  rw [Int.mul_add] at ep
  simp only [htest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨Int.mul_pos jp (by decide +kernel),.inr (Int.lt_of_lt_of_le ep (Int.add_le_add ha hm))⟩

/-- A scalar certificate tests just one mesh index. The three linear tests
and the quartic lower bound each imply the needed suffix property. -/
def verifyIndex (b : Band) (v w Y : B) (k : Int) : Bool :=
  let g := k*factor k/1048576
  let t := -((-v.hi)/k)
  let a := (rhs v w Y).lo*mesh/unit
  let m := min (w.lo*(g-t)) (w.hi*(g-t)) / unit
  0 < k && k ≤ 32768 &&
    ((b.last < stop && knot b.last ≤ k*mesh) ||
     (0 ≤ v.lo && v.lo ≤ v.hi && (eps*w).hi ≤ v.lo*(k*mesh)/unit) ||
     (0 ≤ w.lo && w.lo ≤ w.hi && (C 2*Y).hi ≤ w.lo*(k*mesh)/unit) ||
     (0 ≤ t && v.lo ≤ k*t && v.hi ≤ k*t && 0 ≤ w.lo && 0 ≤ w.hi &&
      (rhs v w Y).lo ≤ (rhs v w Y).hi && 0 < a + m))

theorem verifyIndex_sound {b : Band} {v w Y : B} {k : Int}
    (h : verifyIndex b v w Y k = true) :
    let f := htest b v w Y
    let p := propose f 0 (32*unit) 15
    f p = true ∧ p ≤ k*mesh := by
  simp only [verifyIndex,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hk,hk'⟩,h⟩ := h
  apply proposed_upper hk hk'
  rcases h with ((h|h)|h)|⟨⟨⟨⟨⟨⟨ht,hv⟩,hv'⟩,hw⟩,hw'⟩,hr⟩,hp⟩
  · exact good_of_linear hk (.inl h)
  · exact good_of_linear hk (.inr (.inl ⟨h.1.1,h.1.2,h.2⟩))
  · exact good_of_linear hk (.inr (.inr ⟨h.1.1,h.1.2,h.2⟩))
  have hn : unit ≠ 0 := by decide +kernel
  have hm := Int.ediv_mul_le ((rhs v w Y).lo*mesh) hn
  exact good_of_poly hk (Int.ediv_mul_le _ (by decide : (1048576:Int) ≠ 0)) ht hv hv' hw hw'
    hm (Int.le_trans hm (Int.mul_le_mul_of_nonneg_right hr (by decide +kernel)))
    (Int.le_trans (Int.ediv_mul_le _ hn) (Int.min_le_left _ _))
    (Int.le_trans (Int.ediv_mul_le _ hn) (Int.min_le_right _ _)) hp

end FreeOrder.FullInfo.Predict
