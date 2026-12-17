import FreeOrder.FullInfo.Predict
import FreeOrder.FullInfo.Sparse
/-! Terminal checks for the small-weight subdivision. A single witness
bounds the binary proposal from above. This suffices to bound both
residues, since every use of the reciprocal has a favorable sign. -/
namespace FreeOrder.FullInfo.Leaf
open Cert Cert.B Predict Sparse

def Floor (x : B) (a : Int) := 0 ≤ a ∧ a ≤ x.lo ∧ a ≤ x.hi

theorem floor_mul {x y : B} {a b : Int} (hx : Floor x a) (hy : Floor y b) :
    Floor (x*y) (a*b/unit) := by
  exact ⟨Int.ediv_nonneg (Int.mul_nonneg hx.1 hy.1) (by decide +kernel),
    lower_of_product hx.1 hy.1 hx.2.1 hx.2.2 hy.2.1 hy.2.2⟩

theorem floor_max {x y : B} {a b : Int} (hx : Floor x a) (hy : Floor y b) :
    Floor (supB x y) (max a b) := by
  unfold Floor supB
  dsimp only
  unfold Floor at hx hy
  omega

theorem hi_neg {x y : B} {a : Int} (hx : x.lo ≤ 0 ∧ x.hi ≤ 0) (hy : Floor y a) :
    (x*y).hi ≤ -(-(max x.lo x.hi*a)/unit) := by
  let z := max x.lo x.hi
  have h (r t : Int) (hr : r ≤ z) (ht : a ≤ t) : r*t ≤ z*a :=
    Int.le_trans (Int.mul_le_mul_of_nonpos_left (Int.le_trans hr (Int.max_le.mpr hx)) ht)
      (Int.mul_le_mul_of_nonneg_right hr hy.1)
  exact Int.neg_le_neg (Int.ediv_le_ediv (by decide +kernel) (Int.neg_le_neg
    (Int.max_le.mpr ⟨Int.max_le.mpr ⟨h _ _ (Int.le_max_left _ _) hy.2.1,
       h _ _ (Int.le_max_left _ _) hy.2.2⟩,
      Int.max_le.mpr ⟨h _ _ (Int.le_max_right _ _) hy.2.1,
       h _ _ (Int.le_max_right _ _) hy.2.2⟩⟩)))

def boundZ (b : Band) (v w Y : B) (k : Int) : Int :=
  if verifyIndex b v w Y k then unit*unit/(k*mesh) else 0

def boundR (b : Band) (v w Y Q : B) (k : Int) : Int :=
  if verifyIndex b v w Y k then
    (half*Q - mil 80*pt (k*mesh) - mil 9*w - mil 6*Y).pos.lo
  else 0

theorem floor_flip {m n : Int} (hm : 0 < m) (hle : m ≤ n) :
    Floor (pt m).flip (unit*unit/n) := by
  have hn := Int.lt_of_lt_of_le hm hle
  have hp : 0 ≤ unit*unit := by decide +kernel
  have hq := Int.ediv_nonneg hp (Int.le_of_lt hn)
  have hd := Int.ediv_mul_le (unit*unit) (Int.ne_of_gt hn)
  have hu := Int.ediv_mul_le (-(unit*unit)) (Int.ne_of_gt hm)
  have ht := Int.le_trans (Int.mul_le_mul_of_nonneg_left hle hq) hd
  refine ⟨hq,(Int.le_ediv_iff_mul_le hm).mpr ht,?_⟩
  change unit*unit/n ≤ -(-(unit*unit)/m)
  apply Int.le_of_mul_le_mul_right _ hm
  rw [Int.neg_mul]
  omega

theorem proposal_floor (b : Band) (v w Y Q : B) (k : Int) :
    Floor (bounds b v w Y Q).1 (boundZ b v w Y k) ∧
      boundR b v w Y Q k ≤ (bounds b v w Y Q).2.lo := by
  let f := htest b v w Y
  let m := propose f 0 (32*unit) 15
  have hp (h : f m = true) : 0 < m := by
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  unfold boundZ boundR bounds
  by_cases h : verifyIndex b v w Y k = true
  · obtain ⟨hf,hd⟩ := verifyIndex_sound h
    rw [if_pos h,if_pos h,if_pos hf]
    refine ⟨floor_flip (hp hf) hd,?_⟩
    have he (t : Int) (ht : 0 ≤ t) : (mil 80 * pt t).hi = -( -((mil 80).hi*t) / unit) := by
      exact mulHi (by unfold Ordered; decide +kernel) (Int.le_refl t) (by decide +kernel) ht
    have he' : (mil 80*pt m).hi ≤ (mil 80*pt (k*mesh)).hi := by
      rw [he m (Int.le_of_lt (hp hf)),he _ (Int.le_trans (Int.le_of_lt (hp hf)) hd)]
      exact Int.neg_le_neg (Int.ediv_le_ediv (by decide +kernel) (Int.neg_le_neg
        (Int.mul_le_mul_of_nonneg_left hd (by decide +kernel))))
    change max 0 ((half*Q).lo - (mil 80*pt (k*mesh)).hi - (mil 9*w).hi - (mil 6*Y).hi) ≤
      max 0 ((half*Q).lo - (mil 80*pt m).hi - (mil 9*w).hi - (mil 6*Y).hi)
    omega
  · rw [if_neg h,if_neg h]
    dsimp only
    split
    · rename_i hf
      have hu := floor_flip (hp hf) (Int.le_refl _)
      exact ⟨⟨Int.le_refl _, Int.le_trans hu.1 hu.2.1, Int.le_trans hu.1 hu.2.2⟩,
        Int.le_max_left _ _⟩
    · exact ⟨⟨Int.le_refl _,Int.le_refl _,Int.le_refl _⟩,Int.le_refl _⟩


def product (a b : Int) := a*b/unit
def penalty (Y w g : B) (z : Int) :=
  product (product (mil 150).lo (max (product Y.lo z) (product half.lo w.lo))) (product g.lo g.lo)
def further (Y w ρ : B) (z : Int) :=
  product (product (product (product (mil 75).lo (product Y.lo Y.lo)) w.lo) (product z z))
    (product ρ.lo (C 2-ρ).lo)

def terminal (w Y g ρ B₀ E : B) (z R : Int) : Bool :=
  0 ≤ Y.lo && Y.lo ≤ Y.hi && 0 ≤ w.lo && w.lo ≤ w.hi &&
  0 ≤ g.lo && g.lo ≤ g.hi && 0 ≤ ρ.lo && ρ.lo ≤ ρ.hi && ρ.hi ≤ 2*unit &&
  B₀.lo ≤ 0 && B₀.hi ≤ 0 &&
  E.hi - penalty Y w g z - R ≤ 0 &&
  E.hi - penalty Y w g z + -(-(max B₀.lo B₀.hi*z)/unit) - further Y w ρ z ≤ 0

theorem terminal_sound {w Y g ρ B₀ E : B} {z R : Int} {Z r : B}
    (h : terminal w Y g ρ B₀ E z R = true) (hz : Floor Z z) (hr : R ≤ r.lo) :
    let F := E - mil 150*supB (Y*Z) (half*w)*(g*g)
    (F-r).hi ≤ 0 ∧ (F+B₀*Z-mil 75*(Y*Y)*w*(Z*Z)*(ρ*(C 2-ρ))).hi ≤ 0 := by
  simp only [terminal,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hy,hy'⟩,hw⟩,hw'⟩,hg⟩,hg'⟩,hp⟩,hp'⟩,hpc⟩,hb⟩,hb'⟩,he⟩,he'⟩ := h
  have gy : Floor Y Y.lo := ⟨hy,Int.le_refl _,hy'⟩
  have gw : Floor w w.lo := ⟨hw,Int.le_refl _,hw'⟩
  have gg : Floor g g.lo := ⟨hg,Int.le_refl _,hg'⟩
  have gp : Floor ρ ρ.lo := ⟨hp,Int.le_refl _,hp'⟩
  have gc : Floor (C 2-ρ) (C 2-ρ).lo := by
    change 0 ≤ 2*unit-ρ.hi ∧ 2*unit-ρ.hi ≤ 2*unit-ρ.hi ∧ 2*unit-ρ.hi ≤ 2*unit-ρ.lo
    omega
  have h₀ : Floor half half.lo := by unfold Floor; decide +kernel
  have h₁ : Floor (mil 150) (mil 150).lo := by unfold Floor; decide +kernel
  have h₂ : Floor (mil 75) (mil 75).lo := by unfold Floor; decide +kernel
  have hmain : penalty Y w g z ≤ (mil 150*supB (Y*Z) (half*w)*(g*g)).lo :=
    (floor_mul (floor_mul h₁ (floor_max (floor_mul gy hz) (floor_mul h₀ gw))) (floor_mul gg gg)).2.1
  have hlast : further Y w ρ z ≤ (mil 75*(Y*Y)*w*(Z*Z)*(ρ*(C 2-ρ))).lo :=
    (floor_mul (floor_mul (floor_mul (floor_mul h₂ (floor_mul gy gy)) gw) (floor_mul hz hz))
      (floor_mul gp gc)).2.1
  have hneg := hi_neg (x:=B₀) ⟨hb,hb'⟩ hz
  exact ⟨Int.le_trans (Int.sub_le_sub (Int.sub_le_sub (Int.le_refl E.hi) hmain) hr) he,
    Int.le_trans (Int.sub_le_sub (Int.add_le_add (Int.sub_le_sub (Int.le_refl E.hi) hmain)
      hneg) hlast) he'⟩

def residueCheck (b : Band) (v w Y U : B) (k : Int) : Bool :=
  let rv := b.rank*v
  let H := (alpha+(v+rv)).recip
  let X := C 1-(C 1+C 6*v).recip
  let e := (share (v*Y) w).meet ⟨0,unit-v.lo⟩
  let F := C 1-(v+rv)
  let P := H+tau*(Y-F)
  let T := v*(U+tau*(Y+half*infB w (C 1-Y)))
  let Q := rv*(H*H-tau)+tau*w
  let g := (w+Y-C 1).pos
  let ρ := share g w
  let d := -mil 3-mil 76*Y
  let A := mil 45-mil 191*X
  let B₀ := (C 1-Y)*d
  let L := -B₀ + w*(-d-mil 76*(C 1-Y))
       - C 6*e*((C 1-X)*(C 1-X))*(C 1-Y)*(A-mil 191*X)
       + X*(C 1-C 2*Y)*A
  let E := Q - mil 994*P*T + mil 1570*v - allowance Y + L
  terminal w Y g ρ B₀ E (boundZ b v w Y k) (boundR b v w Y Q k)

theorem residueCheck_sound {b : Band} {v w Y U : B} {k : Int}
    (h : residueCheck b v w Y U k = true) :
    (residues b v w Y U).1.hi ≤ 0 ∧ (residues b v w Y U).2.hi ≤ 0 := by
  let rv := b.rank*v
  let H := (alpha+(v+rv)).recip
  let Q := rv*(H*H-tau)+tau*w
  have hp := proposal_floor b v w Y Q k
  exact terminal_sound h hp.1 hp.2

def direct (b : Band) (w Y : B) (k : Int) (l r : Row) : Bool :=
  let v := interval (if b.last = stop then 0 else r.lower) l.upper
  emptyTest v w Y || residueCheck b v w Y (interval l.avg 3298534883328) k

def check (a : Box) (k : Int) : Bool :=
  match endpoints.lookup a.b.first, endpoints.lookup a.b.last with
  | some l, some r => direct a.b a.w a.Y k l r
  | _, _ => false

theorem endpoint {i : Nat} {r : Row} (h : endpoints.lookup i = some r) :
    (item makeTable i).v = interval r.lower r.upper ∧
    (item makeTable i).u = r.avg := by
  obtain ⟨hidx,hd,ha⟩ := endpoints_valid _ _ h
  rw [hidx]
  exact ⟨hd,ha⟩

theorem check_sound {a : Box} {k : Int} (h : check a k = true) :
    passed makeTable a = true := by
  unfold check at h
  split at h
  · rename_i l r hl hr
    have ha := endpoint hl
    have hb := endpoint hr
    have hv : a.b.disc makeTable = interval (if a.b.last = stop then 0 else r.lower) l.upper := by
      rw [Band.disc,hb.1,ha.1]
      by_cases he : a.b.last = stop <;> simp [interval,he]
    have hu : a.b.avg makeTable = interval l.avg 3298534883328 := by
      rw [Band.avg,ha.2]; rfl
    rw [passed,hv,hu,Bool.or_eq_true]
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact .inl h
    · exact .inr (Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true (residueCheck_sound h).1,decide_eq_true (residueCheck_sound h).2⟩)
  · contradiction

theorem check_leaf {a : Box} {k : Int} {n : Nat} (h : check a k = true) :
    firstFailure makeTable a (n+1) = none := by
  rw [firstFailure,if_pos (check_sound h)]

theorem both_children {a : Box} {n : Nat}
    (h₁ : firstFailure makeTable (Cert.splitAt a (axis a)).1 n = none)
    (h₂ : firstFailure makeTable (Cert.splitAt a (axis a)).2 n = none) :
    firstFailure makeTable a (n+1) = none := by
  rw [firstFailure]
  split
  · rfl
  · simp only [h₁,h₂]

end FreeOrder.FullInfo.Leaf
