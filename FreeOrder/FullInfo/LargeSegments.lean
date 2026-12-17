import FreeOrder.FullInfo.LargeCache
import FreeOrder.FullInfo.Sparse
/-! Random access to the exponential and survival-price fields of the
large-weight cache. The other fields live in the uninterpreted cook of a
row and need not be touched during the two recurrence scans. -/
namespace FreeOrder.FullInfo.LargeSegments
open Cert Cert.B Cert.Large Slope Sparse CacheConstruction

def low := pulse.flip.lo.toNat
def high := pulse.flip.hi.toNat
def drawHigh (a : Nat) := ceilD (scale*scale) a

theorem discount {a b : Nat} (hp : 0 < a) (hu : drawHigh a ≤ scale) :
    (interval a b).flip.pct = interval (scale*scale/b) (drawHigh a) := by
  have he : (interval a b).flip = interval (scale*scale/b) (drawHigh a) := by
    simp only [interval,B.flip,drawHigh,ceilD_cast _ _ hp,Int.natCast_ediv,Int.natCast_mul]
    rfl
  rw [he,B.pct,B.meet]
  simp only [interval, Int.max_eq_right (Int.natCast_nonneg _),
    Int.min_eq_right (show (drawHigh a : Int) ≤ unit from Int.ofNat_le.mpr hu)]

theorem exp_at {j : Nat} (hj : j < emax) :
    (row make (j+1)).exp = (row make j).exp*pulse.flip := by
  rw [CacheConstruction.make_eq,backward_exp,backward_exp,exp_link hj]

theorem sample_at {j : Nat} (hj : j ≤ emax) :
    row make j = cook j (row make j).exp (row make j).U := by
  rw [CacheConstruction.make_eq,backward_exp]
  have he := backward_row emax emax j
  cases j with
  | zero =>
    rw [forward_zero,cook_relabel] at he
    rw [exp_start]
    exact he
  | succ j =>
    rw [forward_link hj,cook_relabel] at he
    rw [exp_link hj]
    exact he

theorem sample_v {j : Nat} (hj : j ≤ emax) :
    (row make j).v = (row make j).exp.flip.pct := by
  have h := congrArg Sample.v (sample_at hj)
  by_cases hz : j = 0 <;> simp only [cook,hz,if_true,if_false] at h ⊢ <;> exact h

def walk : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, a, b => some (a,b)
  | n+1, a, b =>
    if a ≤ b then walk n (loP a low) (hiP b high) else none

def Accurate (j a b : Nat) := (row make j).exp = interval a b

theorem walk_sound {j n a b c d : Nat} (hj : j+n ≤ emax) (ha : Accurate j a b)
    (h : walk n a b = some (c,d)) : Accurate (j+n) c d := by
  induction n generalizing j a b with
  | zero =>
    rw [walk] at h
    cases h
    exact ha
  | succ n ih =>
    rw [walk] at h
    split at h
    · rename_i ho
      have he : pulse.flip = interval low high := rfl
      rw [show j+(n+1)=j+1+n by omega]
      apply ih (by omega) _ h
      unfold Accurate at *
      rw [exp_at (by omega),ha,he,interval_mul ho (by decide +kernel)]
    · contradiction

theorem start_exp : Accurate 0 scale scale := by
  unfold Accurate
  rw [CacheConstruction.make_eq,backward_exp,exp_start]
  rfl

def highTax (i b : Nat) := loP tau.lo.toNat (scale-zhi i b)
def highRecip (i a : Nat) := ceilD (scale*scale) (h0+zlo i a)
def priceHi (i a b : Nat) := highRecip i a - highTax i b

theorem hi_price {a b : Nat} (i : Nat) (hab : a ≤ b) (hz : zhi i b ≤ scale)
    (ht : highTax i b ≤ highRecip i a) :
    (price i (interval a b)).hi = (priceHi i a b : Int) := by
  unfold price
  rw [z_interval i hab]
  let z := interval (zlo i a) (zhi i b)
  have ha : 0 < (alpha+z).lo := by
    have haa : 0 < alpha.lo := by decide +kernel
    change 0 < alpha.lo + (zlo i a : Int)
    omega
  have he : (alpha+z).recip.hi = (highRecip i a : Int) := by
    rw [B.recip,if_pos ha]
    change -(-(unit*unit) / (alpha.lo+(zlo i a:Int))) = _
    rw [highRecip,ceilD_cast _ _ (Nat.add_pos_left (by decide +kernel) _),
      Int.natCast_mul, Int.natCast_add]
    rfl
  have hf : (tau*(C 1-z)).lo = (highTax i b : Int) := by
    have ho : Ordered (C 1-z) := Int.sub_le_sub (Int.le_refl _) (Int.ofNat_le.mpr (ordered_z i hab))
    have hp : 0 ≤ (C 1-z).lo := by
      change 0 ≤ 1*unit - (zhi i b : Int)
      have hh : (zhi i b : Int) ≤ unit := Int.ofNat_le.mpr hz
      omega
    rw [mulLo (show Ordered tau from Int.le_refl _) ho (by decide +kernel) hp]
    rw [highTax,loP,Int.natCast_ediv, Int.natCast_mul,Int.natCast_sub hz]
    rfl
  change (alpha+z).recip.hi - (tau*(C 1-z)).lo = _
  rw [he,hf,priceHi,Int.natCast_sub ht]

structure Entry where
  i : Nat
  a : Nat
  b : Nat
  l : Nat
  u : Nat
  p : Nat
  q : Nat
deriving DecidableEq

def Good (e : Entry) :=
  Accurate e.i e.a e.b ∧ (row make e.i).U = interval e.l e.u ∧
    price e.i (row make e.i).v = interval e.p e.q

def validPrice (i a b : Nat) : Bool :=
  let v := scale*scale/b
  let V := drawHigh a
  0 < a && a ≤ b && v ≤ V && V ≤ scale && zhi i V ≤ scale &&
    tax i v ≤ lowRecip i V && highTax i V ≤ highRecip i v

def tagLow (i a b : Nat) := priceLo i (scale*scale/b) (drawHigh a)
def tagHigh (i a b : Nat) := priceHi i (scale*scale/b) (drawHigh a)

theorem price_eq {i a b : Nat} (hi : i ≤ emax) (he : Accurate i a b)
    (h : validPrice i a b = true) :
    price i (row make i).v = interval (tagLow i a b) (tagHigh i a b) := by
  simp only [validPrice,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,_⟩,ho⟩,hu⟩,hz⟩,ht⟩,ht'⟩ := h
  unfold Accurate at he
  rw [sample_v hi,he,discount ha hu]
  have e1 := low_price i ho (Nat.le_trans (ordered_z i ho) hz) ht
  have e2 := hi_price i ho hz ht'
  have ext (x y : B) (h1 : x.lo = y.lo) (h2 : x.hi = y.hi) : x = y := by
    cases x;cases y;cases h1; cases h2; rfl
  exact ext _ _ e1 e2

def payLow (e : Entry) (p : Nat) := loP (scale-d1) (min p e.p) + loP d0 e.l
def payHigh (e : Entry) (q : Nat) := hiP (scale-d0) (max q e.q) + hiP d1 e.u

theorem neighbor_eq {e : Entry} (h : Good e) {i p q : Nat}
    (hp : price i (row make i).v = interval p q)
    (hi : i+1=e.i) (hN : e.i ≤ emax)
    (ho : min p e.p ≤ max q e.q) (hl : e.l ≤ e.u) :
    (row make i).U = interval (payLow e p) (payHigh e q) := by
  have hb : (row make i).U = neighbor (row make i) (row make (i+1)) i := by
    rw [CacheConstruction.make_eq]
    exact backward_link (Nat.le_refl _) (by omega) (by omega)
  rw [hb,neighbor,hp,hi,h.2.1,h.2.2]
  have hull : (interval p q).hull (interval e.p e.q) = interval (min p e.p) (max q e.q) := by
    simp [B.hull,interval]; omega
  have a : C 1 - pulse = interval (scale-d1) (scale-d0) := by rfl
  have b : pulse = interval d0 d1 := rfl
  rw [hull,a,b,interval_mul (by decide +kernel) ho,interval_mul (by decide +kernel) hl]
  change B.add _ _ = _
  simp only [B.add,interval,payLow,payHigh,Int.natCast_add]

def back (i a b : Nat) (e : Entry) : Entry :=
  let p := tagLow i a b
  let q := tagHigh i a b
  ⟨i,a,b,payLow e p,payHigh e q,p,q⟩

def go : Nat → Nat → Nat → Nat → Entry → Option Entry
  | 0,i,a,b,e => if i == e.i && a == e.a && b == e.b then some e else none
  | n+1,i,a,b,e =>
    if validPrice i a b then
      match go n (i+1) (loP a low) (hiP b high) e with
      | none => none
      | some x =>
        if x.l ≤ x.u && min (tagLow i a b) x.p ≤ max (tagHigh i a b) x.q
        then some (back i a b x) else none
    else none

def Transfer (i a b : Nat) (e e' : Entry) :=
  e'.i = i ∧ (Accurate i a b → Accurate e.i e.a e.b ∧ (Good e → Good e'))

theorem go_sound {n i a b : Nat} {e e' : Entry}
    (hi : i+n = e.i) (hN : e.i ≤ emax)
    (h : go n i a b e = some e') : Transfer i a b e e' := by
  induction n generalizing i a b e' with
  | zero =>
    rw [go] at h
    split at h
    · rename_i he
      simp only [Bool.and_eq_true,beq_iff_eq] at he
      cases h
      rw [he.1.1,he.1.2,he.2]
      exact ⟨rfl,fun he => ⟨he,id⟩⟩
    · contradiction
  | succ n ih =>
    rw [go] at h
    split at h
    · rename_i hv
      split at h
      · contradiction
      · rename_i x hx
        split at h
        · rename_i hbound
          simp only [Bool.and_eq_true,decide_eq_true_eq] at hbound
          cases h
          obtain ⟨he,hstep⟩ := ih (by omega) hx
          refine ⟨rfl, fun ha => ?_⟩
          have hp := price_eq (by omega) ha hv
          simp only [validPrice,Bool.and_eq_true,decide_eq_true_eq] at hv
          have hn : Accurate (i+1) (loP a low) (hiP b high) := by
            unfold Accurate at *
            rw [exp_at (by omega),ha,show pulse.flip = interval low high from rfl,
              interval_mul hv.1.1.1.1.1.2 (by decide +kernel)]
          obtain ⟨hend,hback⟩ := hstep hn
          refine ⟨hend,fun hG => ⟨ha,?_,hp⟩⟩
          exact neighbor_eq (hback hG) hp he.symm (by omega) hbound.2 hbound.1
        · contradiction
    · contradiction


inductive Directory
  | leaf (e : Entry)
  | join (cut : Nat) (l r : Directory)

def Directory.find (i : Nat) : Directory → Option Entry
  | .leaf e => if e.i == i then some e else none
  | .join k l r => if i < k then l.find i else r.find i

def Directory.Valid (d : Directory) := ∀ i e, d.find i = some e → i = e.i ∧ Good e

theorem correct {e : Entry} (h : Good e) : (Directory.leaf e).Valid := by
  intro i a ha
  rw [Directory.find] at ha
  split at ha
  · rename_i he
    cases ha
    exact ⟨(beq_iff_eq.mp he).symm,h⟩
  · contradiction

theorem joint {d e : Directory} (k : Nat) (hl : d.Valid) (hr : e.Valid) :
    (Directory.join k d e).Valid := by
  intro i a ha
  rw [Directory.find] at ha
  split at ha
  · exact hl _ _ ha
  · exact hr _ _ ha

def Page (x y : Entry) (d : Directory) :=
  Accurate x.i x.a x.b → Accurate y.i y.a y.b ∧ (Good y → Good x ∧ d.Valid)

theorem page_ok {x y : Entry} (n : Nat) (hn : x.i + n = y.i) (hN : y.i ≤ emax)
    (he : go n x.i x.a x.b y = some x) : Page x y (.leaf x) := by
  intro h
  obtain ⟨h₁,h₂⟩ := (go_sound hn hN he).2 h
  exact ⟨h₁,fun hy => ⟨h₂ hy,correct (h₂ hy)⟩⟩

theorem merge_pages {x y z : Entry} {d e : Directory} (h₁ : Page x y d) (h₂ : Page y z e) :
    Page x z (.join y.i d e) := by
  intro he
  obtain ⟨hxy,hx⟩ := h₁ he
  obtain ⟨hyz,hy⟩ := h₂ hxy
  refine ⟨hyz,fun hz => ?_⟩
  obtain ⟨hy',he⟩ := hy hz
  obtain ⟨hx',hd⟩ := hx hy'
  exact ⟨hx',joint _ hd he⟩

def finalRow : Entry := ⟨131072,86820654782352271699975850,86820706840860566841351760,
    2807439283129,3298534883328,2807439283129,2807441169148⟩

theorem final_good (h : Accurate finalRow.i finalRow.a finalRow.b) : Good finalRow := by
  have hp := price_eq (show finalRow.i ≤ emax by decide +kernel) h (by decide +kernel)
  have hU : (row make finalRow.i).U = lastU (row make finalRow.i) := by
    rw [CacheConstruction.make_eq]
    exact backward_end (Nat.le_refl _)
  refine ⟨h,?_,hp⟩
  rw [hU,lastU,show emax = finalRow.i from rfl,hp]
  rfl

theorem full {x : Entry} {d : Directory} (h : Page x finalRow d) (hi : x.i = 0)
    (ha : x.a = scale) (hb : x.b = scale) : (Directory.join emax d (.leaf finalRow)).Valid := by
  obtain ⟨hs,hu⟩ := h (by rw [hi,ha,hb];exact start_exp)
  have he := final_good hs
  exact joint _ (hu he).2 (correct he)

theorem sample_read {d : Directory} (h : d.Valid) {i : Nat} {e : Entry}
    (hi : i ≤ emax) (he : d.find i = some e) :
    row make i = cook i (interval e.a e.b) (interval e.l e.u) := by
  obtain ⟨rfl,he,hu,_⟩ := h _ _ he
  unfold Accurate at he
  exact (sample_at hi).trans (by rw [he,hu])


end FreeOrder.FullInfo.LargeSegments
