import FreeOrder.FullInfo.PackedAffine
import FreeOrder.Certificate.PolynomialI

/-! An evaluator for the value and four derivatives of a Horner tree.
A branch containing the identically zero affine enclosure can be skipped.
If a derivative vanishes only on part of a batch, the exact-zero test
remains specific to each lane. -/
namespace FreeOrder.FullInfo.Packed
open Cert

def valAt (n : Nat) (a : Int) := shift n (a+offset).toNat

def constOK (a : Int) : Bool := 0 ≤ a+offset && (a+offset).toNat < base

theorem valAt_get {n i : Nat} {a : Int} (hi : i < n) (h : constOK a = true) :
    signed (valAt n a) i = a := by
  simp only [constOK,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [signed,valAt,lane_shift hi h.2]
  omega

def scalar (n : Nat) (a : Int) : Aff :=
  ⟨valAt n a,zeroVec n,zeroVec n,zeroVec n,zeroVec n,zeroVec n⟩

theorem scalar_get {n i : Nat} {a : Int} (hi : i < n) (h : constOK a = true) :
    (scalar n a).get i = A.scalar a := by
  have hz : signed (zeroVec n) i = 0 := valAt_get (a:=0) hi (by decide +kernel)
  simp only [scalar,Aff.get,valAt_get hi h,hz,A.scalar]

def allZeros (n : Nat) (a : Aff) : Bool :=
  let z := zeroVec n
  a.c == z && a.x == z && a.y == z && a.z == z && a.u == z && a.e == z

theorem allZeros_get {n i : Nat} {a : Aff} (hi : i < n) (h : allZeros n a = true) :
    a.get i = A.scalar 0 := by
  simp only [allZeros,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hc,hx⟩,hy⟩,hz⟩,hu⟩,he⟩ := h
  have h0 : signed (zeroVec n) i = 0 := valAt_get (a:=0) hi (by decide +kernel)
  simp only [Aff.get,A.scalar,hc,hx,hy,hz,hu,he,h0]

def zeroBits (n x : Nat) :=
  bitsAt n (flag n (zeroVec n) x) 127 &&& bitsAt n (flag n x (zeroVec n)) 127

def zeroOK (n x : Nat) : Bool := cmpOK n (zeroVec n) x && cmpOK n x (zeroVec n)

theorem zeroBits_get {n i x : Nat} (hi : i < n) (h : zeroOK n x = true) :
    lane (zeroBits n x) i = if signed x i = 0 then 1 else 0 := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  rw [zeroBits,lane_and,lane_bitsAt hi (by decide +kernel), lane_bitsAt hi (by decide +kernel),
    flag_bit hi ha,flag_bit hi hb,zeroVec,lane_shift hi (by decide +kernel),signed]
  split <;> split <;> split <;> first | omega | rfl

def allBits (n : Nat) (a : Aff) :=
  zeroBits n a.c &&& zeroBits n a.x &&& zeroBits n a.y &&&
    zeroBits n a.z &&& zeroBits n a.u &&& zeroBits n a.e

def allOK (n : Nat) (a : Aff) : Bool :=
  zeroOK n a.c && zeroOK n a.x && zeroOK n a.y && zeroOK n a.z &&
    zeroOK n a.u && zeroOK n a.e

def vanishes (a : A) : Bool :=
  a.c = 0 && a.x = 0 && a.y = 0 && a.z = 0 && a.u = 0 && a.e = 0

theorem binary_and (p q : Bool) :
    (if p then 1 else 0 : Nat) &&& (if q then 1 else 0 : Nat) =
    if p && q then 1 else 0 := by cases p <;> cases q <;> rfl

theorem allBits_get {n i : Nat} {a : Aff} (hi : i < n) (h : allOK n a = true) :
    lane (allBits n a) i = if vanishes (a.get i) then 1 else 0 := by
  simp only [allOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hc,hx⟩,hy⟩,hz⟩,hu⟩,he⟩ := h
  have hv (x : Int) : (if x = 0 then 1 else 0 : Nat) = if decide (x=0) then 1 else 0 := by
    simp
  simp only [allBits,lane_and,zeroBits_get hi hc,zeroBits_get hi hx,zeroBits_get hi hy,
    zeroBits_get hi hz,zeroBits_get hi hu,zeroBits_get hi he,hv,binary_and]
  rfl

def maskSelect (_n s a b : Nat) :=
  let m := s * (base-1)
  (m &&& a) + (b - (m &&& b))

theorem mask_get {n i s : Nat} (hi : i < n) {f : Nat → Bool}
    (h : ∀ j < n, lane s j = if f j then 1 else 0) (a b : Nat) :
    lane (maskSelect n s a b) i = if f i then lane a i else lane b i := by
  have hm (j : Nat) (hj : j < n) (x : Nat) :
      lane (s*(base-1) &&& x) j = if f j then lane x j else 0 := by
    rw [lane_and,lane_scalar,h j hj]
    · split
      · rw [Nat.one_mul,Nat.and_comm]; exact Nat.and_two_pow_sub_one_of_lt_two_pow (lane_lt _ _)
      · rw [Nat.zero_mul,Nat.zero_and]
    intro k hk
    rw [h k (Nat.lt_of_le_of_lt hk hj)]
    have := base_gt
    split <;> simp <;> omega
  have hd (j : Nat) (hj : j < n) :
      lane (b - (s*(base-1) &&& b)) j = if f j then 0 else lane b j := by
    rw [lane_sub _ Nat.and_le_right,hm j hj b]
    · split <;> simp
    intro k hk
    rw [hm k (Nat.lt_of_le_of_lt hk hj) b]
    split <;> omega
  unfold maskSelect
  dsimp only
  rw [lane_add,hm i hi,hd i hi]
  · split <;> simp
  intro j hj
  have hj' := Nat.lt_of_le_of_lt hj hi
  rw [hm j hj',hd j hj']
  split <;> simp [lane_lt]

def selectAff (n s : Nat) (a b : Aff) : Aff :=
  ⟨maskSelect n s a.c b.c,maskSelect n s a.x b.x,maskSelect n s a.y b.y,
    maskSelect n s a.z b.z,maskSelect n s a.u b.u,maskSelect n s a.e b.e⟩

theorem selectAff_get {n i s : Nat} (hi : i < n) {f : Nat → Bool}
    (h : ∀ j < n, lane s j = if f j then 1 else 0) (a b : Aff) :
    (selectAff n s a b).get i = if f i then a.get i else b.get i := by
  simp only [selectAff,Aff.get,signed,mask_get hi h]
  split <;> rfl

def fma (n : Nat) (x b a : Aff) : Aff :=
  if allZeros n a then b else
    selectAff n (allBits n a) b (Aff.add n b (Aff.mul n x a))

def fmaOK (n : Nat) (x b a : Aff) : Bool :=
  allZeros n a || (allOK n a && Aff.mulOK n x a && Aff.addOK n b (Aff.mul n x a))

theorem fma_get {n i : Nat} {x b a : Aff} (hi : i < n) (h : fmaOK n x b a = true) :
    (fma n x b a).get i = Horner.fma (x.get i) (b.get i) (a.get i) := by
  by_cases hz : allZeros n a = true
  · rw [fma,if_pos hz,allZeros_get hi hz]
    rfl
  simp only [fmaOK,Bool.or_eq_true,Bool.and_eq_true] at h
  have h := h.resolve_left hz
  rw [fma,if_neg hz,selectAff_get (f:=fun j => vanishes (a.get j)) hi (fun _ hj => allBits_get hj h.1.1),
    Aff.add_get hi h.2,Aff.mul_get hi h.1.2]
  rfl


def project (v : Four Aff) (i : Nat) : Four A :=
  ⟨v.x.get i,v.y.get i,v.h.get i,v.l.get i⟩

theorem project_get (v : Four Aff) (i : Nat) (d : Dir) :
    (v.atD d).get i = (project v i).atD d := by cases d <;> rfl

structure Jet where
  main : Aff
  grad : Four Aff
  valid : Bool

def Jet.get (a : Jet) (i : Nat) : Horner.Jet := ⟨a.main.get i,project a.grad i⟩

def differential (n : Nat) (a b : Jet) (x : Aff) (d j : Dir) : Aff :=
  let base := fma n x (a.grad.atD j) (b.grad.atD j)
  if d = j then Aff.add n base b.main else base

def diffOK (n : Nat) (a b : Jet) (x : Aff) (d j : Dir) : Bool :=
  fmaOK n x (a.grad.atD j) (b.grad.atD j) &&
    if d = j then Aff.addOK n (fma n x (a.grad.atD j) (b.grad.atD j)) b.main else true

theorem diff_get {n i : Nat} {a b : Jet} {x : Aff} {d j : Dir}
    (hi : i < n) (h : diffOK n a b x d j = true) :
    (differential n a b x d j).get i =
      let v := Horner.fma (x.get i) ((a.get i).grad.atD j) ((b.get i).grad.atD j)
      if d = j then v + (b.get i).main else v := by
  obtain ⟨hf,ha⟩ := Bool.and_eq_true_iff.mp h
  by_cases hq : d = j
  · rw [if_pos hq] at ha
    simp only [differential,if_pos hq,Aff.add_get hi ha,fma_get hi hf,
      project_get,Jet.get]
  · simp only [differential,if_neg hq,fma_get hi hf,project_get,Jet.get]

def combine (n : Nat) (x : Aff) (d : Dir) (a b : Jet) : Jet :=
  let g := differential n a b x d
  let h := diffOK n a b x d
  ⟨Aff.add n a.main (Aff.mul n x b.main),⟨g .x,g .y,g .h,g .l⟩,
    a.valid && b.valid && Aff.mulOK n x b.main && Aff.addOK n a.main (Aff.mul n x b.main) &&
      h .x && h .y && h .h && h .l⟩

def evaluate (n : Nat) (v : Four Aff) : Horner → Jet
  | .num a =>
    let z := scalar n 0
    ⟨scalar n a,⟨z,z,z,z⟩,constOK a⟩
  | .arm d p q => combine n (v.atD d) d (evaluate n v p) (evaluate n v q)

theorem evaluate_get {n i : Nat} (v : Four Aff) (t : Horner)
    (hi : i < n) (h : (evaluate n v t).valid = true) :
    (evaluate n v t).get i = Horner.jet (project v i) t := by
  induction t with
  | num a =>
    have hc : constOK a = true := h
    have hz : (scalar n 0).get i = A.C 0 := scalar_get (a:=0) hi (by decide +kernel)
    simp only [evaluate,Jet.get,project,scalar_get hi hc,hz,Horner.jet]
  | arm d p q ip iq =>
    rw [evaluate] at h ⊢
    simp only [combine,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hp,hq⟩,hm⟩,ha⟩,hx⟩,hy⟩,hh⟩,hl⟩ := h
    rw [Horner.jet,← ip hp,← iq hq]
    simp only [combine,Jet.get,project,Aff.add_get hi ha,Aff.mul_get hi hm,
      diff_get hi hx,diff_get hi hy,diff_get hi hh,diff_get hi hl,project_get]

end FreeOrder.FullInfo.Packed
