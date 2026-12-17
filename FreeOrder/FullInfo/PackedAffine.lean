import FreeOrder.FullInfo.PackedAdd
/-! Batch evaluation of the affine arithmetic used in the large-weight
search. Every guard is checked on all lanes, including the products
entering the outward-rounded error term. -/
namespace FreeOrder.FullInfo.Packed
open Cert
structure Aff where
  c : Nat
  x : Nat
  y : Nat
  z : Nat
  u : Nat
  e : Nat

namespace Aff

def get (a : Aff) (i : Nat) : A :=
  ⟨signed a.c i,signed a.x i,signed a.y i,signed a.z i,signed a.u i,signed a.e i⟩

def add (n : Nat) (a b : Aff) : Aff :=
  ⟨plus n a.c b.c,plus n a.x b.x,plus n a.y b.y,plus n a.z b.z,plus n a.u b.u,plus n a.e b.e⟩

def addOK (n : Nat) (a b : Aff) : Bool :=
  plusOK n a.c b.c && plusOK n a.x b.x && plusOK n a.y b.y && plusOK n a.z b.z &&
    plusOK n a.u b.u && plusOK n a.e b.e

theorem add_get {n i : Nat} {a b : Aff} (hi : i < n) (h : addOK n a b = true) :
    (add n a b).get i = a.get i + b.get i := by
  simp only [addOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hc,hx⟩,hy⟩,hz⟩,hu⟩,he⟩ := h
  simp only [get,add,signed_plus hi hc,signed_plus hi hx,signed_plus hi hy,signed_plus hi hz,
    signed_plus hi hu,signed_plus hi he]
  rfl

def sub (n : Nat) (a b : Aff) : Aff :=
  ⟨minus n a.c b.c,minus n a.x b.x,minus n a.y b.y,minus n a.z b.z,minus n a.u b.u,plus n a.e b.e⟩

def subOK (n : Nat) (a b : Aff) : Bool :=
  minusOK n a.c b.c && minusOK n a.x b.x && minusOK n a.y b.y && minusOK n a.z b.z &&
    minusOK n a.u b.u && plusOK n a.e b.e

theorem sub_get {n i : Nat} {a b : Aff} (hi : i < n) (h : subOK n a b = true) :
    (sub n a b).get i = a.get i - b.get i := by
  simp only [subOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hc,hx⟩,hy⟩,hz⟩,hu⟩,he⟩ := h
  simp only [get,sub,signed_minus hi hc,signed_minus hi hx,signed_minus hi hy,signed_minus hi hz,
    signed_minus hi hu,signed_plus hi he]
  rfl

def radius (n : Nat) (a : Aff) : Nat :=
  plus n (plus n (plus n (plus n (absolute n a.x) (absolute n a.y))
    (absolute n a.z)) (absolute n a.u)) a.e

def radiusOK (n : Nat) (a : Aff) : Bool :=
  let x := absolute n a.x
  let y := absolute n a.y
  let z := absolute n a.z
  let u := absolute n a.u
  absoluteOK n a.x && absoluteOK n a.y && absoluteOK n a.z && absoluteOK n a.u &&
    plusOK n x y && plusOK n (plus n x y) z && plusOK n (plus n (plus n x y) z) u &&
    plusOK n (plus n (plus n (plus n x y) z) u) a.e

theorem radius_get {n i : Nat} {a : Aff} (hi : i < n) (h : radiusOK n a = true) :
    signed (radius n a) i = (a.get i).rad := by
  simp only [radiusOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,hu⟩,hxy⟩,hxyz⟩,hxyzu⟩,he⟩ := h
  rw [radius,signed_plus hi he,signed_plus hi hxyzu,signed_plus hi hxyz,signed_plus hi hxy,
    signed_absolute hi hx,signed_absolute hi hy,signed_absolute hi hz,signed_absolute hi hu]
  rfl

def mul (n : Nat) (a b : Aff) : Aff :=
  ⟨productAt n a.c b.c,pairAt n a.c b.x a.x b.c,pairAt n a.c b.y a.y b.c,
   pairAt n a.c b.z a.z b.c,pairAt n a.c b.u a.u b.c,
   ceilThree n (radius n a) (radius n b) (absolute n a.c) b.e a.e (absolute n b.c)⟩

def mulOK (n : Nat) (a b : Aff) : Bool :=
  productOK n a.c b.c && pairOK n a.c b.x a.x b.c && pairOK n a.c b.y a.y b.c &&
  pairOK n a.c b.z a.z b.c && pairOK n a.c b.u a.u b.c &&
  radiusOK n a && radiusOK n b && absoluteOK n a.c && absoluteOK n b.c &&
  ceilThreeOK n (radius n a) (radius n b) (absolute n a.c) b.e a.e (absolute n b.c)

theorem mul_get {n i : Nat} {a b : Aff} (hi : i < n) (h : mulOK n a b = true) :
    (mul n a b).get i = a.get i * b.get i := by
  simp only [mulOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc,hx⟩,hy⟩,hz⟩,hu⟩,ha⟩,hb⟩,hca⟩,hcb⟩,he⟩ := h
  simp only [get,mul,productAt_correct hi hc,pairAt_correct hi hx,pairAt_correct hi hy,
    pairAt_correct hi hz,pairAt_correct hi hu,signed_ceilThree hi he,radius_get hi ha,
    radius_get hi hb,signed_absolute hi hca,signed_absolute hi hcb]
  rfl

end Aff
end FreeOrder.FullInfo.Packed
