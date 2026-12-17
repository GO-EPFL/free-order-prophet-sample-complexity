import FreeOrder.FullInfo.PackedInterp

/-! Pair the compressed scalar table with a checked permutation witness
for each requested endpoint. The same valid rows can serve arbitrarily
many requests in one batch. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.Large Oracle

structure Source where
  keys : Nat
  lo : Nat
  hi : Nat

def Source.Valid (w : Source) (n : Nat) (f : Sample → B) :=
  Encodes n w.keys w.lo (fun j => (f (row make j)).lo) ∧
  Encodes n w.keys w.hi (fun j => (f (row make j)).hi)

def Source.price (n : Nat) (d : Columns) := Source.mk d.keys (bias n d.lower) (bias n d.upper)
def Source.discount (n : Nat) (d : Columns) (l u : Nat) := Source.mk d.keys (bias n l) (bias n u)

theorem Source.price_valid {n : Nat} {d : Columns} (h : d.Valid n)
    (hl : bounded n 60 d.lower = true) (hu : bounded n 60 d.upper = true) :
    (price n d).Valid n Sample.U := prices h hl hu

theorem Source.discount_valid {n l u a b : Nat} {d : Columns} (h : d.Valid n)
    (hv : discountOK d n l u a b = true) :
    (discount n d l u).Valid n Sample.v := discounts h hv

structure Query where
  lower : Pull
  upper : Pull
  lo : Nat
  hi : Nat

def Query.value (q : Query) : Interval := ⟨⟨q.lo,true⟩,⟨q.hi,true⟩⟩
def Query.valid (q : Query) (n : Nat) (w : Source) (keys : Nat) :=
  q.lower.read n w.keys w.lo keys q.lo && q.upper.read n w.keys w.hi keys q.hi

theorem Query.sound {n keys : Nat} {w : Source} {q : Query} {f : Sample → B}
    (hw : w.Valid n f) (hq : q.valid n w keys = true) :
    Interval.Represents n q.value (fun i => f (table (lane keys i))) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hq
  exact Pull.interval ha hb hw.1 hw.2

theorem Interval.Represents.change {n : Nat} {a : Interval} {f g : Nat → B}
    (h : Represents n a f) (he : ∀ i < n, f i = g i) : Represents n a g :=
  ⟨fun ok i hi => (h.1 ok i hi).trans (congrArg B.lo (he i hi)),
   fun ok i hi => (h.2 ok i hi).trans (congrArg B.hi (he i hi))⟩

def Query.checked (q : Query) (n : Nat) (w : Source) (x : Number) :=
  keyOK n x && q.valid n w (keysAt n x)

theorem Query.apply {n : Nat} {w : Source} {q : Query} {f : Sample → B}
    {x : Number} {g : Nat → Int} (hw : w.Valid n f) (hx : Number.Models n x g)
    (hq : q.checked n w x = true) :
    Interval.Represents n q.value (fun i => f (table (index (g i)))) ∧
    ∀ i < n, 0 ≤ g i ∧ index (g i) ≤ emax := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hq
  have hk := keysAt_sound hx ha
  exact ⟨(sound hw hb).change (fun i hi => congrArg (fun z => f (table z)) (hk i hi).1),
    fun i hi => (hk i hi).2⟩

theorem Query.evaluation {n : Nat} {w : Source} {q : Query} {x : Number} {g : Nat → Int}
    (hw : w.Valid n Sample.v) (hx : Number.Models n x g) (hq : q.checked n w x = true) :
    Interval.Represents n (interpolate n x q.value) (fun i => evalvPoint table (g i)) ∧
    Interval.Represents n (cdfAt n x q.value) (fun i => evalFPoint table (g i)) := by
  obtain ⟨hb,hr⟩ := apply hw hx hq
  exact ⟨interpolate_sound hx hb hr,cdfAt_sound hx hb hr⟩

def following (n : Nat) (x : Number) := keysAt n x + ones n

theorem following_get {n : Nat} {x : Number} {g : Nat → Int}
    (hx : Number.Models n x g) (hk : keyOK n x = true) :
    ∀ i < n, lane (following n x) i = index (g i) + 1 := by
  intro i hi
  have he := keysAt_sound hx hk
  rw [following,lane_add,(he i hi).1,lane_ones hi]
  intro j hj
  have hl := Nat.lt_of_le_of_lt hj hi
  rw [(he j hl).1,lane_ones hl]
  exact Nat.lt_of_le_of_lt (Nat.succ_le_succ (he j hl).2.2) (by decide +kernel)

def Query.nextOK (q : Query) (n : Nat) (w : Source) (x : Number) :=
  keyOK n x && q.valid n w (following n x)

theorem Query.next {n : Nat} {w : Source} {q : Query} {f : Sample → B}
    {x : Number} {g : Nat → Int} (hw : w.Valid n f) (hx : Number.Models n x g)
    (hq : q.nextOK n w x = true) :
    Interval.Represents n q.value (fun i => f (table (index (g i)+1))) := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hq
  exact (sound hw hb).change (fun i hi => congrArg (fun z => f (table z)) (following_get hx ha i hi))

theorem range_query {n : Nat} {w : Source} {q r : Query} {f : Sample → B}
    {x : Interval} {g : Nat → B} (hw : w.Valid n f) (hx : Interval.Represents n x g)
    (hq : q.checked n w x.l = true) (hr : r.nextOK n w x.u = true) :
    Interval.Represents n ⟨q.value.l,r.value.u⟩ (fun i => evalinc table f (g i)) ∧
    Interval.Represents n ⟨r.value.l,q.value.u⟩ (fun i => Oracle.dec table f (g i)) := by
  have hl := (Query.apply hw hx.1 hq).1
  have hu := Query.next hw hx.2 hr
  exact ⟨joinEnds hl hu,joinEnds hu hl⟩

def phiPoint (n : Nat) (x : Number) (p d e : Query) :=
  Interval.add n p.value (Interval.mul n (Number.fractional n x).point
    (Interval.hull n d.value e.value))

theorem phiPoint_sound {n : Nat} {w v : Source} {p d e : Query}
    {x : Number} {g : Nat → Int} (hw : w.Valid n Sample.phi) (hv : v.Valid n Sample.dphi)
    (hx : Number.Models n x g) (hp : p.checked n w x = true)
    (hd : d.checked n v x = true) (he : e.nextOK n v x = true) :
    Interval.Represents n (phiPoint n x p d e) (fun i => evalfPoint table (g i)) :=
  (Query.apply hw hx hp).1.add
    (hx.fractional.point.mul ((Query.apply hv hx hd).1.hull (Query.next hv hx he)))

end FreeOrder.FullInfo.Packed
