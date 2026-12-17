import FreeOrder.FullInfo.PackedRegion

/-! The split is chosen by comparing the same four integer widths as in
the original subdivision. A witness for a quotient is tested against the
unrounded numerator. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

variable {n : Nat}

def naturalOK (n x : Nat) :=
  bounded n 60 x && leVec n (zeroVec n) x && decide (zeroVec n ≤ x)

theorem unsigned_natural {x i : Nat} (hi : i < n) (h : naturalOK n x = true) :
    (lane (natural n x) i : Int) = signed x i := by
  simp only [naturalOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have hm (j : Nat) (hj : j ≤ i) : lane (zeroVec n) j ≤ lane x j :=
    lane_le (Nat.lt_of_le_of_lt hj hi) h.1.2
  rw [natural,lane_sub hm h.2,Int.natCast_sub (hm i (Nat.le_refl _)),zeroVec,
    lane_shift hi (by decide +kernel)]
  rfl

def mulDivOK (n : Nat) (a b c q : Number) :=
  a.ok && b.ok && c.ok && q.ok && naturalOK n a.bits && naturalOK n b.bits &&
    naturalOK n c.bits && naturalOK n q.bits &&
    bounded n 60 (natural n a.bits) && bounded n 60 (natural n b.bits) &&
    quotient n (multiply n (natural n a.bits) (natural n b.bits)) (natural n c.bits) (natural n q.bits)

def mulDiv (n : Nat) (a b c q : Number) := Newton.guardCheck (mulDivOK n a b c q) q

theorem mulDiv_correct {a b c : Number} {f g h : Nat → Int}
    (ha : Number.Models n a f) (hb : Number.Models n b g) (hc : Number.Models n c h) (q : Number) :
    Number.Models n (mulDiv n a b c q) (fun i => f i * g i / h i) := by
  refine Newton.guardCheck_correct ?_
  intro H _ i hi
  simp only [mulDivOK,Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a0,b0⟩,c0⟩,_⟩,a1⟩,b1⟩,c1⟩,q1⟩,x⟩,y⟩,z⟩ := H
  have he := lane_quotient hi z
  rw [lane_multiply hi x y] at he
  dsimp only
  rw [← ha a0 i hi,← hb b0 i hi,← hc c0 i hi]
  unfold Number.get
  rw [← unsigned_natural hi a1,← unsigned_natural hi b1,← unsigned_natural hi c1,
    ← unsigned_natural hi q1,← he,Int.natCast_ediv,Int.natCast_mul]

structure Widths where
  dr : Number
  da : Number
  dh : Number
  dw : Number

def Widths.idx (w : Widths) (i : Nat) : Coord :=
  if w.dr.get i ≥ w.da.get i && w.dr.get i ≥ w.dh.get i && w.dr.get i ≥ w.dw.get i then .r
  else if w.da.get i ≥ w.dh.get i && w.da.get i ≥ w.dw.get i then .a
  else if w.dh.get i ≥ w.dw.get i then .k else .b

def Widths.ok (w : Widths) := w.dr.ok && w.da.ok && w.dh.ok && w.dw.ok

def widths (n : Nat) (j : Kind) (b : Cubes) (x y : Number) : Widths :=
  let dw := if j.pre then Interval.span n b.b else Number.lit n 0
  let u := Number.lit n unit
  let t := Number.hi n (Number.lit n (unit*4/5)) b.k.u
  let dh := mulDiv n u (Interval.span n b.k) t x
  let f := Number.lo n u (Number.add n (Number.mul n b.k.u b.a.u) (Number.lit n (3*unit/100)))
  let da := mulDiv n (Interval.span n b.a) f b.a.l y
  ⟨Interval.span n b.r,da,dh,dw⟩

theorem widths_correct {b : Cubes} {f : Nat → Cube} {j : Kind} {x y : Number}
    (hb : b.Valid n f) (h : (widths n j b x y).ok = true) :
    ∀ i < n, (widths n j b x y).idx i = splitCoord j (f i) := by
  have hdw : Number.Models n (widths n j b x y).dw
      (fun i => if j.pre then (f i).b.width else 0) := by
    cases j with
    | small | long => exact hb.b.2.sub hb.b.1
    | post => exact Number.literal n 0
  have hu := Number.literal n unit
  have ht := (Number.literal n (unit*4/5)).hi hb.k.2
  have hdh := mulDiv_correct hu (hb.k.2.sub hb.k.1) ht x
  have hf := hu.lo ((hb.k.2.mul hb.a.2).add (Number.literal n (3*unit/100)))
  have hda := mulDiv_correct (hb.a.2.sub hb.a.1) hf hb.a.1 y
  have hdr := hb.r.2.sub hb.r.1
  simp only [Widths.ok,Bool.and_eq_true] at h
  intro i hi
  have hr : (widths n j b x y).dr.get i = (f i).r.width := hdr h.1.1.1 i hi
  have ha : (widths n j b x y).da.get i =
      (f i).a.width * min unit ((f i).k.hi*(f i).a.hi/unit+3*unit/100) / (f i).a.lo :=
    hda h.1.1.2 i hi
  have hm : (widths n j b x y).dh.get i =
      unit*(f i).k.width/max (unit*4/5) (f i).k.hi := hdh h.1.2 i hi
  rw [Widths.idx,hr,ha,hm,hdw h.2 i hi]
  rfl

def Interval.lower (n : Nat) (b : Interval) := Interval.mk b.l (Interval.center n b)
def Interval.upper (n : Nat) (b : Interval) := Interval.mk (Interval.center n b) b.u

theorem Interval.Represents.lower {b : Interval} {f : Nat → B} (h : Represents n b f) :
    Represents n (Interval.lower n b) (fun i => (f i).lower) := pairEnds h.1 (h.1.midpoint h.2)
theorem Interval.Represents.upper {b : Interval} {f : Nat → B} (h : Represents n b f) :
    Represents n (Interval.upper n b) (fun i => (f i).upper) := pairEnds (h.1.midpoint h.2) h.2

def halves (n : Nat) (b : Cubes) : Coord → Cubes × Cubes
  | .r => ({b with r := Interval.lower n b.r},{b with r := Interval.upper n b.r})
  | .a => ({b with a := Interval.lower n b.a},{b with a := Interval.upper n b.a})
  | .k => ({b with k := Interval.lower n b.k},{b with k := Interval.upper n b.k})
  | .b => ({b with b := Interval.lower n b.b},{b with b := Interval.upper n b.b})

theorem makeCubes {a b c d : Interval} {f g h k : Nat → B}
    (ha : Interval.Represents n a f) (hb : Interval.Represents n b g)
    (hc : Interval.Represents n c h) (hd : Interval.Represents n d k) :
    (Cubes.mk a b c d).Valid n (fun i => ⟨f i,g i,h i,k i⟩) := ⟨ha,hb,hc,hd⟩

theorem halves_correct {b : Cubes} {f : Nat → Cube} (hb : b.Valid n f) (d : Coord) :
    (halves n b d).1.Valid n (fun i => (split (f i) d).1) ∧
    (halves n b d).2.Valid n (fun i => (split (f i) d).2) := by
  cases d with
  | r => exact ⟨makeCubes hb.r.lower hb.a hb.k hb.b,makeCubes hb.r.upper hb.a hb.k hb.b⟩
  | a => exact ⟨makeCubes hb.r hb.a.lower hb.k hb.b,makeCubes hb.r hb.a.upper hb.k hb.b⟩
  | k => exact ⟨makeCubes hb.r hb.a hb.k.lower hb.b,makeCubes hb.r hb.a hb.k.upper hb.b⟩
  | b => exact ⟨makeCubes hb.r hb.a hb.k hb.b.lower,makeCubes hb.r hb.a hb.k hb.b.upper⟩

end FreeOrder.FullInfo.Packed
