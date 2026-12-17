import FreeOrder.FullInfo.PackedNewton

/-! The lower end of the squared discount decreases along the table.
Consequently two adjacent values certify the result of all seventeen
binary decisions, even on a plateau. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle LargeSegments Sparse

namespace Cutoff
variable {c : Nat → Sample}

def Regular (c : Nat → Sample) :=
  (c 0).exp = C 1 ∧
  (∀ i < emax, (c (i+1)).exp = (c i).exp*pulse.flip) ∧
  (∀ i ≤ emax, (c i).v = (c i).exp.flip.pct)

theorem table_regular : Regular table := by
  rw [exactTable]
  exact ⟨start_exp,fun _ hi => exp_at hi,fun _ hi => sample_v hi⟩

theorem growth {x : B} (hx : unit ≤ x.lo) (ho : Ordered x) : x.hi ≤ (x*pulse.flip).hi := by
  have hu : 0 < unit := by decide +kernel
  rw [mulHi ho (by unfold Ordered;decide +kernel) (by omega) (by decide +kernel)]
  have hs := Int.mul_le_mul_of_nonneg_left (show unit ≤ pulse.flip.hi by decide +kernel)
    (Int.le_trans (Int.le_trans (Int.le_of_lt hu) hx) ho)
  unfold unit at *
  omega

theorem positive (h : Regular c) (i : Nat) (hi : i ≤ emax) :
    unit ≤ (c i).exp.lo ∧ Ordered (c i).exp := by
  induction i with
  | zero =>
    rw [h.1]
    unfold Ordered
    decide +kernel
  | succ i ih =>
    rw [h.2.1 i hi]
    obtain ⟨hl,ho⟩ := ih (by omega)
    exact ⟨(CacheConstruction.vexp_lo hl (Int.le_trans hl ho)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)).1,mul_ordered _ _⟩

theorem exp_mono (h : Regular c) {i j : Nat} (hij : i ≤ j) (hj : j ≤ emax) :
    (c i).exp.hi ≤ (c j).exp.hi := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Int.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he];exact Int.le_refl _
    obtain ⟨hl,ho⟩ := positive h j (by omega)
    rw [h.2.1 j hj]
    exact Int.le_trans (ih (by omega) (by omega)) (growth hl ho)

theorem inverse_order {x y : Int} (hx : 0 < x) (hy : x ≤ y) :
    unit*unit/y ≤ unit*unit/x := by
  have hp := Int.le_trans hx hy
  have hz : 0 ≤ unit*unit/y := Int.ediv_nonneg (by decide +kernel) (by omega)
  apply (Int.le_ediv_iff_mul_le hx).mpr
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hy hz)
    (Int.ediv_mul_le _ (by omega : y ≠ 0))

theorem inverse_facts {e : B} (hl : unit ≤ e.lo) (ho : Ordered e) :
    0 ≤ e.flip.pct.lo ∧ Ordered e.flip.pct ∧ e.flip.pct.lo = unit*unit/e.hi := by
  have hu : 0 < unit := by decide +kernel
  have ha : 0 < e.lo := by omega
  have hb : 0 < e.hi := Int.lt_of_lt_of_le ha ho
  have hq := inverse_order ha ho
  have hp := inverse_order hu (Int.le_trans hl ho)
  have hq' := Int.ediv_mul_le (unit*unit) (by omega : e.lo ≠ 0)
  have hr := Int.ediv_mul_le (-(unit*unit)) (by omega : e.lo ≠ 0)
  have hc : unit*unit/e.lo ≤ -(-(unit*unit)/e.lo) := by
    apply Int.le_of_mul_le_mul_left _ ha
    rw [Int.mul_comm e.lo,Int.mul_comm e.lo,Int.neg_mul]
    omega
  have hh := Int.ediv_nonneg (by decide +kernel : 0 ≤ unit*unit) (Int.le_of_lt hb)
  have he : unit*unit/unit = unit := by decide +kernel
  unfold Ordered B.pct B.flip B.meet
  dsimp only
  omega

theorem square_anti (h : Regular c) {i j : Nat} (hij : i ≤ j) (hj : j ≤ emax) :
    ((c j).v*(c j).v).lo ≤ ((c i).v*(c i).v).lo := by
  obtain ⟨ha,hb⟩ := positive h i (by omega)
  obtain ⟨hu,hv⟩ := positive h j hj
  have hi := exp_mono h hij hj
  have hp : 0 < (c i).exp.hi :=
    Int.lt_of_lt_of_le (by decide +kernel : 0 < unit) (Int.le_trans ha hb)
  obtain ⟨h1,h2,h3⟩ := inverse_facts ha hb
  obtain ⟨h4,h5,h6⟩ := inverse_facts hu hv
  rw [h.2.2 i (by omega),h.2.2 j hj,mulLo h5 h5 h4 h4,mulLo h2 h2 h1 h1]
  have hs : (c j).exp.flip.pct.lo ≤ (c i).exp.flip.pct.lo := by
    rw [h6,h3]; exact inverse_order hp hi
  exact Int.ediv_le_ediv (by decide +kernel) (Int.mul_le_mul hs hs h4 h1)

theorem binary {z : Int} {l u k : Nat} (h : Regular c) (hl : l ≤ k) (hu : k < u)
    (hmax : u ≤ emax) (ha : z < ((c k).v*(c k).v).lo)
    (hb : ((c (k+1)).v*(c (k+1)).v).lo ≤ z)
    (n : Nat) (hw : u-l ≤ 2^n) :
    evalbelowKnot c z l u n = k := by
  induction n generalizing l u with
  | zero => rw [evalbelowKnot]; simp only [Nat.pow_zero] at hw; omega
  | succ n ih =>
    rw [Nat.pow_succ] at hw
    rw [evalbelowKnot]
    let m := (l+u)/2
    by_cases he : m ≤ k
    · have H : evalabove c z m = true :=
        decide_eq_true (Int.lt_of_lt_of_le ha (square_anti h he (by omega)))
      rw [if_pos H]
      exact ih he hu hmax (by unfold m at *;omega)
    · have hle : ((c m).v*(c m).v).lo ≤ z :=
        Int.le_trans (square_anti h (by omega : k+1 ≤ m) (by unfold m;omega)) hb
      have H : ¬evalabove c z m = true := by
        simp only [evalabove,decide_eq_true_eq];omega
      rw [if_neg H]
      exact ih hl (by omega) (by omega) (by omega)

theorem at_index {z : Int} {k : Nat} (h : Regular c) (hk : k < Cert.stop)
    (ha : z < ((c k).v*(c k).v).lo)
    (hb : ((c (k+1)).v*(c (k+1)).v).lo ≤ z) :
    evalcutoff c z = if unit ≤ z then 0 else knot k := by
  have he := binary (l:=0) h (Nat.zero_le _) hk (by decide +kernel) ha hb 17 (by decide +kernel)
  have hf : evalabove c z k = true := decide_eq_true ha
  simp only [evalcutoff,he,hf,decide_eq_true (Nat.le_of_lt hk),Bool.and_self,ite_true]

theorem clipped {z : Int} {k : Nat} (h : Regular c) (hk : k < Cert.stop)
    (ha : min z (unit-1) < ((c k).v*(c k).v).lo)
    (hb : ((c (k+1)).v*(c (k+1)).v).lo ≤ min z (unit-1)) :
    evalcutoff c z = if unit ≤ z then 0 else knot k := by
  by_cases h' : unit ≤ z
  · rw [evalcutoff,if_pos h',if_pos h']
  · rw [Int.min_eq_left (show z ≤ unit-1 by omega)] at ha hb
    exact at_index h hk ha hb

def limitArg (n : Nat) (z : Number) := Number.lo n z (Number.lit n (unit-1))

def check (n : Nat) (z k : Number) (a b : Interval) :=
  let t := limitArg n z
  Number.test n k (Number.lit n (knot Cert.stop-1)) &&
    Number.test n (Number.fractional n k) (Number.lit n 0) &&
    Number.test n (Number.lit n 0) (Number.fractional n k) &&
    Number.test n (Number.add n t (Number.lit n 1)) (Interval.mul n a a).l &&
    Number.test n (Interval.mul n b b).l t

def answer (n : Nat) (z k : Number) :=
  Number.choose n (Number.lit n unit) z (Number.lit n 0) k

theorem checked {n : Nat} {z k : Number} {f g : Nat → Int} {a b : Interval}
    (h : Regular c) (hz : Number.Models n z f) (hk : Number.Models n k g)
    (ha : Interval.Represents n a (fun i => (c (index (g i))).v))
    (hb : Interval.Represents n b (fun i => (c (index (g i)+1)).v))
    (hc : check n z k a b = true) :
    Number.Models n (answer n z k) (fun i => evalcutoff c (f i)) := by
  simp only [check,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hs,h1⟩,h2⟩,h3⟩,h4⟩ := hc
  have u := Number.literal n 0
  have ht := hz.lo (Number.literal n (unit-1))
  have hv := u.choose hk (Number.literal n unit) hz
  intro H i hi
  have hmax := hk.test (Number.literal n (knot Cert.stop-1)) hs i hi
  have hle := hk.fractional.test u h1 i hi
  have hge := u.test hk.fractional h2 i hi
  have he := (ht.add (Number.literal n 1)).test (ha.mul ha).1 h3 i hi
  have he' := (hb.mul hb).1.test ht h4 i hi
  have hke : g i = knot (index (g i)) := by omega
  have hl : index (g i) < Cert.stop := by
    unfold knot unit steps at hmax hke
    omega
  refine (hv H i hi).trans ?_
  dsimp only
  rw [clipped h hl he he']
  split <;> first | rfl | exact hke

theorem via_query {n : Nat} {z k : Number} {f : Nat → Int} {w : Source} {q r : Query}
    (hz : Number.Models n z f) (hw : w.Valid n Sample.v)
    (hq : q.checked n w k = true) (hr : r.nextOK n w k = true)
    (hc : check n z k q.value r.value = true) :
    Number.Models n (answer n z k) (fun i => evalcutoff table (f i)) :=
  checked table_regular hz (Number.self n k)
    (Query.apply hw (Number.self n k) hq).1 (Query.next hw (Number.self n k) hr) hc

end Cutoff
end FreeOrder.FullInfo.Packed
