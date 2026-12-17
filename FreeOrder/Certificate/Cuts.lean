import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr


/-!
# The finite sliding-block argument

A schedule is a list of starts in the remaining mass at each step, in the
order of the tasks. The cumulative price after extraction is defined by
the same deletion rule as in the proof. A marginal price may jump.

Only the least-upper-bound property connects this result to analysis.
It is an explicit hypothesis, not an additional axiom.
-/

namespace Prophet.Sliding

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The least-upper-bound property for a complete ordered field. -/
def HasSuprema (K : Type*) [LE K] : Prop :=
  ∀ A : K → Prop, (∃ x, A x) → (∃ y, ∀ x, A x → x ≤ y) →
    ∃ s, (∀ x, A x → x ≤ s) ∧ ∀ y, (∀ x, A x → x ≤ y) → s ≤ y

/-- A nonnegative marginal price at most three sandwiches every secant.
The endpoint convention at a jump may be chosen anywhere in the jump. -/
structure Market (P p : K → K) (m : K) : Prop where
  zero : P 0 = 0
  bound : ∀ x, 0 ≤ x → x ≤ m → 0 ≤ p x ∧ p x ≤ 3
  mono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ m → p x ≤ p y
  sec : ∀ x y, 0 ≤ x → x ≤ y → y ≤ m →
    p x * (y-x) ≤ P y-P x ∧ P y-P x ≤ p y * (y-x)

/-- Price of the next block of size b starting at x. -/
def fee (P : K → K) (b x : K) := P (x+b)-P x

/-- Removing a block at s and closing the gap. -/
def cut (P : K → K) (b s x : K) :=
  if x ≤ s then P x else P (x+b) - fee P b s

def leftPrice (p : K → K) (b s x : K) :=
  if x ≤ s then p x else p (x+b)

/-- Exactly the conditions needed at a rightmost affordable block. -/
structure Rightmost (P : K → K) (m b c s : K) : Prop where
  start : 0 ≤ s
  stop : s ≤ m
  affordable : fee P b s ≤ c*b
  last : ∀ x, 0 ≤ x → x ≤ m → fee P b x ≤ c*b → x ≤ s

variable {P p : K → K} {m b c s : K}

/-- The bound used to take a supremum of allowed starts. -/
theorem shift_bound (hp : Market P p (b+m)) (hb : 0 < b)
    (x y : K) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ m) :
    fee P b y - fee P b x ≤ 3*(y-x) := by
  have hy' : y+b ≤ b+m := by linarith only [hy]
  have hx' : 0 ≤ x+b := add_nonneg hx hb.le
  have h1 := (hp.sec (x+b) (y+b) hx' (by gcongr) hy').2
  have h2 := (hp.sec x y hx hxy (by linarith only [hy,hb])).1
  have h3 := (hp.bound (y+b) (by linarith only [hxy,hx']) hy').2
  have h4 := (hp.bound x hx (by linarith only [hxy,hy,hb])).1
  unfold fee
  linarith only [h1, h2, mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hxy),
    mul_nonneg h4 (sub_nonneg.mpr hxy)]

/-- Existence of a rightmost affordable block, including a zero residual length. -/
theorem rightmost_exists (hK : HasSuprema K) (hp : Market P p (b+m))
    (hb : 0 < b) (hm : 0 ≤ m) (hfit : P b ≤ c*b) :
    ∃ s, Rightmost P m b c s := by
  let A (x : K) := 0 ≤ x ∧ x ≤ m ∧ fee P b x ≤ c*b
  have ha : A 0 := ⟨le_rfl,hm,by simpa only [fee,zero_add,hp.zero,sub_zero] using hfit⟩
  obtain ⟨s, hu, hl⟩ := hK A ⟨0,ha⟩ ⟨m,fun _ h => h.2.1⟩
  have hs : 0 ≤ s := hu 0 ha
  have hsm : s ≤ m := hl m (fun _ h => h.2.1)
  refine ⟨s,hs,hsm,?_,fun x hx hx' hf => hu x ⟨hx,hx',hf⟩⟩
  by_contra! h
  have ht : s ≤ s-(fee P b s-c*b)/3 := by
    apply hl
    intro x hx
    linarith only [hx.2.2, shift_bound hp hb x s hx.1 (hu x hx) hsm]
  linarith only [ht,h]

/-- If the rightmost block is not final then its full budget is spent. -/
theorem tight (hp : Market P p (b+m)) (hb : 0 < b)
    (hr : Rightmost P m b c s) (hsm : s < m) : fee P b s = c*b := by
  apply le_antisymm hr.affordable
  by_contra! h
  let y := min m (s+(c*b-fee P b s)/3)
  have hsy : s < y := lt_min hsm (by linarith only [h])
  have hym : y ≤ m := min_le_left _ _
  have he : fee P b y ≤ c*b := by
    have hy : y ≤ s+(c*b-fee P b s)/3 := min_le_right _ _
    linarith only [hy, shift_bound hp hb s y hr.start hsy.le hym]
  exact (not_le.mpr hsy) (hr.last y (hr.start.trans hsy.le) hym he)

/-- Closing a gap preserves the marginal and secant bounds. -/
theorem cut_market (hp : Market P p (b+m)) (hb : 0 < b)
    (hs : 0 ≤ s) (hsm : s ≤ m) : Market (cut P b s) (leftPrice p b s) m := by
  constructor
  · simpa only [cut, if_pos hs] using hp.zero
  · intro x hx hxm
    unfold leftPrice
    split
    · exact hp.bound x hx (by linarith only [hxm,hb])
    · exact hp.bound (x+b) (add_nonneg hx hb.le) (by linarith only [hxm])
  · intro x y hx hxy hym
    by_cases hy : y ≤ s
    · rw [leftPrice, leftPrice, if_pos hy, if_pos (hxy.trans hy)]
      exact hp.mono x y hx hxy (by linarith only [hym,hb])
    · by_cases h : x ≤ s
      · rw [leftPrice, leftPrice, if_neg hy, if_pos h]
        exact hp.mono x (y+b) hx (by linarith only [hxy,hb]) (by linarith only [hym])
      · rw [leftPrice, leftPrice, if_neg hy, if_neg h]
        exact hp.mono (x+b) (y+b) (add_nonneg hx hb.le) (by gcongr) (by linarith only [hym])
  · intro x y hx hxy hym
    have hmax : y+b ≤ b+m := by linarith only [hym]
    by_cases hy : y ≤ s
    · simp only [leftPrice,cut,if_pos hy,if_pos (hxy.trans hy)]
      exact hp.sec x y hx hxy (by linarith only [hym,hb])
    · by_cases h : x ≤ s
      · simp only [leftPrice,cut,if_neg hy,if_pos h,fee]
        have hsy : s+b ≤ y+b := add_le_add_left (le_of_not_ge hy) _
        have h1 := hp.sec x s hx h (by linarith only [hb,hsm])
        have h2 := hp.sec (s+b) (y+b) (add_nonneg hs hb.le) hsy hmax
        have h3 := hp.mono x (s+b) hx (by linarith only [h,hb]) (hsy.trans hmax)
        have h4 := hp.mono s (y+b) hs (by linarith only [hsy,hb]) hmax
        constructor
        · linarith only [h1.1,h2.1,mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hsy)]
        · linarith only [h1.2,h2.2,mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr h)]
      · simp only [leftPrice,cut,if_neg hy,if_neg h]
        have h2 := hp.sec (x+b) (y+b) (add_nonneg hx hb.le) (by gcongr) hmax
        constructor <;> linarith only [h2.1,h2.2]

/-- A task is a pair of length and budget per unit. -/
abbrev Task (K : Type*) := K × K

def mass : List (Task K) → K
  | [] => 0
  | j :: l => j.1 + mass l

def funds : List (Task K) → K
  | [] => 0
  | j :: l => j.2*j.1 + funds l

def OrderedFrom (a : K) : List (Task K) → Prop
  | [] => True
  | j :: l => 0 < j.1 ∧ a ≤ j.2 ∧ OrderedFrom j.2 l

/-- Initial budget test, including the empty and full prefixes. -/
def Fits (P : K → K) (l : List (Task K)) : Prop :=
  ∀ u v : List (Task K), l = u ++ v → P (mass u) ≤ funds u

/-- A schedule is fully determined by its recursive list of block starts. -/
inductive Serves : (K → K) → List (Task K) → List K → Prop where
  | empty (P : K → K) : Serves P [] []
  | step (P : K → K) (j : Task K) (l : List (Task K)) (s : K) (ss : List K) :
    Rightmost P (mass l) j.1 j.2 s → Serves (cut P j.1 s) l ss →
    Serves P (j :: l) (s :: ss)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mass_append (u v : List (Task K)) : mass (u ++ v) = mass u + mass v := by
  induction u with
  | nil => simp only [List.nil_append,mass,zero_add]
  | cons j l ih => simp only [List.cons_append,mass,ih,add_assoc]

theorem ordered_bounds {l : List (Task K)} (h : OrderedFrom c l) :
    0 ≤ mass l ∧ c * mass l ≤ funds l := by
  induction l generalizing c with
  | nil => simp only [mass,funds,mul_zero,le_refl,and_self]
  | cons j l ih =>
    obtain ⟨h1,h2,h3⟩ := h
    have hr := ih h3
    constructor
    · exact add_nonneg h1.le hr.1
    · simp only [funds,mass]
      linarith only [hr.2,mul_le_mul_of_nonneg_right h2 (add_nonneg h1.le hr.1)]

omit [IsStrictOrderedRing K] in
theorem ordered_left {u v : List (Task K)} (h : OrderedFrom c (u ++ v)) :
    OrderedFrom c u := by
  induction u generalizing c with
  | nil => exact trivial
  | cons j u ih =>
    simp only [List.cons_append,OrderedFrom] at h
    exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem mass_prefix {u v : List (Task K)} (h : OrderedFrom c (u ++ v)) :
    mass u ≤ mass (u ++ v) := by
  induction u generalizing c with
  | nil => exact (ordered_bounds h).1
  | cons j u ih =>
    simp only [List.cons_append,OrderedFrom] at h
    simp only [List.cons_append,mass]
    exact add_le_add (le_refl _) (ih h.2.2)

/-- The common induction step, also valid when the extracted block is
slightly over budget. No later prefix loses any of its entitlement. -/
theorem fits_cut {l : List (Task K)}
    (hp : Market P p (b + mass l)) (hb : 0 < b)
    (ho : OrderedFrom c l) (hf : Fits P ((b,c) :: l))
    (hsm : s ≤ mass l)
    (hearly : p s ≤ c)
    (hexact : s < mass l → c*b ≤ fee P b s) :
    Fits (cut P b s) l := by
  intro u v h
  subst l
  have h1 := ordered_bounds (ordered_left ho)
  have h2 := mass_prefix ho
  by_cases h3 : mass u ≤ s
  · rw [cut,if_pos h3]
    have h4 := hp.mono (mass u) s h1.1 h3 (by linarith only [hsm,hb])
    have h5 := (hp.sec 0 (mass u) le_rfl h1.1 (by linarith only [h2,hb])).2
    linarith only [hp.zero,h5,h1.2,mul_le_mul_of_nonneg_right (h4.trans hearly) h1.1]
  · rw [cut,if_neg h3]
    have h6 := hexact (lt_of_lt_of_le (lt_of_not_ge h3) h2)
    have h7 := hf ((b,c)::u) v rfl
    simp only [mass,funds] at h7
    rw [add_comm (mass u) b]
    linarith only [h6,h7]

/-- Every finite ordered list passing all prefix tests has a complete
schedule of rightmost affordable blocks in the packed remainder. -/
theorem schedule {a : K} {l : List (Task K)} (hK : HasSuprema K)
    (hp : Market P p (mass l)) (ho : OrderedFrom a l) (hf : Fits P l) :
    ∃ starts, Serves P l starts := by
  induction l generalizing a P p with
  | nil => exact ⟨[],Serves.empty _⟩
  | cons j l ih =>
    obtain ⟨b,c⟩ := j
    change Market P p (b + mass l) at hp
    change 0 < b ∧ a ≤ c ∧ OrderedFrom c l at ho
    have hfit := hf [(b,c)] l rfl
    simp only [mass,funds,add_zero] at hfit
    obtain ⟨s,hr⟩ := rightmost_exists hK hp ho.1 (ordered_bounds ho.2.2).1 hfit
    have hs : p s ≤ c := by
      have h1 := (hp.sec s (s+b) hr.start (by linarith only [ho.1])
           (by linarith only [hr.stop])).1
      apply (mul_le_mul_iff_left₀ ho.1).mp
      have h2 := hr.affordable
      unfold fee at h2
      linarith only [h1,h2]
    have hfit' := fits_cut hp ho.1 ho.2.2 hf hr.stop hs
      (fun hx => (tight hp ho.1 hr hx).ge)
    obtain ⟨ss,hss⟩ := ih (cut_market hp ho.1 hr.start hr.stop) ho.2.2 hfit'
    exact ⟨s::ss,Serves.step P (b,c) l s ss hr hss⟩



/-- Tolerance variant used for the rational algorithm. The curvature
inequality for the given analytic price and the actual location of a
qualified rational start remain separate from this lemma. -/
theorem tolerant_step {l : List (Task K)} (θ ε : K)
    (hp : Market P p (b + mass l)) (hb : 0 < b)
    (ho : OrderedFrom c l) (hf : Fits P ((b,c) :: l))
    (hs : 0 ≤ s) (hsm : s ≤ mass l)
    (hθ : θ ≤ b/8) (he : θ ≤ ε)
    (hslope : (p s + b/4)*b ≤ fee P b s)
    (hpaid : fee P b s ≤ (c+θ)*b)
    (hlo : s = mass l ∨ c*b ≤ fee P b s) :
    Market (cut P b s) (leftPrice p b s) (mass l) ∧
    Fits (cut P b s) l ∧ fee P b s ≤ (c+ε)*b := by
  have hprice : p s + b/4 ≤ c + θ :=
    (mul_le_mul_iff_left₀ hb).mp (hslope.trans hpaid)
  have hearly : p s ≤ c := by linarith only [hθ,hb,hprice]
  have hexact : s < mass l → c*b ≤ fee P b s := fun h => hlo.resolve_left h.ne
  exact ⟨cut_market hp hb hs hsm, fits_cut hp hb ho hf hsm hearly hexact,
    hpaid.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl c) he) hb.le)⟩

end Prophet.Sliding
