import FreeOrder.FullInfo.Table

/-!
# Kernel proof of the 98,304 slope checks

The generic interval multiplication takes the minimum and maximum
of four endpoint products. Here both endpoints of each relevant input
are nonnegative, so a product of lower and a product of upper bounds
suffice. The last subtraction is allowed to be negative. For that
product only an upper bound on the second factor is needed.

Each block gives the incoming and outgoing bounds for 512 consecutive
grid steps. Their arithmetic and the links between consecutive blocks
are proved below. No array of proposed values or external evaluation
is trusted.
-/

namespace FreeOrder.FullInfo
open Cert Cert.B TableConstruction
namespace Slope

def scale : Nat := 1099511627776
def ceilD (p q : Nat) : Nat :=
  match p with
  | 0 => 0
  | n+1 => n/q+1

def loP (a b : Nat) := a*b/scale
def hiP (a b : Nat) := ceilD (a*b) scale
def d0 : Nat := pulse.lo.toNat
def d1 : Nat := pulse.hi.toNat
def h0 : Nat := alpha.lo.toNat

def checkSlope (i v0 v1 : Nat) : Bool :=
  let vm := if i+1 = stop then 0 else v1
  let x := loP (i*268435456) vm
  let X := hiP ((i+1)*268435456) v0
  let z := h0 + (vm+x)
  let H := ceilD (scale*scale) z
  let a := hiP H H
  let b := hiP X X
  let d := hiP v0 (a-tau.lo.toNat) + hiP (hiP (2*scale) b) (hiP a H)
  decide (d ≤ (rat 64 100).lo.toNat)

/-- Forward induction carrying only natural-number enclosures. -/
def chain : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, a,b,c,d => a == c && b == d
  | n+1,i,a,b,c,d =>
    let va := loP d0 a
    let vb := hiP d1 b
    decide (vb ≤ scale) && decide (vb ≤ b) && decide (va ≤ b) && decide (va ≤ a) && checkSlope i b va && chain n (i+1) va vb c d

theorem ceilD_cast (x y : Nat) (hy : 0 < y) :
    ((ceilD x y : Nat) : Int) = - (-(x:Int)/(y:Int)) := by
  cases y with
  | zero => omega
  | succ y =>
    cases x with
    | zero => simp [ceilD]
    | succ x => rfl

structure Bounds (q : B) (a b : Nat) : Prop where
  ll : (a:Int) ≤ q.lo
  lu : q.lo ≤ (b:Int)
  hl : (a:Int) ≤ q.hi
  hu : q.hi ≤ (b:Int)

theorem Bounds.order {q : B} {a b : Nat} (h : Bounds q a b) : a ≤ b := by
  exact Int.ofNat_le.mp (Int.le_trans h.ll h.lu)

theorem Bounds.right {q : B} {a b : Nat} (h : Bounds q a b) : Bounds q 0 b :=
  ⟨by have := h.ll; omega, h.lu, by have := h.hl; omega, h.hu⟩

theorem product_bounds {q r : B} {a b c d : Nat} (hq : Bounds q a b) (hr : Bounds r c d) :
    Bounds (q*r) (loP a c) (hiP b d) := by
  have unit_cast : (scale : Int) = unit := rfl
  have P : 0 < unit := by decide +kernel
  have low : ((loP a c : Nat) : Int) = (a:Int)*c / unit := by
    rw [loP,Int.natCast_ediv,Int.natCast_mul,unit_cast]
  have high : ((hiP b d : Nat) : Int) = -(-((b:Int)*d) / unit) := by
    rw [hiP,ceilD_cast _ _ (by decide +kernel),Int.natCast_mul,unit_cast]
  have bm {l u : Int} (hl : (a:Int) ≤ l) (hu : l ≤ b)
      (hp : (c:Int) ≤ u) (hz : u ≤ d) :
      (a:Int)*c ≤ l*u ∧ l*u ≤ (b:Int)*d :=
    ⟨Int.mul_le_mul hl hp (by omega) (by omega), Int.mul_le_mul hu hz (by omega) (by omega)⟩
  have t := bm hq.ll hq.lu hr.ll hr.lu
  have u := bm hq.ll hq.lu hr.hl hr.hu
  have v := bm hq.hl hq.hu hr.ll hr.lu
  have w := bm hq.hl hq.hu hr.hl hr.hu
  have lower : (a:Int)*c ≤ min (min (q.lo*r.lo) (q.lo*r.hi)) (min (q.hi*r.lo) (q.hi*r.hi)) :=
    Int.le_min.mpr ⟨Int.le_min.mpr ⟨t.1,u.1⟩,Int.le_min.mpr ⟨v.1,w.1⟩⟩
  have upper : max (max (q.lo*r.lo) (q.lo*r.hi)) (max (q.hi*r.lo) (q.hi*r.hi)) ≤ (b:Int)*d :=
    Int.max_le.mpr ⟨Int.max_le.mpr ⟨t.2,u.2⟩,Int.max_le.mpr ⟨v.2,w.2⟩⟩
  have between (s z : Int) (h : s ≤ z) : s/unit ≤ -(-z/unit) := by
    have aux := Int.ediv_mul_le s (show unit ≠ 0 by omega)
    have aux' := Int.ediv_mul_le (-z) (show unit ≠ 0 by omega)
    unfold unit at *
    omega
  have mid : (q*r).lo ≤ (q*r).hi := by
    apply between
    exact Int.le_trans (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _)) (Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _))
  have left : ((loP a c : Nat) : Int) ≤ (q*r).lo := by
    rw [low]
    exact Int.ediv_le_ediv P lower
  have right : (q*r).hi ≤ ((hiP b d : Nat) : Int) := by
    rw [high]
    exact Int.neg_le_neg (Int.ediv_le_ediv P (Int.neg_le_neg upper))
  exact ⟨left,Int.le_trans mid right,Int.le_trans left mid,right⟩

theorem Bounds.add {q r : B} {a b c d : Nat} (hq : Bounds q a b) (hr : Bounds r c d) :
    Bounds (q+r) (a+c) (b+d) := by
  obtain ⟨h1,h2,h3,h4⟩ := hq
  obtain ⟨h5,h6,h7,h8⟩ := hr
  change Bounds (B.add q r) _ _
  constructor <;> simp only [B.add] <;> omega

theorem Bounds.recip {q : B} {a b : Nat} (hq : Bounds q a b) (ha : 0 < a) :
    Bounds q.recip 0 (ceilD (scale*scale) a) := by
  obtain ⟨h1,h2,h3,h4⟩ := hq
  have hl : 0 < q.lo := by omega
  have hh : 0 < q.hi := by omega
  have eu : ((scale*scale : Nat) : Int) = unit*unit := rfl
  have na : 0 < (a:Int) := by omega
  have nu : 0 < unit*unit := by decide +kernel
  have main (z : Int) (hz : (a:Int) ≤ z) :
      -( -(unit*unit) / z) ≤ (ceilD (scale*scale) a : Int) := by
    rw [ceilD_cast _ _ ha, eu]
    apply Int.neg_le_neg
    have h : -(unit*unit)/(a:Int) ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg (by omega) na
    exact (Int.le_ediv_iff_mul_le (by omega : 0 < z)).mpr
      (Int.le_trans (Int.mul_le_mul_of_nonpos_left h hz)
        (Int.ediv_mul_le (-(unit*unit)) (by omega : (a:Int) ≠ 0)))
  have cmp : unit*unit/q.hi ≤ - (-(unit*unit)/q.hi) := by
    have h := Int.ediv_mul_le (unit*unit) (by omega : q.hi ≠ 0)
    have t := Int.ediv_mul_le (-(unit*unit)) (by omega : q.hi ≠ 0)
    apply Classical.byContradiction
    intro hh'
    have hm := Int.mul_lt_mul_of_pos_right (Int.lt_of_not_ge hh') hh
    rw [Int.neg_mul] at hm
    omega
  simp only [B.recip, if_pos hl, B.flip]
  refine ⟨Int.ediv_nonneg (by omega) (by omega), Int.le_trans cmp (main _ h3), ?_, main _ h1⟩
  have h := Int.ediv_nonpos_of_nonpos_of_neg (by omega : -(unit*unit) ≤ 0) hl
  change 0 ≤ -(-(unit*unit) / q.lo)
  omega

theorem Bounds.product_upper {q r : B} {a b d : Nat} (hq : Bounds q a b)
    (hr₁ : r.lo ≤ (d:Int)) (hr₂ : r.hi ≤ (d:Int)) :
    (q*r).hi ≤ (hiP b d : Int) := by
  have P : 0 < unit := by decide +kernel
  have high : ((hiP b d : Nat) : Int) = -(-((b:Int)*d) / unit) := by
    rw [hiP,ceilD_cast _ _ (by decide +kernel),Int.natCast_mul]
    rfl
  have h (x y : Int) (hx : (a:Int) ≤ x) (hx' : x ≤ b) (hy : y ≤ d) :
      x*y ≤ (b:Int)*d :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hy (by omega))
      (Int.mul_le_mul_of_nonneg_right hx' (by omega))
  rw [high]
  exact Int.neg_le_neg (Int.ediv_le_ediv P (Int.neg_le_neg (Int.max_le.mpr
    ⟨Int.max_le.mpr ⟨h _ _ hq.ll hq.lu hr₁, h _ _ hq.ll hq.lu hr₂⟩,
      Int.max_le.mpr ⟨h _ _ hq.hl hq.hu hr₁, h _ _ hq.hl hq.hu hr₂⟩⟩)))

theorem update_bounds {v : B} {a b : Nat} (hv : Bounds v a b)
    (hb : hiP d1 b ≤ scale) : Bounds (updateV v) (loP d0 a) (hiP d1 b) := by
  have p : Bounds pulse d0 d1 := by constructor <;> decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := product_bounds p hv
  have us : (scale:Int) = unit := rfl
  change Bounds (B.meet ⟨0,unit⟩ (pulse*v)) _ _
  constructor <;> simp only [B.meet] <;> omega

theorem rank_bounds (i : Nat) :
    Bounds (Band.rank ⟨i,i+1⟩) (i*268435456) ((i+1)*268435456) := by
  have hk (j : Nat) : knot j = ((j*268435456 : Nat) : Int) := by
    rw [Int.natCast_mul]
    rfl
  unfold Band.rank
  simp only [hk]
  constructor <;> simp only <;> omega

/-- A successful upper-endpoint test proves the original interval test. -/
theorem slope_sound (i : Nat) (q : B) (a b : Nat) (hq : Bounds q a b)
    (h : checkSlope i b a = true) (hfinal : i+1 = stop → a = 0) :
    let r := Band.rank ⟨i,i+1⟩
    let rv := r*q
    let H := (alpha+(q+rv)).recip
    let diff := q*(H*H-tau) + C 2*(rv*rv)*(H*H*H)
    diff.hi ≤ (rat 64 100).lo := by
  have aa : Bounds alpha h0 alpha.hi.toNat := by constructor <;> decide +kernel
  have t : Bounds (C 2) (2*scale) (2*scale) := by constructor <;> decide +kernel
  have x := product_bounds (rank_bounds i) hq
  have h0p : 0 < h0 := by decide +kernel
  have hg := (aa.add (hq.add x)).recip (by omega)
  have hh := product_bounds hg hg
  have tt : tau.hi = tau.lo := by decide +kernel
  have tt' : 0 ≤ tau.lo := by decide +kernel
  let H := (alpha+(q+(Band.rank ⟨i,i+1⟩)*q)).recip
  let hu := ceilD (scale*scale) (h0+(a+loP (i*268435456) a))
  have hs := hq.product_upper (r := H*H - tau) (d := hiP hu hu - tau.lo.toNat)
    (by change (H*H).lo - tau.hi ≤ _; rw [tt]; have z : (H*H).lo ≤ (hiP hu hu:Int) := hh.lu; omega)
    (by change (H*H).hi - tau.lo ≤ _; have z : (H*H).hi ≤ (hiP hu hu:Int) := hh.hu; omega)
  have hright := product_bounds (product_bounds t (product_bounds x x)) (product_bounds hh hg)
  have final : (if i+1 = stop then 0 else a) = a := by split <;> simp_all
  simp only [checkSlope, final, decide_eq_true_eq] at h
  dsimp only
  have hleft := hright.hu
  have hrat : 0 ≤ (rat 64 100).lo := by decide +kernel
  exact Int.le_trans (Int.add_le_add hs hleft) (by rw [← Int.natCast_add]; have : ((rat 64 100).lo.toNat:Int) = (rat 64 100).lo := Int.toNat_of_nonneg hrat; exact Int.le_trans (Int.ofNat_le.mpr h) (Int.le_of_eq this))



theorem make_link (i : Nat) (hi : i < stop) :
    (item makeTable (i+1)).v = updateV (item makeTable i).v := by
  rw [make_eq, backward_v,backward_v,forward_link hi]

def validRun (tab : Table) (start len a b c d : Nat) : Prop :=
  Bounds (item tab start).v a b →
    Bounds (item tab (start+len)).v c d ∧
      ∀ j, start ≤ j → j < start+len → slopeTest tab j = true

theorem interpret {tab : Table} (e : ∀ i, i < stop → (item tab (i+1)).v = updateV (item tab i).v) {len start a b c d : Nat} (hs : start+len ≤ stop)
    (test : chain len start a b c d = true) :
    validRun tab start len a b c d := by
  induction len generalizing start a b with
  | zero =>
    simp only [chain, Bool.and_eq_true, beq_iff_eq] at test
    obtain ⟨rfl,rfl⟩ := test
    exact fun h => ⟨h,fun j ha hb => False.elim (by omega)⟩
  | succ len ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨⟨⟨hb,hbound⟩,h1⟩,h2⟩,h3⟩,h4⟩ := test
    intro hold
    have hn := update_bounds hold hb
    rw [← e start (by omega)] at hn
    obtain ⟨hend,hrest⟩ := ih (start:=start+1) (by omega) h4 hn
    rw [show start+1+len = start+(len+1) by omega] at hend hrest
    refine ⟨hend,?_⟩
    intro j hj hj'
    by_cases hje : j = start
    · subst j
      let vm := if start+1 = stop then 0 else loP d0 a
      let v := (Band.mk start (start+1)).disc tab
      have hv : Bounds v vm b := by
        obtain ⟨ha,ha',hs₁,hs₂⟩ := hold
        obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := hn
        unfold v Band.disc
        by_cases hf : start+1 = stop
        · simp only [vm, if_pos hf]
          constructor <;> simp only <;> omega
        · simp only [vm, if_neg hf]
          constructor <;> simp only <;> omega
      have hslope : checkSlope start b vm = true := by
        by_cases hst : start+1 = stop
        · simp only [checkSlope, if_pos hst] at h3 ⊢
          exact h3
        · simp only [vm, if_neg hst]
          exact h3
      exact decide_eq_true (slope_sound start v vm b hv hslope (by intro h; simp only [vm, if_pos h]))
    exact hrest j (by omega) hj'

theorem concatenate {tab : Table} {i k n a b c d e f : Nat}
    (h : validRun tab i k a b c d) (h' : validRun tab (i+k) n c d e f) :
    validRun tab i (k+n) a b e f := by
  intro hp
  obtain ⟨h1,h2⟩ := h hp
  obtain ⟨h3,h4⟩ := h' h1
  rw [Nat.add_assoc] at h3 h4
  refine ⟨h3,?_⟩
  intro j hj hj'
  by_cases hh : j < i+k
  · exact h2 j hj hh
  exact h4 j (by omega) hj'


set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

private theorem block_0 : validRun makeTable 0 512 1099511627776 1099511627776 970315605474 970315607312 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_1 : validRun makeTable 512 512 970315605474 970315607312 856300515979 856300519274 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_2 : validRun makeTable 1024 512 856300515979 856300519274 755682552670 755682557120 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_3 : validRun makeTable 1536 512 755682552670 755682557120 666887511728 666887517056 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_4 : validRun makeTable 2048 512 666887511728 666887517056 588526163149 588526169155 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_5 : validRun makeTable 2560 512 588526163149 588526169155 519372515738 519372522260 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_6 : validRun makeTable 3072 512 519372515738 519372522260 458344636119 458344642985 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_7 : validRun makeTable 3584 512 458344636119 458344642985 404487721387 404487728489 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_8 : validRun makeTable 4096 512 404487721387 404487728489 356959160954 356959168218 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_9 : validRun makeTable 4608 512 356959160954 356959168218 315015353609 315015360932 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_10 : validRun makeTable 5120 512 315015353609 315015360932 278000073535 278000080863 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_11 : validRun makeTable 5632 512 278000073535 278000080863 245334203545 245334210832 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_12 : validRun makeTable 6144 512 245334203545 245334210832 216506674445 216506681667 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_13 : validRun makeTable 6656 512 216506674445 216506681667 191066469323 191066476435 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_14 : validRun makeTable 7168 512 191066469323 191066476435 168615567099 168615574097 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_15 : validRun makeTable 7680 512 168615567099 168615574097 148802715404 148802722294 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_16 : validRun makeTable 8192 512 148802715404 148802722294 131317935168 131317941930 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_17 : validRun makeTable 8704 512 131317935168 131317941930 115887670785 115887677390 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_18 : validRun makeTable 9216 512 115887670785 115887677390 102270510265 102270516718 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_19 : validRun makeTable 9728 512 102270510265 102270516718 90253408292 90253414579 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_20 : validRun makeTable 10240 512 90253408292 90253414579 79648353013 79648359156 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_21 : validRun makeTable 10752 512 79648353013 79648359156 70289424577 70289430582 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_22 : validRun makeTable 11264 512 70289424577 70289430582 62030199227 62030205092 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_23 : validRun makeTable 11776 512 62030199227 62030205092 54741458434 54741464159 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_24 : validRun makeTable 12288 512 54741458434 54741464159 48309167268 48309172863 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_25 : validRun makeTable 12800 512 48309167268 48309172863 42632690232 42632695710 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_26 : validRun makeTable 13312 512 42632690232 42632695710 37623216828 37623222205 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_27 : validRun makeTable 13824 512 37623216828 37623222205 33202372070 33202377351 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_28 : validRun makeTable 14336 512 33202372070 33202377351 29300990265 29300995450 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_29 : validRun makeTable 14848 512 29300990265 29300995450 25858032900 25858038003 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_30 : validRun makeTable 15360 512 25858032900 25858038003 22819633693 22819638702 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_31 : validRun makeTable 15872 512 22819633693 22819638702 20138255804 20138260736 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_32 : validRun makeTable 16384 512 20138255804 20138260736 17771948130 17771952979 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_33 : validRun makeTable 16896 512 17771948130 17771952979 15683688937 15683693712 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_34 : validRun makeTable 17408 512 15683688937 15683693712 13840806671 13840811386 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_35 : validRun makeTable 17920 512 13840806671 13840811386 12214468773 12214473428 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_36 : validRun makeTable 18432 512 12214468773 12214473428 10779230610 10779235214 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_37 : validRun makeTable 18944 512 10779230610 10779235214 9512637373 9512641948 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_38 : validRun makeTable 19456 512 9512637373 9512641948 8394872780 8394877316 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_39 : validRun makeTable 19968 512 8394872780 8394877316 7408448976 7408453479 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_40 : validRun makeTable 20480 512 7408448976 7408453479 6537933035 6537937499 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_41 : validRun makeTable 20992 512 6537933035 6537937499 5769705402 5769709834 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_42 : validRun makeTable 21504 512 5769705402 5769709834 5091746898 5091751292 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_43 : validRun makeTable 22016 512 5091746898 5091751292 4493450624 4493454990 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_44 : validRun makeTable 22528 512 4493450624 4493454990 3965456017 3965460358 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_45 : validRun makeTable 23040 512 3965456017 3965460358 3499502410 3499506731 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_46 : validRun makeTable 23552 512 3499502410 3499506731 3088299796 3088304093 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_47 : validRun makeTable 24064 512 3088299796 3088304093 2725414753 2725419028 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_48 : validRun makeTable 24576 512 2725414753 2725419028 2405169844 2405174106 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_49 : validRun makeTable 25088 512 2405169844 2405174106 2122554696 2122558945 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_50 : validRun makeTable 25600 512 2122554696 2122558945 1873147710 1873151941 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_51 : validRun makeTable 26112 512 1873147710 1873151941 1653046804 1653051019 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_52 : validRun makeTable 26624 512 1653046804 1653051019 1458808448 1458812657 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_53 : validRun makeTable 27136 512 1458808448 1458812657 1287393701 1287397896 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_54 : validRun makeTable 27648 512 1287393701 1287397896 1136120708 1136124892 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_55 : validRun makeTable 28160 512 1136120708 1136124892 1002622746 1002626922 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_56 : validRun makeTable 28672 512 1002622746 1002626922 884811220 884815392 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_57 : validRun makeTable 29184 512 884811220 884815392 780842921 780847085 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_58 : validRun makeTable 29696 512 780842921 780847085 689091222 689095380 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_59 : validRun makeTable 30208 512 689091222 689095380 608120623 608124776 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_60 : validRun makeTable 30720 512 608120623 608124776 536664328 536668476 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_61 : validRun makeTable 31232 512 536664328 536668476 473604364 473608506 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_62 : validRun makeTable 31744 512 473604364 473608506 417954148 417958289 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_63 : validRun makeTable 32256 512 417954148 417958289 368843005 368847141 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_64 : validRun makeTable 32768 512 368843005 368847141 325502565 325506694 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_65 : validRun makeTable 33280 512 325502565 325506694 287254774 287258899 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_66 : validRun makeTable 33792 512 287254774 287258899 253501216 253505335 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_67 : validRun makeTable 34304 512 253501216 253505335 223713803 223717917 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_68 : validRun makeTable 34816 512 223713803 223717917 197426502 197430615 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_69 : validRun makeTable 35328 512 197426502 197430615 174228040 174232153 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_70 : validRun makeTable 35840 512 174228040 174232153 153755473 153759585 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_71 : validRun makeTable 36352 512 153755473 153759585 135688482 135692592 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_72 : validRun makeTable 36864 512 135688482 135692592 119744420 119748529 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_73 : validRun makeTable 37376 512 119744420 119748529 105673838 105677947 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_74 : validRun makeTable 37888 512 105673838 105677947 93256598 93260706 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_75 : validRun makeTable 38400 512 93256598 93260706 82298415 82302520 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_76 : validRun makeTable 38912 512 82298415 82302520 72627857 72631959 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_77 : validRun makeTable 39424 512 72627857 72631959 64093626 64097728 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_78 : validRun makeTable 39936 512 64093626 64097728 56562189 56566291 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_79 : validRun makeTable 40448 512 56562189 56566291 49915731 49919833 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_80 : validRun makeTable 40960 512 49915731 49919833 44050237 44054339 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_81 : validRun makeTable 41472 512 44050237 44054339 38873955 38878056 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_82 : validRun makeTable 41984 512 38873955 38878056 34305904 34310005 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_83 : validRun makeTable 42496 512 34305904 34310005 30274617 30278718 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_84 : validRun makeTable 43008 512 30274617 30278718 26717017 26721118 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_85 : validRun makeTable 43520 512 26717017 26721118 23577448 23581549 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_86 : validRun makeTable 44032 512 23577448 23581549 20806780 20810881 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_87 : validRun makeTable 44544 512 20806780 20810881 18361681 18365781 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_88 : validRun makeTable 45056 512 18361681 18365781 16203859 16207959 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_89 : validRun makeTable 45568 512 16203859 16207959 14299615 14303715 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_90 : validRun makeTable 46080 512 14299615 14303715 12619127 12623227 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_91 : validRun makeTable 46592 512 12619127 12623227 11136101 11140200 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_92 : validRun makeTable 47104 512 11136101 11140200 9827334 9831433 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_93 : validRun makeTable 47616 512 9827334 9831433 8672354 8676452 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_94 : validRun makeTable 48128 512 8672354 8676452 7653092 7657190 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_95 : validRun makeTable 48640 512 7653092 7657190 6753589 6757687 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_96 : validRun makeTable 49152 512 6753589 6757687 5959779 5963877 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_97 : validRun makeTable 49664 512 5959779 5963877 5259234 5263331 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_98 : validRun makeTable 50176 512 5259234 5263331 4641015 4645112 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_99 : validRun makeTable 50688 512 4641015 4645112 4095446 4099543 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_100 : validRun makeTable 51200 512 4095446 4099543 3613974 3618071 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_101 : validRun makeTable 51712 512 3613974 3618071 3189081 3193178 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_102 : validRun makeTable 52224 512 3189081 3193178 2814112 2818209 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_103 : validRun makeTable 52736 512 2814112 2818209 2483208 2487305 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_104 : validRun makeTable 53248 512 2483208 2487305 2191186 2195283 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_105 : validRun makeTable 53760 512 2191186 2195283 1933469 1937566 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_106 : validRun makeTable 54272 512 1933469 1937566 1706042 1710139 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_107 : validRun makeTable 54784 512 1706042 1710139 1505336 1509432 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_108 : validRun makeTable 55296 512 1505336 1509432 1328215 1332311 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_109 : validRun makeTable 55808 512 1328215 1332311 1171902 1175998 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_110 : validRun makeTable 56320 512 1171902 1175998 1033957 1038053 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_111 : validRun makeTable 56832 512 1033957 1038053 912226 916322 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_112 : validRun makeTable 57344 512 912226 916322 804795 808891 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_113 : validRun makeTable 57856 512 804795 808891 709988 714084 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_114 : validRun makeTable 58368 512 709988 714084 626320 630416 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_115 : validRun makeTable 58880 512 626320 630416 552487 556583 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_116 : validRun makeTable 59392 512 552487 556583 487326 491422 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_117 : validRun makeTable 59904 512 487326 491422 429823 433919 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_118 : validRun makeTable 60416 512 429823 433919 379080 383176 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_119 : validRun makeTable 60928 512 379080 383176 334297 338393 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_120 : validRun makeTable 61440 512 334297 338393 294770 298866 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_121 : validRun makeTable 61952 512 294770 298866 259899 263995 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_122 : validRun makeTable 62464 512 259899 263995 229115 233211 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_123 : validRun makeTable 62976 512 229115 233211 201959 206055 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_124 : validRun makeTable 63488 512 201959 206055 177991 182087 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_125 : validRun makeTable 64000 512 177991 182087 156836 160932 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_126 : validRun makeTable 64512 512 156836 160932 138168 142264 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_127 : validRun makeTable 65024 512 138168 142264 121695 125791 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_128 : validRun makeTable 65536 512 121695 125791 107151 111247 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_129 : validRun makeTable 66048 512 107151 111247 94311 98407 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_130 : validRun makeTable 66560 512 94311 98407 83004 87100 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_131 : validRun makeTable 67072 512 83004 87100 73008 77104 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_132 : validRun makeTable 67584 512 73008 77104 64200 68296 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_133 : validRun makeTable 68096 512 64200 68296 56413 60510 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_134 : validRun makeTable 68608 512 56413 60510 49531 53628 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_135 : validRun makeTable 69120 512 49531 53628 43499 47596 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_136 : validRun makeTable 69632 512 43499 47596 38148 42245 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_137 : validRun makeTable 70144 512 38148 42245 33412 37509 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_138 : validRun makeTable 70656 512 33412 37509 29244 33341 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_139 : validRun makeTable 71168 512 29244 33341 25588 29685 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_140 : validRun makeTable 71680 512 25588 29685 22371 26468 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_141 : validRun makeTable 72192 512 22371 26468 19496 23593 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_142 : validRun makeTable 72704 512 19496 23593 16936 21033 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_143 : validRun makeTable 73216 512 16936 21033 14778 18874 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_144 : validRun makeTable 73728 512 14778 18874 12730 16826 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_145 : validRun makeTable 74240 512 12730 16826 11083 15180 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_146 : validRun makeTable 74752 512 11083 15180 9547 13644 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_147 : validRun makeTable 75264 512 9547 13644 8071 12168 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_148 : validRun makeTable 75776 512 8071 12168 7047 11144 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_149 : validRun makeTable 76288 512 7047 11144 6023 10120 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_150 : validRun makeTable 76800 512 6023 10120 4999 9096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_151 : validRun makeTable 77312 512 4999 9096 4035 8132 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_152 : validRun makeTable 77824 512 4035 8132 3523 7620 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_153 : validRun makeTable 78336 512 3523 7620 3011 7108 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_154 : validRun makeTable 78848 512 3011 7108 2499 6596 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_155 : validRun makeTable 79360 512 2499 6596 1987 6084 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_156 : validRun makeTable 79872 512 1987 6084 1475 5572 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_157 : validRun makeTable 80384 512 1475 5572 963 5060 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_158 : validRun makeTable 80896 512 963 5060 451 4548 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_159 : validRun makeTable 81408 512 451 4548 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_160 : validRun makeTable 81920 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_161 : validRun makeTable 82432 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_162 : validRun makeTable 82944 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_163 : validRun makeTable 83456 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_164 : validRun makeTable 83968 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_165 : validRun makeTable 84480 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_166 : validRun makeTable 84992 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_167 : validRun makeTable 85504 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_168 : validRun makeTable 86016 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_169 : validRun makeTable 86528 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_170 : validRun makeTable 87040 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_171 : validRun makeTable 87552 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_172 : validRun makeTable 88064 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_173 : validRun makeTable 88576 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_174 : validRun makeTable 89088 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_175 : validRun makeTable 89600 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_176 : validRun makeTable 90112 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_177 : validRun makeTable 90624 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_178 : validRun makeTable 91136 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_179 : validRun makeTable 91648 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_180 : validRun makeTable 92160 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_181 : validRun makeTable 92672 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_182 : validRun makeTable 93184 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_183 : validRun makeTable 93696 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_184 : validRun makeTable 94208 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_185 : validRun makeTable 94720 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_186 : validRun makeTable 95232 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_187 : validRun makeTable 95744 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_188 : validRun makeTable 96256 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_189 : validRun makeTable 96768 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_190 : validRun makeTable 97280 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem block_191 : validRun makeTable 97792 512 0 4096 0 4096 :=
  interpret make_link (by decide +kernel) (by decide +kernel)

private theorem run_1_3 : validRun makeTable 512 1024 970315605474 970315607312 755682552670 755682557120 :=
  concatenate block_1 (show validRun makeTable (512 + 512) 512 856300515979 856300519274 755682552670 755682557120 from block_2)

private theorem run_0_3 : validRun makeTable 0 1536 1099511627776 1099511627776 755682552670 755682557120 :=
  concatenate block_0 (show validRun makeTable (0 + 512) 1024 970315605474 970315607312 755682552670 755682557120 from run_1_3)

private theorem run_4_6 : validRun makeTable 2048 1024 666887511728 666887517056 519372515738 519372522260 :=
  concatenate block_4 (show validRun makeTable (2048 + 512) 512 588526163149 588526169155 519372515738 519372522260 from block_5)

private theorem run_3_6 : validRun makeTable 1536 1536 755682552670 755682557120 519372515738 519372522260 :=
  concatenate block_3 (show validRun makeTable (1536 + 512) 1024 666887511728 666887517056 519372515738 519372522260 from run_4_6)

private theorem run_0_6 : validRun makeTable 0 3072 1099511627776 1099511627776 519372515738 519372522260 :=
  concatenate run_0_3 (show validRun makeTable (0 + 1536) 1536 755682552670 755682557120 519372515738 519372522260 from run_3_6)

private theorem run_7_9 : validRun makeTable 3584 1024 458344636119 458344642985 356959160954 356959168218 :=
  concatenate block_7 (show validRun makeTable (3584 + 512) 512 404487721387 404487728489 356959160954 356959168218 from block_8)

private theorem run_6_9 : validRun makeTable 3072 1536 519372515738 519372522260 356959160954 356959168218 :=
  concatenate block_6 (show validRun makeTable (3072 + 512) 1024 458344636119 458344642985 356959160954 356959168218 from run_7_9)

private theorem run_10_12 : validRun makeTable 5120 1024 315015353609 315015360932 245334203545 245334210832 :=
  concatenate block_10 (show validRun makeTable (5120 + 512) 512 278000073535 278000080863 245334203545 245334210832 from block_11)

private theorem run_9_12 : validRun makeTable 4608 1536 356959160954 356959168218 245334203545 245334210832 :=
  concatenate block_9 (show validRun makeTable (4608 + 512) 1024 315015353609 315015360932 245334203545 245334210832 from run_10_12)

private theorem run_6_12 : validRun makeTable 3072 3072 519372515738 519372522260 245334203545 245334210832 :=
  concatenate run_6_9 (show validRun makeTable (3072 + 1536) 1536 356959160954 356959168218 245334203545 245334210832 from run_9_12)

private theorem run_0_12 : validRun makeTable 0 6144 1099511627776 1099511627776 245334203545 245334210832 :=
  concatenate run_0_6 (show validRun makeTable (0 + 3072) 3072 519372515738 519372522260 245334203545 245334210832 from run_6_12)

private theorem run_13_15 : validRun makeTable 6656 1024 216506674445 216506681667 168615567099 168615574097 :=
  concatenate block_13 (show validRun makeTable (6656 + 512) 512 191066469323 191066476435 168615567099 168615574097 from block_14)

private theorem run_12_15 : validRun makeTable 6144 1536 245334203545 245334210832 168615567099 168615574097 :=
  concatenate block_12 (show validRun makeTable (6144 + 512) 1024 216506674445 216506681667 168615567099 168615574097 from run_13_15)

private theorem run_16_18 : validRun makeTable 8192 1024 148802715404 148802722294 115887670785 115887677390 :=
  concatenate block_16 (show validRun makeTable (8192 + 512) 512 131317935168 131317941930 115887670785 115887677390 from block_17)

private theorem run_15_18 : validRun makeTable 7680 1536 168615567099 168615574097 115887670785 115887677390 :=
  concatenate block_15 (show validRun makeTable (7680 + 512) 1024 148802715404 148802722294 115887670785 115887677390 from run_16_18)

private theorem run_12_18 : validRun makeTable 6144 3072 245334203545 245334210832 115887670785 115887677390 :=
  concatenate run_12_15 (show validRun makeTable (6144 + 1536) 1536 168615567099 168615574097 115887670785 115887677390 from run_15_18)

private theorem run_19_21 : validRun makeTable 9728 1024 102270510265 102270516718 79648353013 79648359156 :=
  concatenate block_19 (show validRun makeTable (9728 + 512) 512 90253408292 90253414579 79648353013 79648359156 from block_20)

private theorem run_18_21 : validRun makeTable 9216 1536 115887670785 115887677390 79648353013 79648359156 :=
  concatenate block_18 (show validRun makeTable (9216 + 512) 1024 102270510265 102270516718 79648353013 79648359156 from run_19_21)

private theorem run_22_24 : validRun makeTable 11264 1024 70289424577 70289430582 54741458434 54741464159 :=
  concatenate block_22 (show validRun makeTable (11264 + 512) 512 62030199227 62030205092 54741458434 54741464159 from block_23)

private theorem run_21_24 : validRun makeTable 10752 1536 79648353013 79648359156 54741458434 54741464159 :=
  concatenate block_21 (show validRun makeTable (10752 + 512) 1024 70289424577 70289430582 54741458434 54741464159 from run_22_24)

private theorem run_18_24 : validRun makeTable 9216 3072 115887670785 115887677390 54741458434 54741464159 :=
  concatenate run_18_21 (show validRun makeTable (9216 + 1536) 1536 79648353013 79648359156 54741458434 54741464159 from run_21_24)

private theorem run_12_24 : validRun makeTable 6144 6144 245334203545 245334210832 54741458434 54741464159 :=
  concatenate run_12_18 (show validRun makeTable (6144 + 3072) 3072 115887670785 115887677390 54741458434 54741464159 from run_18_24)

private theorem run_0_24 : validRun makeTable 0 12288 1099511627776 1099511627776 54741458434 54741464159 :=
  concatenate run_0_12 (show validRun makeTable (0 + 6144) 6144 245334203545 245334210832 54741458434 54741464159 from run_12_24)

private theorem run_25_27 : validRun makeTable 12800 1024 48309167268 48309172863 37623216828 37623222205 :=
  concatenate block_25 (show validRun makeTable (12800 + 512) 512 42632690232 42632695710 37623216828 37623222205 from block_26)

private theorem run_24_27 : validRun makeTable 12288 1536 54741458434 54741464159 37623216828 37623222205 :=
  concatenate block_24 (show validRun makeTable (12288 + 512) 1024 48309167268 48309172863 37623216828 37623222205 from run_25_27)

private theorem run_28_30 : validRun makeTable 14336 1024 33202372070 33202377351 25858032900 25858038003 :=
  concatenate block_28 (show validRun makeTable (14336 + 512) 512 29300990265 29300995450 25858032900 25858038003 from block_29)

private theorem run_27_30 : validRun makeTable 13824 1536 37623216828 37623222205 25858032900 25858038003 :=
  concatenate block_27 (show validRun makeTable (13824 + 512) 1024 33202372070 33202377351 25858032900 25858038003 from run_28_30)

private theorem run_24_30 : validRun makeTable 12288 3072 54741458434 54741464159 25858032900 25858038003 :=
  concatenate run_24_27 (show validRun makeTable (12288 + 1536) 1536 37623216828 37623222205 25858032900 25858038003 from run_27_30)

private theorem run_31_33 : validRun makeTable 15872 1024 22819633693 22819638702 17771948130 17771952979 :=
  concatenate block_31 (show validRun makeTable (15872 + 512) 512 20138255804 20138260736 17771948130 17771952979 from block_32)

private theorem run_30_33 : validRun makeTable 15360 1536 25858032900 25858038003 17771948130 17771952979 :=
  concatenate block_30 (show validRun makeTable (15360 + 512) 1024 22819633693 22819638702 17771948130 17771952979 from run_31_33)

private theorem run_34_36 : validRun makeTable 17408 1024 15683688937 15683693712 12214468773 12214473428 :=
  concatenate block_34 (show validRun makeTable (17408 + 512) 512 13840806671 13840811386 12214468773 12214473428 from block_35)

private theorem run_33_36 : validRun makeTable 16896 1536 17771948130 17771952979 12214468773 12214473428 :=
  concatenate block_33 (show validRun makeTable (16896 + 512) 1024 15683688937 15683693712 12214468773 12214473428 from run_34_36)

private theorem run_30_36 : validRun makeTable 15360 3072 25858032900 25858038003 12214468773 12214473428 :=
  concatenate run_30_33 (show validRun makeTable (15360 + 1536) 1536 17771948130 17771952979 12214468773 12214473428 from run_33_36)

private theorem run_24_36 : validRun makeTable 12288 6144 54741458434 54741464159 12214468773 12214473428 :=
  concatenate run_24_30 (show validRun makeTable (12288 + 3072) 3072 25858032900 25858038003 12214468773 12214473428 from run_30_36)

private theorem run_37_39 : validRun makeTable 18944 1024 10779230610 10779235214 8394872780 8394877316 :=
  concatenate block_37 (show validRun makeTable (18944 + 512) 512 9512637373 9512641948 8394872780 8394877316 from block_38)

private theorem run_36_39 : validRun makeTable 18432 1536 12214468773 12214473428 8394872780 8394877316 :=
  concatenate block_36 (show validRun makeTable (18432 + 512) 1024 10779230610 10779235214 8394872780 8394877316 from run_37_39)

private theorem run_40_42 : validRun makeTable 20480 1024 7408448976 7408453479 5769705402 5769709834 :=
  concatenate block_40 (show validRun makeTable (20480 + 512) 512 6537933035 6537937499 5769705402 5769709834 from block_41)

private theorem run_39_42 : validRun makeTable 19968 1536 8394872780 8394877316 5769705402 5769709834 :=
  concatenate block_39 (show validRun makeTable (19968 + 512) 1024 7408448976 7408453479 5769705402 5769709834 from run_40_42)

private theorem run_36_42 : validRun makeTable 18432 3072 12214468773 12214473428 5769705402 5769709834 :=
  concatenate run_36_39 (show validRun makeTable (18432 + 1536) 1536 8394872780 8394877316 5769705402 5769709834 from run_39_42)

private theorem run_43_45 : validRun makeTable 22016 1024 5091746898 5091751292 3965456017 3965460358 :=
  concatenate block_43 (show validRun makeTable (22016 + 512) 512 4493450624 4493454990 3965456017 3965460358 from block_44)

private theorem run_42_45 : validRun makeTable 21504 1536 5769705402 5769709834 3965456017 3965460358 :=
  concatenate block_42 (show validRun makeTable (21504 + 512) 1024 5091746898 5091751292 3965456017 3965460358 from run_43_45)

private theorem run_46_48 : validRun makeTable 23552 1024 3499502410 3499506731 2725414753 2725419028 :=
  concatenate block_46 (show validRun makeTable (23552 + 512) 512 3088299796 3088304093 2725414753 2725419028 from block_47)

private theorem run_45_48 : validRun makeTable 23040 1536 3965456017 3965460358 2725414753 2725419028 :=
  concatenate block_45 (show validRun makeTable (23040 + 512) 1024 3499502410 3499506731 2725414753 2725419028 from run_46_48)

private theorem run_42_48 : validRun makeTable 21504 3072 5769705402 5769709834 2725414753 2725419028 :=
  concatenate run_42_45 (show validRun makeTable (21504 + 1536) 1536 3965456017 3965460358 2725414753 2725419028 from run_45_48)

private theorem run_36_48 : validRun makeTable 18432 6144 12214468773 12214473428 2725414753 2725419028 :=
  concatenate run_36_42 (show validRun makeTable (18432 + 3072) 3072 5769705402 5769709834 2725414753 2725419028 from run_42_48)

private theorem run_24_48 : validRun makeTable 12288 12288 54741458434 54741464159 2725414753 2725419028 :=
  concatenate run_24_36 (show validRun makeTable (12288 + 6144) 6144 12214468773 12214473428 2725414753 2725419028 from run_36_48)

private theorem run_0_48 : validRun makeTable 0 24576 1099511627776 1099511627776 2725414753 2725419028 :=
  concatenate run_0_24 (show validRun makeTable (0 + 12288) 12288 54741458434 54741464159 2725414753 2725419028 from run_24_48)

private theorem run_49_51 : validRun makeTable 25088 1024 2405169844 2405174106 1873147710 1873151941 :=
  concatenate block_49 (show validRun makeTable (25088 + 512) 512 2122554696 2122558945 1873147710 1873151941 from block_50)

private theorem run_48_51 : validRun makeTable 24576 1536 2725414753 2725419028 1873147710 1873151941 :=
  concatenate block_48 (show validRun makeTable (24576 + 512) 1024 2405169844 2405174106 1873147710 1873151941 from run_49_51)

private theorem run_52_54 : validRun makeTable 26624 1024 1653046804 1653051019 1287393701 1287397896 :=
  concatenate block_52 (show validRun makeTable (26624 + 512) 512 1458808448 1458812657 1287393701 1287397896 from block_53)

private theorem run_51_54 : validRun makeTable 26112 1536 1873147710 1873151941 1287393701 1287397896 :=
  concatenate block_51 (show validRun makeTable (26112 + 512) 1024 1653046804 1653051019 1287393701 1287397896 from run_52_54)

private theorem run_48_54 : validRun makeTable 24576 3072 2725414753 2725419028 1287393701 1287397896 :=
  concatenate run_48_51 (show validRun makeTable (24576 + 1536) 1536 1873147710 1873151941 1287393701 1287397896 from run_51_54)

private theorem run_55_57 : validRun makeTable 28160 1024 1136120708 1136124892 884811220 884815392 :=
  concatenate block_55 (show validRun makeTable (28160 + 512) 512 1002622746 1002626922 884811220 884815392 from block_56)

private theorem run_54_57 : validRun makeTable 27648 1536 1287393701 1287397896 884811220 884815392 :=
  concatenate block_54 (show validRun makeTable (27648 + 512) 1024 1136120708 1136124892 884811220 884815392 from run_55_57)

private theorem run_58_60 : validRun makeTable 29696 1024 780842921 780847085 608120623 608124776 :=
  concatenate block_58 (show validRun makeTable (29696 + 512) 512 689091222 689095380 608120623 608124776 from block_59)

private theorem run_57_60 : validRun makeTable 29184 1536 884811220 884815392 608120623 608124776 :=
  concatenate block_57 (show validRun makeTable (29184 + 512) 1024 780842921 780847085 608120623 608124776 from run_58_60)

private theorem run_54_60 : validRun makeTable 27648 3072 1287393701 1287397896 608120623 608124776 :=
  concatenate run_54_57 (show validRun makeTable (27648 + 1536) 1536 884811220 884815392 608120623 608124776 from run_57_60)

private theorem run_48_60 : validRun makeTable 24576 6144 2725414753 2725419028 608120623 608124776 :=
  concatenate run_48_54 (show validRun makeTable (24576 + 3072) 3072 1287393701 1287397896 608120623 608124776 from run_54_60)

private theorem run_61_63 : validRun makeTable 31232 1024 536664328 536668476 417954148 417958289 :=
  concatenate block_61 (show validRun makeTable (31232 + 512) 512 473604364 473608506 417954148 417958289 from block_62)

private theorem run_60_63 : validRun makeTable 30720 1536 608120623 608124776 417954148 417958289 :=
  concatenate block_60 (show validRun makeTable (30720 + 512) 1024 536664328 536668476 417954148 417958289 from run_61_63)

private theorem run_64_66 : validRun makeTable 32768 1024 368843005 368847141 287254774 287258899 :=
  concatenate block_64 (show validRun makeTable (32768 + 512) 512 325502565 325506694 287254774 287258899 from block_65)

private theorem run_63_66 : validRun makeTable 32256 1536 417954148 417958289 287254774 287258899 :=
  concatenate block_63 (show validRun makeTable (32256 + 512) 1024 368843005 368847141 287254774 287258899 from run_64_66)

private theorem run_60_66 : validRun makeTable 30720 3072 608120623 608124776 287254774 287258899 :=
  concatenate run_60_63 (show validRun makeTable (30720 + 1536) 1536 417954148 417958289 287254774 287258899 from run_63_66)

private theorem run_67_69 : validRun makeTable 34304 1024 253501216 253505335 197426502 197430615 :=
  concatenate block_67 (show validRun makeTable (34304 + 512) 512 223713803 223717917 197426502 197430615 from block_68)

private theorem run_66_69 : validRun makeTable 33792 1536 287254774 287258899 197426502 197430615 :=
  concatenate block_66 (show validRun makeTable (33792 + 512) 1024 253501216 253505335 197426502 197430615 from run_67_69)

private theorem run_70_72 : validRun makeTable 35840 1024 174228040 174232153 135688482 135692592 :=
  concatenate block_70 (show validRun makeTable (35840 + 512) 512 153755473 153759585 135688482 135692592 from block_71)

private theorem run_69_72 : validRun makeTable 35328 1536 197426502 197430615 135688482 135692592 :=
  concatenate block_69 (show validRun makeTable (35328 + 512) 1024 174228040 174232153 135688482 135692592 from run_70_72)

private theorem run_66_72 : validRun makeTable 33792 3072 287254774 287258899 135688482 135692592 :=
  concatenate run_66_69 (show validRun makeTable (33792 + 1536) 1536 197426502 197430615 135688482 135692592 from run_69_72)

private theorem run_60_72 : validRun makeTable 30720 6144 608120623 608124776 135688482 135692592 :=
  concatenate run_60_66 (show validRun makeTable (30720 + 3072) 3072 287254774 287258899 135688482 135692592 from run_66_72)

private theorem run_48_72 : validRun makeTable 24576 12288 2725414753 2725419028 135688482 135692592 :=
  concatenate run_48_60 (show validRun makeTable (24576 + 6144) 6144 608120623 608124776 135688482 135692592 from run_60_72)

private theorem run_73_75 : validRun makeTable 37376 1024 119744420 119748529 93256598 93260706 :=
  concatenate block_73 (show validRun makeTable (37376 + 512) 512 105673838 105677947 93256598 93260706 from block_74)

private theorem run_72_75 : validRun makeTable 36864 1536 135688482 135692592 93256598 93260706 :=
  concatenate block_72 (show validRun makeTable (36864 + 512) 1024 119744420 119748529 93256598 93260706 from run_73_75)

private theorem run_76_78 : validRun makeTable 38912 1024 82298415 82302520 64093626 64097728 :=
  concatenate block_76 (show validRun makeTable (38912 + 512) 512 72627857 72631959 64093626 64097728 from block_77)

private theorem run_75_78 : validRun makeTable 38400 1536 93256598 93260706 64093626 64097728 :=
  concatenate block_75 (show validRun makeTable (38400 + 512) 1024 82298415 82302520 64093626 64097728 from run_76_78)

private theorem run_72_78 : validRun makeTable 36864 3072 135688482 135692592 64093626 64097728 :=
  concatenate run_72_75 (show validRun makeTable (36864 + 1536) 1536 93256598 93260706 64093626 64097728 from run_75_78)

private theorem run_79_81 : validRun makeTable 40448 1024 56562189 56566291 44050237 44054339 :=
  concatenate block_79 (show validRun makeTable (40448 + 512) 512 49915731 49919833 44050237 44054339 from block_80)

private theorem run_78_81 : validRun makeTable 39936 1536 64093626 64097728 44050237 44054339 :=
  concatenate block_78 (show validRun makeTable (39936 + 512) 1024 56562189 56566291 44050237 44054339 from run_79_81)

private theorem run_82_84 : validRun makeTable 41984 1024 38873955 38878056 30274617 30278718 :=
  concatenate block_82 (show validRun makeTable (41984 + 512) 512 34305904 34310005 30274617 30278718 from block_83)

private theorem run_81_84 : validRun makeTable 41472 1536 44050237 44054339 30274617 30278718 :=
  concatenate block_81 (show validRun makeTable (41472 + 512) 1024 38873955 38878056 30274617 30278718 from run_82_84)

private theorem run_78_84 : validRun makeTable 39936 3072 64093626 64097728 30274617 30278718 :=
  concatenate run_78_81 (show validRun makeTable (39936 + 1536) 1536 44050237 44054339 30274617 30278718 from run_81_84)

private theorem run_72_84 : validRun makeTable 36864 6144 135688482 135692592 30274617 30278718 :=
  concatenate run_72_78 (show validRun makeTable (36864 + 3072) 3072 64093626 64097728 30274617 30278718 from run_78_84)

private theorem run_85_87 : validRun makeTable 43520 1024 26717017 26721118 20806780 20810881 :=
  concatenate block_85 (show validRun makeTable (43520 + 512) 512 23577448 23581549 20806780 20810881 from block_86)

private theorem run_84_87 : validRun makeTable 43008 1536 30274617 30278718 20806780 20810881 :=
  concatenate block_84 (show validRun makeTable (43008 + 512) 1024 26717017 26721118 20806780 20810881 from run_85_87)

private theorem run_88_90 : validRun makeTable 45056 1024 18361681 18365781 14299615 14303715 :=
  concatenate block_88 (show validRun makeTable (45056 + 512) 512 16203859 16207959 14299615 14303715 from block_89)

private theorem run_87_90 : validRun makeTable 44544 1536 20806780 20810881 14299615 14303715 :=
  concatenate block_87 (show validRun makeTable (44544 + 512) 1024 18361681 18365781 14299615 14303715 from run_88_90)

private theorem run_84_90 : validRun makeTable 43008 3072 30274617 30278718 14299615 14303715 :=
  concatenate run_84_87 (show validRun makeTable (43008 + 1536) 1536 20806780 20810881 14299615 14303715 from run_87_90)

private theorem run_91_93 : validRun makeTable 46592 1024 12619127 12623227 9827334 9831433 :=
  concatenate block_91 (show validRun makeTable (46592 + 512) 512 11136101 11140200 9827334 9831433 from block_92)

private theorem run_90_93 : validRun makeTable 46080 1536 14299615 14303715 9827334 9831433 :=
  concatenate block_90 (show validRun makeTable (46080 + 512) 1024 12619127 12623227 9827334 9831433 from run_91_93)

private theorem run_94_96 : validRun makeTable 48128 1024 8672354 8676452 6753589 6757687 :=
  concatenate block_94 (show validRun makeTable (48128 + 512) 512 7653092 7657190 6753589 6757687 from block_95)

private theorem run_93_96 : validRun makeTable 47616 1536 9827334 9831433 6753589 6757687 :=
  concatenate block_93 (show validRun makeTable (47616 + 512) 1024 8672354 8676452 6753589 6757687 from run_94_96)

private theorem run_90_96 : validRun makeTable 46080 3072 14299615 14303715 6753589 6757687 :=
  concatenate run_90_93 (show validRun makeTable (46080 + 1536) 1536 9827334 9831433 6753589 6757687 from run_93_96)

private theorem run_84_96 : validRun makeTable 43008 6144 30274617 30278718 6753589 6757687 :=
  concatenate run_84_90 (show validRun makeTable (43008 + 3072) 3072 14299615 14303715 6753589 6757687 from run_90_96)

private theorem run_72_96 : validRun makeTable 36864 12288 135688482 135692592 6753589 6757687 :=
  concatenate run_72_84 (show validRun makeTable (36864 + 6144) 6144 30274617 30278718 6753589 6757687 from run_84_96)

private theorem run_48_96 : validRun makeTable 24576 24576 2725414753 2725419028 6753589 6757687 :=
  concatenate run_48_72 (show validRun makeTable (24576 + 12288) 12288 135688482 135692592 6753589 6757687 from run_72_96)

private theorem run_0_96 : validRun makeTable 0 49152 1099511627776 1099511627776 6753589 6757687 :=
  concatenate run_0_48 (show validRun makeTable (0 + 24576) 24576 2725414753 2725419028 6753589 6757687 from run_48_96)

private theorem run_97_99 : validRun makeTable 49664 1024 5959779 5963877 4641015 4645112 :=
  concatenate block_97 (show validRun makeTable (49664 + 512) 512 5259234 5263331 4641015 4645112 from block_98)

private theorem run_96_99 : validRun makeTable 49152 1536 6753589 6757687 4641015 4645112 :=
  concatenate block_96 (show validRun makeTable (49152 + 512) 1024 5959779 5963877 4641015 4645112 from run_97_99)

private theorem run_100_102 : validRun makeTable 51200 1024 4095446 4099543 3189081 3193178 :=
  concatenate block_100 (show validRun makeTable (51200 + 512) 512 3613974 3618071 3189081 3193178 from block_101)

private theorem run_99_102 : validRun makeTable 50688 1536 4641015 4645112 3189081 3193178 :=
  concatenate block_99 (show validRun makeTable (50688 + 512) 1024 4095446 4099543 3189081 3193178 from run_100_102)

private theorem run_96_102 : validRun makeTable 49152 3072 6753589 6757687 3189081 3193178 :=
  concatenate run_96_99 (show validRun makeTable (49152 + 1536) 1536 4641015 4645112 3189081 3193178 from run_99_102)

private theorem run_103_105 : validRun makeTable 52736 1024 2814112 2818209 2191186 2195283 :=
  concatenate block_103 (show validRun makeTable (52736 + 512) 512 2483208 2487305 2191186 2195283 from block_104)

private theorem run_102_105 : validRun makeTable 52224 1536 3189081 3193178 2191186 2195283 :=
  concatenate block_102 (show validRun makeTable (52224 + 512) 1024 2814112 2818209 2191186 2195283 from run_103_105)

private theorem run_106_108 : validRun makeTable 54272 1024 1933469 1937566 1505336 1509432 :=
  concatenate block_106 (show validRun makeTable (54272 + 512) 512 1706042 1710139 1505336 1509432 from block_107)

private theorem run_105_108 : validRun makeTable 53760 1536 2191186 2195283 1505336 1509432 :=
  concatenate block_105 (show validRun makeTable (53760 + 512) 1024 1933469 1937566 1505336 1509432 from run_106_108)

private theorem run_102_108 : validRun makeTable 52224 3072 3189081 3193178 1505336 1509432 :=
  concatenate run_102_105 (show validRun makeTable (52224 + 1536) 1536 2191186 2195283 1505336 1509432 from run_105_108)

private theorem run_96_108 : validRun makeTable 49152 6144 6753589 6757687 1505336 1509432 :=
  concatenate run_96_102 (show validRun makeTable (49152 + 3072) 3072 3189081 3193178 1505336 1509432 from run_102_108)

private theorem run_109_111 : validRun makeTable 55808 1024 1328215 1332311 1033957 1038053 :=
  concatenate block_109 (show validRun makeTable (55808 + 512) 512 1171902 1175998 1033957 1038053 from block_110)

private theorem run_108_111 : validRun makeTable 55296 1536 1505336 1509432 1033957 1038053 :=
  concatenate block_108 (show validRun makeTable (55296 + 512) 1024 1328215 1332311 1033957 1038053 from run_109_111)

private theorem run_112_114 : validRun makeTable 57344 1024 912226 916322 709988 714084 :=
  concatenate block_112 (show validRun makeTable (57344 + 512) 512 804795 808891 709988 714084 from block_113)

private theorem run_111_114 : validRun makeTable 56832 1536 1033957 1038053 709988 714084 :=
  concatenate block_111 (show validRun makeTable (56832 + 512) 1024 912226 916322 709988 714084 from run_112_114)

private theorem run_108_114 : validRun makeTable 55296 3072 1505336 1509432 709988 714084 :=
  concatenate run_108_111 (show validRun makeTable (55296 + 1536) 1536 1033957 1038053 709988 714084 from run_111_114)

private theorem run_115_117 : validRun makeTable 58880 1024 626320 630416 487326 491422 :=
  concatenate block_115 (show validRun makeTable (58880 + 512) 512 552487 556583 487326 491422 from block_116)

private theorem run_114_117 : validRun makeTable 58368 1536 709988 714084 487326 491422 :=
  concatenate block_114 (show validRun makeTable (58368 + 512) 1024 626320 630416 487326 491422 from run_115_117)

private theorem run_118_120 : validRun makeTable 60416 1024 429823 433919 334297 338393 :=
  concatenate block_118 (show validRun makeTable (60416 + 512) 512 379080 383176 334297 338393 from block_119)

private theorem run_117_120 : validRun makeTable 59904 1536 487326 491422 334297 338393 :=
  concatenate block_117 (show validRun makeTable (59904 + 512) 1024 429823 433919 334297 338393 from run_118_120)

private theorem run_114_120 : validRun makeTable 58368 3072 709988 714084 334297 338393 :=
  concatenate run_114_117 (show validRun makeTable (58368 + 1536) 1536 487326 491422 334297 338393 from run_117_120)

private theorem run_108_120 : validRun makeTable 55296 6144 1505336 1509432 334297 338393 :=
  concatenate run_108_114 (show validRun makeTable (55296 + 3072) 3072 709988 714084 334297 338393 from run_114_120)

private theorem run_96_120 : validRun makeTable 49152 12288 6753589 6757687 334297 338393 :=
  concatenate run_96_108 (show validRun makeTable (49152 + 6144) 6144 1505336 1509432 334297 338393 from run_108_120)

private theorem run_121_123 : validRun makeTable 61952 1024 294770 298866 229115 233211 :=
  concatenate block_121 (show validRun makeTable (61952 + 512) 512 259899 263995 229115 233211 from block_122)

private theorem run_120_123 : validRun makeTable 61440 1536 334297 338393 229115 233211 :=
  concatenate block_120 (show validRun makeTable (61440 + 512) 1024 294770 298866 229115 233211 from run_121_123)

private theorem run_124_126 : validRun makeTable 63488 1024 201959 206055 156836 160932 :=
  concatenate block_124 (show validRun makeTable (63488 + 512) 512 177991 182087 156836 160932 from block_125)

private theorem run_123_126 : validRun makeTable 62976 1536 229115 233211 156836 160932 :=
  concatenate block_123 (show validRun makeTable (62976 + 512) 1024 201959 206055 156836 160932 from run_124_126)

private theorem run_120_126 : validRun makeTable 61440 3072 334297 338393 156836 160932 :=
  concatenate run_120_123 (show validRun makeTable (61440 + 1536) 1536 229115 233211 156836 160932 from run_123_126)

private theorem run_127_129 : validRun makeTable 65024 1024 138168 142264 107151 111247 :=
  concatenate block_127 (show validRun makeTable (65024 + 512) 512 121695 125791 107151 111247 from block_128)

private theorem run_126_129 : validRun makeTable 64512 1536 156836 160932 107151 111247 :=
  concatenate block_126 (show validRun makeTable (64512 + 512) 1024 138168 142264 107151 111247 from run_127_129)

private theorem run_130_132 : validRun makeTable 66560 1024 94311 98407 73008 77104 :=
  concatenate block_130 (show validRun makeTable (66560 + 512) 512 83004 87100 73008 77104 from block_131)

private theorem run_129_132 : validRun makeTable 66048 1536 107151 111247 73008 77104 :=
  concatenate block_129 (show validRun makeTable (66048 + 512) 1024 94311 98407 73008 77104 from run_130_132)

private theorem run_126_132 : validRun makeTable 64512 3072 156836 160932 73008 77104 :=
  concatenate run_126_129 (show validRun makeTable (64512 + 1536) 1536 107151 111247 73008 77104 from run_129_132)

private theorem run_120_132 : validRun makeTable 61440 6144 334297 338393 73008 77104 :=
  concatenate run_120_126 (show validRun makeTable (61440 + 3072) 3072 156836 160932 73008 77104 from run_126_132)

private theorem run_133_135 : validRun makeTable 68096 1024 64200 68296 49531 53628 :=
  concatenate block_133 (show validRun makeTable (68096 + 512) 512 56413 60510 49531 53628 from block_134)

private theorem run_132_135 : validRun makeTable 67584 1536 73008 77104 49531 53628 :=
  concatenate block_132 (show validRun makeTable (67584 + 512) 1024 64200 68296 49531 53628 from run_133_135)

private theorem run_136_138 : validRun makeTable 69632 1024 43499 47596 33412 37509 :=
  concatenate block_136 (show validRun makeTable (69632 + 512) 512 38148 42245 33412 37509 from block_137)

private theorem run_135_138 : validRun makeTable 69120 1536 49531 53628 33412 37509 :=
  concatenate block_135 (show validRun makeTable (69120 + 512) 1024 43499 47596 33412 37509 from run_136_138)

private theorem run_132_138 : validRun makeTable 67584 3072 73008 77104 33412 37509 :=
  concatenate run_132_135 (show validRun makeTable (67584 + 1536) 1536 49531 53628 33412 37509 from run_135_138)

private theorem run_139_141 : validRun makeTable 71168 1024 29244 33341 22371 26468 :=
  concatenate block_139 (show validRun makeTable (71168 + 512) 512 25588 29685 22371 26468 from block_140)

private theorem run_138_141 : validRun makeTable 70656 1536 33412 37509 22371 26468 :=
  concatenate block_138 (show validRun makeTable (70656 + 512) 1024 29244 33341 22371 26468 from run_139_141)

private theorem run_142_144 : validRun makeTable 72704 1024 19496 23593 14778 18874 :=
  concatenate block_142 (show validRun makeTable (72704 + 512) 512 16936 21033 14778 18874 from block_143)

private theorem run_141_144 : validRun makeTable 72192 1536 22371 26468 14778 18874 :=
  concatenate block_141 (show validRun makeTable (72192 + 512) 1024 19496 23593 14778 18874 from run_142_144)

private theorem run_138_144 : validRun makeTable 70656 3072 33412 37509 14778 18874 :=
  concatenate run_138_141 (show validRun makeTable (70656 + 1536) 1536 22371 26468 14778 18874 from run_141_144)

private theorem run_132_144 : validRun makeTable 67584 6144 73008 77104 14778 18874 :=
  concatenate run_132_138 (show validRun makeTable (67584 + 3072) 3072 33412 37509 14778 18874 from run_138_144)

private theorem run_120_144 : validRun makeTable 61440 12288 334297 338393 14778 18874 :=
  concatenate run_120_132 (show validRun makeTable (61440 + 6144) 6144 73008 77104 14778 18874 from run_132_144)

private theorem run_96_144 : validRun makeTable 49152 24576 6753589 6757687 14778 18874 :=
  concatenate run_96_120 (show validRun makeTable (49152 + 12288) 12288 334297 338393 14778 18874 from run_120_144)

private theorem run_145_147 : validRun makeTable 74240 1024 12730 16826 9547 13644 :=
  concatenate block_145 (show validRun makeTable (74240 + 512) 512 11083 15180 9547 13644 from block_146)

private theorem run_144_147 : validRun makeTable 73728 1536 14778 18874 9547 13644 :=
  concatenate block_144 (show validRun makeTable (73728 + 512) 1024 12730 16826 9547 13644 from run_145_147)

private theorem run_148_150 : validRun makeTable 75776 1024 8071 12168 6023 10120 :=
  concatenate block_148 (show validRun makeTable (75776 + 512) 512 7047 11144 6023 10120 from block_149)

private theorem run_147_150 : validRun makeTable 75264 1536 9547 13644 6023 10120 :=
  concatenate block_147 (show validRun makeTable (75264 + 512) 1024 8071 12168 6023 10120 from run_148_150)

private theorem run_144_150 : validRun makeTable 73728 3072 14778 18874 6023 10120 :=
  concatenate run_144_147 (show validRun makeTable (73728 + 1536) 1536 9547 13644 6023 10120 from run_147_150)

private theorem run_151_153 : validRun makeTable 77312 1024 4999 9096 3523 7620 :=
  concatenate block_151 (show validRun makeTable (77312 + 512) 512 4035 8132 3523 7620 from block_152)

private theorem run_150_153 : validRun makeTable 76800 1536 6023 10120 3523 7620 :=
  concatenate block_150 (show validRun makeTable (76800 + 512) 1024 4999 9096 3523 7620 from run_151_153)

private theorem run_154_156 : validRun makeTable 78848 1024 3011 7108 1987 6084 :=
  concatenate block_154 (show validRun makeTable (78848 + 512) 512 2499 6596 1987 6084 from block_155)

private theorem run_153_156 : validRun makeTable 78336 1536 3523 7620 1987 6084 :=
  concatenate block_153 (show validRun makeTable (78336 + 512) 1024 3011 7108 1987 6084 from run_154_156)

private theorem run_150_156 : validRun makeTable 76800 3072 6023 10120 1987 6084 :=
  concatenate run_150_153 (show validRun makeTable (76800 + 1536) 1536 3523 7620 1987 6084 from run_153_156)

private theorem run_144_156 : validRun makeTable 73728 6144 14778 18874 1987 6084 :=
  concatenate run_144_150 (show validRun makeTable (73728 + 3072) 3072 6023 10120 1987 6084 from run_150_156)

private theorem run_157_159 : validRun makeTable 80384 1024 1475 5572 451 4548 :=
  concatenate block_157 (show validRun makeTable (80384 + 512) 512 963 5060 451 4548 from block_158)

private theorem run_156_159 : validRun makeTable 79872 1536 1987 6084 451 4548 :=
  concatenate block_156 (show validRun makeTable (79872 + 512) 1024 1475 5572 451 4548 from run_157_159)

private theorem run_160_162 : validRun makeTable 81920 1024 0 4096 0 4096 :=
  concatenate block_160 (show validRun makeTable (81920 + 512) 512 0 4096 0 4096 from block_161)

private theorem run_159_162 : validRun makeTable 81408 1536 451 4548 0 4096 :=
  concatenate block_159 (show validRun makeTable (81408 + 512) 1024 0 4096 0 4096 from run_160_162)

private theorem run_156_162 : validRun makeTable 79872 3072 1987 6084 0 4096 :=
  concatenate run_156_159 (show validRun makeTable (79872 + 1536) 1536 451 4548 0 4096 from run_159_162)

private theorem run_163_165 : validRun makeTable 83456 1024 0 4096 0 4096 :=
  concatenate block_163 (show validRun makeTable (83456 + 512) 512 0 4096 0 4096 from block_164)

private theorem run_162_165 : validRun makeTable 82944 1536 0 4096 0 4096 :=
  concatenate block_162 (show validRun makeTable (82944 + 512) 1024 0 4096 0 4096 from run_163_165)

private theorem run_166_168 : validRun makeTable 84992 1024 0 4096 0 4096 :=
  concatenate block_166 (show validRun makeTable (84992 + 512) 512 0 4096 0 4096 from block_167)

private theorem run_165_168 : validRun makeTable 84480 1536 0 4096 0 4096 :=
  concatenate block_165 (show validRun makeTable (84480 + 512) 1024 0 4096 0 4096 from run_166_168)

private theorem run_162_168 : validRun makeTable 82944 3072 0 4096 0 4096 :=
  concatenate run_162_165 (show validRun makeTable (82944 + 1536) 1536 0 4096 0 4096 from run_165_168)

private theorem run_156_168 : validRun makeTable 79872 6144 1987 6084 0 4096 :=
  concatenate run_156_162 (show validRun makeTable (79872 + 3072) 3072 0 4096 0 4096 from run_162_168)

private theorem run_144_168 : validRun makeTable 73728 12288 14778 18874 0 4096 :=
  concatenate run_144_156 (show validRun makeTable (73728 + 6144) 6144 1987 6084 0 4096 from run_156_168)

private theorem run_169_171 : validRun makeTable 86528 1024 0 4096 0 4096 :=
  concatenate block_169 (show validRun makeTable (86528 + 512) 512 0 4096 0 4096 from block_170)

private theorem run_168_171 : validRun makeTable 86016 1536 0 4096 0 4096 :=
  concatenate block_168 (show validRun makeTable (86016 + 512) 1024 0 4096 0 4096 from run_169_171)

private theorem run_172_174 : validRun makeTable 88064 1024 0 4096 0 4096 :=
  concatenate block_172 (show validRun makeTable (88064 + 512) 512 0 4096 0 4096 from block_173)

private theorem run_171_174 : validRun makeTable 87552 1536 0 4096 0 4096 :=
  concatenate block_171 (show validRun makeTable (87552 + 512) 1024 0 4096 0 4096 from run_172_174)

private theorem run_168_174 : validRun makeTable 86016 3072 0 4096 0 4096 :=
  concatenate run_168_171 (show validRun makeTable (86016 + 1536) 1536 0 4096 0 4096 from run_171_174)

private theorem run_175_177 : validRun makeTable 89600 1024 0 4096 0 4096 :=
  concatenate block_175 (show validRun makeTable (89600 + 512) 512 0 4096 0 4096 from block_176)

private theorem run_174_177 : validRun makeTable 89088 1536 0 4096 0 4096 :=
  concatenate block_174 (show validRun makeTable (89088 + 512) 1024 0 4096 0 4096 from run_175_177)

private theorem run_178_180 : validRun makeTable 91136 1024 0 4096 0 4096 :=
  concatenate block_178 (show validRun makeTable (91136 + 512) 512 0 4096 0 4096 from block_179)

private theorem run_177_180 : validRun makeTable 90624 1536 0 4096 0 4096 :=
  concatenate block_177 (show validRun makeTable (90624 + 512) 1024 0 4096 0 4096 from run_178_180)

private theorem run_174_180 : validRun makeTable 89088 3072 0 4096 0 4096 :=
  concatenate run_174_177 (show validRun makeTable (89088 + 1536) 1536 0 4096 0 4096 from run_177_180)

private theorem run_168_180 : validRun makeTable 86016 6144 0 4096 0 4096 :=
  concatenate run_168_174 (show validRun makeTable (86016 + 3072) 3072 0 4096 0 4096 from run_174_180)

private theorem run_181_183 : validRun makeTable 92672 1024 0 4096 0 4096 :=
  concatenate block_181 (show validRun makeTable (92672 + 512) 512 0 4096 0 4096 from block_182)

private theorem run_180_183 : validRun makeTable 92160 1536 0 4096 0 4096 :=
  concatenate block_180 (show validRun makeTable (92160 + 512) 1024 0 4096 0 4096 from run_181_183)

private theorem run_184_186 : validRun makeTable 94208 1024 0 4096 0 4096 :=
  concatenate block_184 (show validRun makeTable (94208 + 512) 512 0 4096 0 4096 from block_185)

private theorem run_183_186 : validRun makeTable 93696 1536 0 4096 0 4096 :=
  concatenate block_183 (show validRun makeTable (93696 + 512) 1024 0 4096 0 4096 from run_184_186)

private theorem run_180_186 : validRun makeTable 92160 3072 0 4096 0 4096 :=
  concatenate run_180_183 (show validRun makeTable (92160 + 1536) 1536 0 4096 0 4096 from run_183_186)

private theorem run_187_189 : validRun makeTable 95744 1024 0 4096 0 4096 :=
  concatenate block_187 (show validRun makeTable (95744 + 512) 512 0 4096 0 4096 from block_188)

private theorem run_186_189 : validRun makeTable 95232 1536 0 4096 0 4096 :=
  concatenate block_186 (show validRun makeTable (95232 + 512) 1024 0 4096 0 4096 from run_187_189)

private theorem run_190_192 : validRun makeTable 97280 1024 0 4096 0 4096 :=
  concatenate block_190 (show validRun makeTable (97280 + 512) 512 0 4096 0 4096 from block_191)

private theorem run_189_192 : validRun makeTable 96768 1536 0 4096 0 4096 :=
  concatenate block_189 (show validRun makeTable (96768 + 512) 1024 0 4096 0 4096 from run_190_192)

private theorem run_186_192 : validRun makeTable 95232 3072 0 4096 0 4096 :=
  concatenate run_186_189 (show validRun makeTable (95232 + 1536) 1536 0 4096 0 4096 from run_189_192)

private theorem run_180_192 : validRun makeTable 92160 6144 0 4096 0 4096 :=
  concatenate run_180_186 (show validRun makeTable (92160 + 3072) 3072 0 4096 0 4096 from run_186_192)

private theorem run_168_192 : validRun makeTable 86016 12288 0 4096 0 4096 :=
  concatenate run_168_180 (show validRun makeTable (86016 + 6144) 6144 0 4096 0 4096 from run_180_192)

private theorem run_144_192 : validRun makeTable 73728 24576 14778 18874 0 4096 :=
  concatenate run_144_168 (show validRun makeTable (73728 + 12288) 12288 0 4096 0 4096 from run_168_192)

private theorem run_96_192 : validRun makeTable 49152 49152 6753589 6757687 0 4096 :=
  concatenate run_96_144 (show validRun makeTable (49152 + 24576) 24576 14778 18874 0 4096 from run_144_192)

private theorem run_0_192 : validRun makeTable 0 98304 1099511627776 1099511627776 0 4096 :=
  concatenate run_0_96 (show validRun makeTable (0 + 49152) 49152 6753589 6757687 0 4096 from run_96_192)

/-- All slope comparisons of the actual full-size price table. -/
theorem certified_slopes : Cert.slopesOK Cert.makeTable = true := by
  have h0 : Bounds (item makeTable 0).v scale scale := by
    rw [make_eq, backward_v, forward_zero]
    constructor <;> decide +kernel
  have h := (run_0_192 h0).2
  simp only [slopesOK, List.all_eq_true, List.mem_range]
  exact fun i hi => h i (Nat.zero_le _) hi

end Slope

/-- With table validity and all slopes checked in the kernel, only the
recursive profile search remains in the small-weight computation. -/
theorem small_check_iff_search :
    Cert.accepted Cert.makeTable = true ↔ Cert.firstFailure Cert.makeTable Cert.initial 85 = none := by
  rw [small_check_reduced, Slope.certified_slopes]
  simp

end FreeOrder.FullInfo
