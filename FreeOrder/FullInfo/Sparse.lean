import FreeOrder.FullInfo.Slopes

/-!
# Exact integer recurrences for the endpoints used by the small search

The discount interval propagates forward. Given these discounts, the
price bound propagates backward. A block certificate only needs to give
the values at its endpoints. Interior prices are computed by the kernel.
-/

namespace FreeOrder.FullInfo.Sparse
open Cert Cert.B Slope TableConstruction

def interval (a b : Nat) : B := ⟨a, b⟩

def Ordered (x : B) : Prop := x.lo ≤ x.hi

theorem mul_ordered (x y : B) :
    Ordered (x*y) := by
  have hu : 0 < unit := by decide +kernel
  let l := min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi))
  let u := max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))
  have hlu : l ≤ u := Int.le_trans (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
      (Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _))
  change l/unit ≤ -(-u/unit)
  have h := Int.ediv_mul_le l (by omega : unit ≠ 0)
  have h' := Int.ediv_mul_le (-u) (by omega : unit ≠ 0)
  unfold unit at *
  omega

theorem mulLo {x y : B} (hx : Ordered x) (hy : Ordered y)
    (hx0 : 0 ≤ x.lo) (hy0 : 0 ≤ y.lo) :
    (x*y).lo = x.lo*y.lo/unit := by
  have hu := Int.mul_le_mul_of_nonneg_left hy hx0
  have hv := Int.mul_le_mul_of_nonneg_right hx hy0
  have hw := Int.mul_le_mul hx hy hy0 (Int.le_trans hx0 hx)
  change min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi)) / unit = _
  rw [Int.min_eq_left hu, Int.min_eq_left (Int.le_min.mpr ⟨hv,hw⟩)]

theorem mulHi {x y : B} (hx : Ordered x) (hy : Ordered y)
    (hx0 : 0 ≤ x.lo) (hy0 : 0 ≤ y.lo) :
    (x*y).hi = -(-(x.hi*y.hi)/unit) := by
  have hu := Int.mul_le_mul_of_nonneg_right hx (Int.le_trans hy0 hy)
  have hv := Int.mul_le_mul_of_nonneg_left hy (Int.le_trans hx0 hx)
  have hw := Int.mul_le_mul hx hy hy0 (Int.le_trans hx0 hx)
  change -(-(max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))) / unit) = _
  rw [Int.max_eq_right hv, Int.max_eq_right (Int.max_le.mpr ⟨hw,hu⟩)]

theorem interval_mul {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d) :
    interval a b * interval c d = interval (loP a c) (hiP b d) := by
  have hx : Ordered (interval a b) := Int.ofNat_le.mpr hab
  have hy : Ordered (interval c d) := Int.ofNat_le.mpr hcd
  have hx0 : 0 ≤ (interval a b).lo := Int.natCast_nonneg _
  have hy0 : 0 ≤ (interval c d).lo := Int.natCast_nonneg _
  have he : ∀ (x y : B), x.lo = y.lo → x.hi = y.hi → x = y := by
    intro x y h k
    cases x; cases y; cases h; cases k; rfl
  apply he
  · rw [mulLo hx hy hx0 hy0]
    change (a:Int)*c/unit = ((a*c/scale : Nat):Int)
    rw [Int.natCast_ediv,Int.natCast_mul]
    rfl
  · rw [mulHi hx hy hx0 hy0]
    change -(-((b:Int)*d)/unit) = ((ceilD (b*d) scale:Nat):Int)
    rw [ceilD_cast _ _ (by decide +kernel),Int.natCast_mul]
    rfl

theorem updateV_interval {a b : Nat} (hab : a ≤ b) (hh : hiP d1 b ≤ scale) :
    updateV (interval a b) = interval (loP d0 a) (hiP d1 b) := by
  have ep : pulse = interval d0 d1 := by rfl
  rw [updateV,ep,interval_mul (by decide +kernel) hab,B.pct,B.meet]
  simp only [interval, Int.max_eq_right (Int.natCast_nonneg _),
    Int.min_eq_right (show (hiP d1 b : Int) ≤ unit from Int.ofNat_le.mpr hh)]

def hiAlpha : Nat := alpha.hi.toNat
def zlo (i a : Nat) := loP (scale+i*268435456) a
def zhi (i b : Nat) := hiP (scale+i*268435456) b
def lowRecip (i b : Nat) := scale*scale/(hiAlpha+zhi i b)
def tax (i a : Nat) := hiP tau.hi.toNat (scale-zlo i a)
def priceLo (i a b : Nat) := lowRecip i b - tax i a

theorem z_interval {a b : Nat} (i : Nat) (hab : a ≤ b) :
    (C 1 + pt (knot i))*interval a b = interval (zlo i a) (zhi i b) := by
  have hk : C 1 + pt (knot i) = interval (scale+i*268435456) (scale+i*268435456) := by
    simp only [interval, Int.natCast_add,Int.natCast_mul]
    rfl
  rw [hk,interval_mul (Nat.le_refl _) hab]
  rfl

theorem ordered_z {a b : Nat} (i : Nat) (hab : a ≤ b) : zlo i a ≤ zhi i b := by
  have hz := mul_ordered (C 1+pt (knot i)) (interval a b)
  rw [z_interval i hab] at hz
  exact Int.ofNat_le.mp hz

theorem scalar_mul_hi {x y : B} (hx : x.lo = x.hi) (hx0 : 0 ≤ x.lo) (hy : Ordered y) :
    (x*y).hi = -(-(x.hi*y.hi)/unit) := by
  change -(-(max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))) / unit) = _
  rw [← hx, Int.max_eq_right (Int.mul_le_mul_of_nonneg_left hy hx0),Int.max_self]

theorem low_price {a b : Nat} (i : Nat) (hab : a ≤ b) (hz : zlo i a ≤ scale)
    (ht : tax i a ≤ lowRecip i b) :
    (price i (interval a b)).lo = (priceLo i a b : Int) := by
  unfold price
  rw [z_interval i hab]
  let z := interval (zlo i a) (zhi i b)
  have ha : 0 < (alpha+z).lo := by
    have haa : 0 < alpha.lo := by decide +kernel
    change 0 < alpha.lo + (zlo i a : Int)
    omega
  have e1 : (alpha+z).recip.lo = (lowRecip i b : Int) := by
    rw [B.recip,if_pos ha]
    change unit*unit / (alpha.hi+(zhi i b:Int)) = _
    rw [lowRecip,Int.natCast_ediv, Int.natCast_mul, Int.natCast_add]
    rfl
  have e2 : (tau*(C 1-z)).hi = (tax i a : Int) := by
    have ho : Ordered (C 1-z) := Int.sub_le_sub (Int.le_refl _) (Int.ofNat_le.mpr (ordered_z i hab))
    rw [scalar_mul_hi (by rfl : tau.lo = tau.hi) (by decide +kernel) ho]
    rw [tax,hiP,ceilD_cast _ _ (by decide +kernel), Int.natCast_mul,Int.natCast_sub hz]
    rfl
  change (alpha+z).recip.lo - (tau*(C 1-z)).hi = _
  rw [e1,e2,priceLo, Int.natCast_sub ht]


theorem Ordered.recip {x : B} (hx : Ordered x) (hl : 0 < x.lo) :
    Ordered x.recip := by
  have hh := Int.lt_of_lt_of_le hl hx
  have hn : 0 < unit*unit := by decide +kernel
  have h := Int.ediv_mul_le (unit*unit) (Int.ne_of_gt hh)
  have ht := Int.ediv_mul_le (-(unit*unit)) (Int.ne_of_gt hl)
  have hl' := Int.ediv_nonneg (Int.le_of_lt hn) (Int.le_of_lt hh)
  have h1 := Int.le_trans (Int.mul_le_mul_of_nonneg_left hx hl') h
  rw [B.recip,if_pos hl]
  change unit*unit/x.hi ≤ -(-(unit*unit)/x.lo)
  apply Int.le_of_mul_le_mul_right _ hl
  rw [Int.neg_mul]
  omega

theorem price_ordered {a b : Nat} (i : Nat) (hab : a ≤ b) :
    Ordered (price i (interval a b)) := by
  unfold price
  rw [z_interval i hab]
  have ha : 0 < alpha.lo := by decide +kernel
  have haa : Ordered alpha := by unfold Ordered; decide +kernel
  have ho : Ordered (alpha + interval (zlo i a) (zhi i b)) :=
    Int.add_le_add haa (Int.ofNat_le.mpr (ordered_z i hab))
  have hpos : 0 < (alpha + interval (zlo i a) (zhi i b)).lo := by
    change 0 < alpha.lo + (zlo i a : Int)
    omega
  exact Int.sub_le_sub (ho.recip hpos) (mul_ordered _ _)

def pay (i a b u : Nat) :=
  loP (scale-d1) (priceLo i a b) + loP d0 u

theorem pay_exact {i a b : Nat} (u : Nat) (hab : a ≤ b) (hz : zlo i a ≤ scale)
    (ht : tax i a ≤ lowRecip i b) :
    updateU i (interval a b) u = (pay i a b u : Int) := by
  have hp := low_price i hab hz ht
  have hnn : 0 ≤ (price i (interval a b)).lo := by rw [hp]; exact Int.natCast_nonneg _
  have ho : Ordered (C 1-pulse) := by unfold Ordered; decide +kernel
  have hlo : 0 ≤ (C 1-pulse).lo := by decide +kernel
  have hpo : Ordered pulse := by unfold Ordered; decide +kernel
  have hp0 : 0 ≤ pulse.lo := by decide +kernel
  change ((C 1-pulse)*price i (interval a b)).lo + (pulse*pt u).lo = _
  rw [mulLo ho (price_ordered i hab) hlo hnn, hp, mulLo hpo (Int.le_refl _) hp0
    (Int.natCast_nonneg _)]
  simp only [pay,loP,Int.natCast_add,Int.natCast_ediv,Int.natCast_mul]
  rfl

theorem make_pay (i : Nat) (hi : i < stop) :
    (item makeTable i).u = updateU i (item makeTable i).v (item makeTable (i+1)).u := by
  rw [make_eq]
  exact backward_link (Nat.le_refl _) (by omega) hi

def segment : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0,_,a,b,u => some (a,b,u)
  | n+1,i,a,b,u =>
    let a' := loP d0 a
    let b' := hiP d1 b
    if a ≤ b && b' ≤ scale && zlo i a ≤ scale && tax i a ≤ lowRecip i b then
      match segment n (i+1) a' b' u with
      | none => none
      | some (c,d,v) => some (c,d,pay i a b v)
    else none

def Run (i n a b u c d v : Nat) : Prop :=
    (item makeTable i).v = interval a b →
      (item makeTable (i+n)).v = interval c d ∧
        ((item makeTable (i+n)).u = v → (item makeTable i).u = u)

theorem segment_sound {i n a b u c d v : Nat} (hi : i+n ≤ stop)
    (h : segment n i a b v = some (c,d,u)) : Run i n a b u c d v := by
  induction n generalizing i a b u with
  | zero =>
    simp only [segment, Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact fun he => ⟨he,id⟩
  | succ n ih =>
    rw [segment] at h
    split at h
    · rename_i hk
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hk
      obtain ⟨⟨⟨hab,hhi⟩,hz⟩,ht⟩ := hk
      split at h
      · contradiction
      · rename_i c' d' v' he
        simp only [Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        intro hv
        have hn : i < stop := by omega
        have hv' := make_link i hn
        rw [hv,updateV_interval hab hhi] at hv'
        obtain ⟨hV,hU⟩ := ih (by omega) he hv'
        rw [show i+1+n = i+(n+1) by omega] at hV hU
        refine ⟨hV,fun hu => ?_⟩
        rw [make_pay i hn,hv,hU hu,pay_exact _ hab hz ht]
    · contradiction


structure Row where
  index : Nat
  lower : Nat
  upper : Nat
  avg : Nat

def Disc (r : Row) : Prop := (item makeTable r.index).v = interval r.lower r.upper
def Avg (r : Row) : Prop := (item makeTable r.index).u = r.avg
def Correct (r : Row) : Prop := Disc r ∧ Avg r

inductive Book
  | leaf (r : Row)
  | join (cut : Nat) (l r : Book)

def Book.lookup (i : Nat) : Book → Option Row
  | .leaf r => if i = r.index then some r else none
  | .join k l r => if i < k then l.lookup i else r.lookup i

def Book.Valid (b : Book) : Prop :=
  ∀ i r, b.lookup i = some r → i = r.index ∧ Correct r

theorem leaf_valid {r : Row} (h : Correct r) : (Book.leaf r).Valid := by
  intro i s he
  rw [Book.lookup] at he
  split at he
  · cases he
    exact ⟨by assumption,h⟩
  · contradiction

theorem join_valid {l r : Book} (k : Nat) (hl : l.Valid) (hr : r.Valid) :
    (Book.join k l r).Valid := by
  intro i s he
  rw [Book.lookup] at he
  split at he
  · exact hl _ _ he
  · exact hr _ _ he

def Transfer (l r : Row) (b : Book) : Prop :=
  Disc l → Disc r ∧ (Avg r → Avg l ∧ b.Valid)

theorem transfer_page {l r : Row} (len : Nat) (he : l.index + len = r.index)
    (hn : r.index ≤ stop)
    (h : segment len l.index l.lower l.upper r.avg = some (r.lower,r.upper,l.avg)) :
    Transfer l r (.leaf l) := by
  have H := segment_sound (i:=l.index) (n:=len) (by omega) h
  intro hd
  obtain ⟨hV,hU⟩ := H hd
  rw [he] at hV hU
  exact ⟨hV,fun ha => ⟨hU ha,leaf_valid ⟨hd,hU ha⟩⟩⟩

theorem transfer_join {a b c : Row} {l r : Book} (f : Transfer a b l) (g : Transfer b c r) :
    Transfer a c (.join b.index l r) := by
  intro hd
  obtain ⟨hm,h₁⟩ := f hd
  obtain ⟨he,h₂⟩ := g hm
  refine ⟨he,fun ht => ?_⟩
  obtain ⟨hb,hr⟩ := h₂ ht
  obtain ⟨ha,hl⟩ := h₁ hb
  exact ⟨ha,join_valid _ hl hr⟩

theorem first : Disc ⟨0,1099511627776,1099511627776,996410666743⟩ := by
  change (item makeTable 0).v = interval scale scale
  rw [make_eq,backward_v,forward_zero]
  rfl

theorem last {r : Row} (he : r = ⟨98304,0,4096,2807438405307⟩) (h : Disc r) : Avg r := by
  subst r
  change (item makeTable stop).v = interval 0 4096 at h
  change (item makeTable stop).u = 2807438405307
  have hb : (item makeTable stop).u = (price stop (item makeTable stop).v).lo := by
    rw [make_eq]
    exact backward_end (Nat.le_refl _)
  rw [hb,h]
  decide +kernel

set_option maxHeartbeats 5500000
set_option maxRecDepth 20000

private def r0 : Row := ⟨0,1099511627776,1099511627776,996410666743⟩
private def r12 : Row := ⟨12,1096295116284,1096295116331,996929366178⟩
private def r24 : Row := ⟨24,1093088014372,1093088014467,997449582691⟩
private def r36 : Row := ⟨36,1089890294518,1089890294661,997971315773⟩
private def r48 : Row := ⟨48,1086701929275,1086701929465,998494564939⟩
private def r72 : Row := ⟨72,1080353153232,1080353153513,999545609717⟩
private def r96 : Row := ⟨96,1074041468277,1074041468650,1000602713674⟩
private def r120 : Row := ⟨120,1067766657715,1067766658180,1001665873826⟩
private def r144 : Row := ⟨144,1061528506118,1061528506671,1002735087561⟩
private def r168 : Row := ⟨168,1055326799312,1055326799956,1003810352626⟩
private def r192 : Row := ⟨192,1049161324378,1049161325113,1004891667081⟩
private def r216 : Row := ⟨216,1043031869649,1043031870467,1005979029318⟩
private def r240 : Row := ⟨240,1036938224676,1036938225585,1007072438019⟩
private def r264 : Row := ⟨264,1030880180256,1030880181250,1008171892145⟩
private def r288 : Row := ⟨288,1024857528399,1024857529477,1009277390940⟩
private def r312 : Row := ⟨312,1018870062332,1018870063496,1010388933885⟩
private def r336 : Row := ⟨336,1012917576493,1012917577741,1011506520713⟩
private def r360 : Row := ⟨360,1006999866520,1006999867850,1012630151376⟩
private def r384 : Row := ⟨384,1001116729246,1001116730656,1013759826043⟩
private def r408 : Row := ⟨408,995267962683,995267964172,1014895545071⟩
private def r432 : Row := ⟨432,989453366031,989453367603,1016037309020⟩
private def r456 : Row := ⟨456,983672739663,983672741316,1017185118609⟩
private def r480 : Row := ⟨480,977925885114,977925886848,1018338974731⟩
private def r504 : Row := ⟨504,972212605084,972212606895,1019498878429⟩
private def r528 : Row := ⟨528,966532703418,966532705308,1020664830876⟩
private def r552 : Row := ⟨552,960885985115,960885987079,1021836833389⟩
private def r576 : Row := ⟨576,955272256310,955272258348,1023014887397⟩
private def r600 : Row := ⟨600,949691324266,949691326381,1024198994433⟩
private def r624 : Row := ⟨624,944142997379,944142999568,1025389156137⟩
private def r648 : Row := ⟨648,938627085166,938627087427,1026585374239⟩
private def r672 : Row := ⟨672,933143398249,933143400582,1027787650551⟩
private def r696 : Row := ⟨696,927691748355,927691750760,1028995986946⟩
private def r720 : Row := ⟨720,922271948323,922271950799,1030210385366⟩
private def r744 : Row := ⟨744,916883812078,916883814624,1031430847815⟩
private def r768 : Row := ⟨768,911527154630,911527157244,1032657376336⟩
private def r792 : Row := ⟨792,906201792074,906201794756,1033889973011⟩
private def r816 : Row := ⟨816,900907541578,900907544325,1035128639956⟩
private def r840 : Row := ⟨840,895644221375,895644224191,1036373379308⟩
private def r864 : Row := ⟨864,890411650765,890411653646,1037624193222⟩
private def r888 : Row := ⟨888,885209650100,885209653044,1038881083860⟩
private def r912 : Row := ⟨912,880038040782,880038043790,1040144053393⟩
private def r936 : Row := ⟨936,874896645257,874896648331,1041413103984⟩
private def r960 : Row := ⟨960,869785287015,869785290151,1042688237789⟩
private def r984 : Row := ⟨984,864703790567,864703793763,1043969456945⟩
private def r1008 : Row := ⟨1008,859651981451,859651984707,1045256763565⟩
private def r1032 : Row := ⟨1032,854629686227,854629689544,1046550159746⟩
private def r1044 : Row := ⟨1044,852129552402,852129555749,1047199142062⟩
private def r1056 : Row := ⟨1056,849636732469,849636735848,1047849647536⟩
private def r1080 : Row := ⟨1080,844672948758,844672952197,1049155228951⟩
private def r1104 : Row := ⟨1104,839738164674,839738168172,1050466905967⟩
private def r1128 : Row := ⟨1128,834832210795,834832214350,1051784680505⟩
private def r1152 : Row := ⟨1152,829954918690,829954922299,1053108554441⟩
private def r1176 : Row := ⟨1176,825106120904,825106124572,1054438529575⟩
private def r1200 : Row := ⟨1200,820285650972,820285654696,1055774607666⟩
private def r1212 : Row := ⟨1212,817885987193,817885990946,1056444935850⟩
private def r1224 : Row := ⟨1224,815493343391,815493347170,1057116790394⟩
private def r1248 : Row := ⟨1248,810729033634,810729037468,1058465079365⟩
private def r1260 : Row := ⟨1260,808357326785,808357330647,1059141514176⟩
private def r1272 : Row := ⟨1272,805992558127,805992562016,1059819476113⟩
private def r1284 : Row := ⟨1284,803634707364,803634711280,1060498965356⟩
private def r1296 : Row := ⟨1296,801283754258,801283758202,1061179982084⟩
private def r1308 : Row := ⟨1308,798939678631,798939682602,1061862526463⟩
private def r1320 : Row := ⟨1320,796602460362,796602464360,1062546598654⟩
private def r1344 : Row := ⟨1344,791948515720,791948519773,1063919327099⟩
private def r1368 : Row := ⟨1368,787321760555,787321764660,1065298168610⟩
private def r1392 : Row := ⟨1392,782722036010,782722040168,1066683124281⟩
private def r1416 : Row := ⟨1416,778149184174,778149188381,1068074195113⟩
private def r1440 : Row := ⟨1440,773603048048,773603052304,1069471381992⟩
private def r1464 : Row := ⟨1464,769083471550,769083475855,1070874685712⟩
private def r1488 : Row := ⟨1488,764590299510,764590303864,1072284106954⟩
private def r1512 : Row := ⟨1512,760123377669,760123382071,1073699646286⟩
private def r1524 : Row := ⟨1524,757899712615,757899717041,1074409710383⟩
private def r1536 : Row := ⟨1536,755682552670,755682557120,1075121304162⟩
private def r1560 : Row := ⟨1560,751267672046,751267676544,1076549080919⟩
private def r1572 : Row := ⟨1572,749069913475,749069917996,1077265263951⟩
private def r1584 : Row := ⟨1584,746878584226,746878588771,1077982976777⟩
private def r1608 : Row := ⟨1608,742515138522,742515143114,1079422991840⟩
private def r1620 : Row := ⟨1620,740342984612,740342989226,1080145294066⟩
private def r1632 : Row := ⟨1632,738177185122,738177189758,1080869126076⟩
private def r1656 : Row := ⟨1656,733864575098,733864579779,1082321379330⟩
private def r1668 : Row := ⟨1668,731717727549,731717732252,1083049800507⟩
private def r1680 : Row := ⟨1680,729577160388,729577165113,1083779751322⟩
private def r1704 : Row := ⟨1704,725314793793,725314798563,1085244241634⟩
private def r1716 : Row := ⟨1716,723192957777,723192962568,1085978780993⟩
private def r1728 : Row := ⟨1728,721077328979,721077333792,1086714849717⟩
private def r1752 : Row := ⟨1752,716864620463,716864625316,1088191574889⟩
private def r1764 : Row := ⟨1764,714767504584,714767509457,1088932231130⟩
private def r1776 : Row := ⟨1776,712676523607,712676528502,1089674416324⟩
private def r1800 : Row := ⟨1800,708512894628,708512899562,1091163373061⟩
private def r1812 : Row := ⟨1812,706440210888,706440215843,1091910144329⟩
private def r1824 : Row := ⟨1824,704373590578,704373595553,1092658443995⟩
private def r1848 : Row := ⟨1848,700258469346,700258474362,1094159627874⟩
private def r1872 : Row := ⟨1872,696167389650,696167394707,1095666923310⟩
private def r1896 : Row := ⟨1896,692100211031,692100216129,1097180328756⟩
private def r1920 : Row := ⟨1920,688056793858,688056798994,1098699842529⟩
private def r1944 : Row := ⟨1944,684036999306,684037004481,1100225462788⟩
private def r1968 : Row := ⟨1968,680040689370,680040694581,1101757187541⟩
private def r1992 : Row := ⟨1992,676067726845,676067732092,1103295014645⟩
private def r2016 : Row := ⟨2016,672117975329,672117980612,1104838941797⟩
private def r2040 : Row := ⟨2040,668191299219,668191304538,1106388966542⟩
private def r2064 : Row := ⟨2064,664287563703,664287569058,1107945086274⟩
private def r2088 : Row := ⟨2088,660406634754,660406640145,1109507298222⟩
private def r2112 : Row := ⟨2112,656548379133,656548384561,1111075599453⟩
private def r2136 : Row := ⟨2136,652712664377,652712669841,1112649986884⟩
private def r2160 : Row := ⟨2160,648899358795,648899364297,1114230457261⟩
private def r2184 : Row := ⟨2184,645108331471,645108337002,1115817007166⟩
private def r2208 : Row := ⟨2208,641339452245,641339457811,1117409633027⟩
private def r2232 : Row := ⟨2232,637592591724,637592597323,1119008331099⟩
private def r2256 : Row := ⟨2256,633867621272,633867626903,1120613097476⟩
private def r2280 : Row := ⟨2280,630164413002,630164418663,1122223928085⟩
private def r2304 : Row := ⟨2304,626482839772,626482845462,1123840818682⟩
private def r2328 : Row := ⟨2328,622822775181,622822780906,1125463764864⟩
private def r2352 : Row := ⟨2352,619184093579,619184099332,1127092762052⟩
private def r2376 : Row := ⟨2376,615566670034,615566675819,1128727805500⟩
private def r2400 : Row := ⟨2400,611970380354,611970386173,1130368890289⟩
private def r2424 : Row := ⟨2424,608395101072,608395106917,1132016011342⟩
private def r2448 : Row := ⟨2448,604840709436,604840715313,1133669163400⟩
private def r2472 : Row := ⟨2472,601307083420,601307089325,1135328341033⟩
private def r2496 : Row := ⟨2496,597794101703,597794107636,1136993538646⟩
private def r2520 : Row := ⟨2520,594301643676,594301649636,1138664750463⟩
private def r2544 : Row := ⟨2544,590829589435,590829595423,1140341970537⟩
private def r2568 : Row := ⟨2568,587377819775,587377825790,1142025192756⟩
private def r2592 : Row := ⟨2592,583946216187,583946222231,1143714410825⟩
private def r2616 : Row := ⟨2616,580534660861,580534666931,1145409618284⟩
private def r2640 : Row := ⟨2640,577143036666,577143042764,1147110808490⟩
private def r2664 : Row := ⟨2664,573771227162,573771233288,1148817974633⟩
private def r2688 : Row := ⟨2688,570419116589,570419122741,1150531109719⟩
private def r2712 : Row := ⟨2712,567086589858,567086596037,1152250206597⟩
private def r2736 : Row := ⟨2736,563773532555,563773538758,1153975257918⟩
private def r2760 : Row := ⟨2760,560479830937,560479837165,1155706256175⟩
private def r2784 : Row := ⟨2784,557205371921,557205378173,1157443193683⟩
private def r2808 : Row := ⟨2808,553950043089,553950049365,1159186062567⟩
private def r2832 : Row := ⟨2832,550713732676,550713738976,1160934854798⟩
private def r2856 : Row := ⟨2856,547496329573,547496335896,1162689562157⟩
private def r2880 : Row := ⟨2880,544297723321,544297729668,1164450176256⟩
private def r2904 : Row := ⟨2904,541117804103,541117810470,1166216688530⟩
private def r2928 : Row := ⟨2928,537956462742,537956469130,1167989090236⟩
private def r2952 : Row := ⟨2952,534813590700,534813597111,1169767372458⟩
private def r2976 : Row := ⟨2976,531689080078,531689086511,1171551526106⟩
private def r3000 : Row := ⟨3000,528582823608,528582830062,1173341541905⟩
private def r3024 : Row := ⟨3024,525494714638,525494721116,1175137410417⟩
private def r3048 : Row := ⟨3048,522424647148,522424653650,1176939122026⟩
private def r3072 : Row := ⟨3072,519372515738,519372522260,1178746666932⟩
private def r3096 : Row := ⟨3096,516338215620,516338222161,1180560035166⟩
private def r3120 : Row := ⟨3120,513321642617,513321649178,1182379216589⟩
private def r3144 : Row := ⟨3144,510322693168,510322699746,1184204200876⟩
private def r3168 : Row := ⟨3168,507341264308,507341270902,1186034977538⟩
private def r3192 : Row := ⟨3192,504377253674,504377260290,1187871535906⟩
private def r3216 : Row := ⟨3216,501430559513,501430566144,1189713865140⟩
private def r3264 : Row := ⟨3264,495588716517,495588723181,1193415791970⟩
private def r3312 : Row := ⟨3312,489814933053,489814939749,1197140667815⟩
private def r3360 : Row := ⟨3360,484108416201,484108422932,1200888399703⟩
private def r3408 : Row := ⟨3408,478468382286,478468389049,1204658891904⟩
private def r3456 : Row := ⟨3456,472894056759,472894063548,1208452045928⟩
private def r3504 : Row := ⟨3504,467384674090,467384680911,1212267760556⟩
private def r3552 : Row := ⟨3552,461939477675,461939484523,1216105931851⟩
private def r3600 : Row := ⟨3600,456557719716,456557726592,1219966453154⟩
private def r3648 : Row := ⟨3648,451238661141,451238668040,1223849215113⟩
private def r3696 : Row := ⟨3696,445981571474,445981578394,1227754105679⟩
private def r3744 : Row := ⟨3744,440785728755,440785735699,1231681010154⟩
private def r3792 : Row := ⟨3792,435650419439,435650426406,1235629811181⟩
private def r3840 : Row := ⟨3840,430574938287,430574945280,1239600388766⟩
private def r3888 : Row := ⟨3888,425558588282,425558595294,1243592620287⟩
private def r3936 : Row := ⟨3936,420600680527,420600687556,1247606380535⟩
private def r3984 : Row := ⟨3984,415700534144,415700541193,1251641541709⟩
private def r4032 : Row := ⟨4032,410857476193,410857483267,1255697973448⟩
private def r4080 : Row := ⟨4080,406070841578,406070848672,1259775542844⟩
private def r4128 : Row := ⟨4128,401339972946,401339980060,1263874114458⟩
private def r4176 : Row := ⟨4176,396664220601,396664227737,1267993550356⟩
private def r4224 : Row := ⟨4224,392042942424,392042949578,1272133710109⟩
private def r4272 : Row := ⟨4272,387475503770,387475510940,1276294450828⟩
private def r4320 : Row := ⟨4320,382961277382,382961284572,1280475627178⟩
private def r4368 : Row := ⟨4368,378499643328,378499650533,1284677091414⟩
private def r4416 : Row := ⟨4416,374089988888,374089996103,1288898693374⟩
private def r4464 : Row := ⟨4464,369731708478,369731715707,1293140280542⟩
private def r4512 : Row := ⟨4512,365424203571,365424210812,1297401698032⟩
private def r4560 : Row := ⟨4560,361166882617,361166889869,1301682788632⟩
private def r4608 : Row := ⟨4608,356959160954,356959168218,1305983392825⟩
private def r4656 : Row := ⟨4656,352800460733,352800468008,1310303348821⟩
private def r4704 : Row := ⟨4704,348690210839,348690218122,1314642492561⟩
private def r4752 : Row := ⟨4752,344627846808,344627854096,1319000657767⟩
private def r4776 : Row := ⟨4776,342614447396,342614454686,1321186820846⟩
private def r4800 : Row := ⟨4800,340612810749,340612818043,1323377675932⟩
private def r4824 : Row := ⟨4824,338622868150,338622875447,1325573201624⟩
private def r4848 : Row := ⟨4848,336644551278,336644558576,1327773376381⟩
private def r4872 : Row := ⟨4872,334677792215,334677799515,1329978178532⟩
private def r4896 : Row := ⟨4896,332722523431,332722530734,1332187586276⟩
private def r4920 : Row := ⟨4920,330778677805,330778685109,1334401577676⟩
private def r4944 : Row := ⟨4944,328846188593,328846195900,1336620130661⟩
private def r4992 : Row := ⟨4992,325015014425,325015021734,1341070832458⟩
private def r5040 : Row := ⟨5040,321228474784,321228482097,1345539512532⟩
private def r5088 : Row := ⟨5088,317486049668,317486056989,1350025989668⟩
private def r5136 : Row := ⟨5136,313787225126,313787232449,1354530080646⟩
private def r5184 : Row := ⟨5184,310131493193,310131500517,1359051600244⟩
private def r5232 : Row := ⟨5232,306518351823,306518359153,1363590361272⟩
private def r5280 : Row := ⟨5280,302947304830,302947312160,1368146174605⟩
private def r5328 : Row := ⟨5328,299417861796,299417869128,1372718849182⟩
private def r5376 : Row := ⟨5376,295929538015,295929545348,1377308192076⟩
private def r5424 : Row := ⟨5424,292481854436,292481861769,1381914008494⟩
private def r5472 : Row := ⟨5472,289074337591,289074344924,1386536101815⟩
private def r5520 : Row := ⟨5520,285706519520,285706526853,1391174273622⟩
private def r5568 : Row := ⟨5568,282377937718,282377945051,1395828323715⟩
private def r5616 : Row := ⟨5616,279088135070,279088142398,1400498050160⟩
private def r5664 : Row := ⟨5664,275836659780,275836667108,1405183249319⟩
private def r5712 : Row := ⟨5712,272623065327,272623072652,1409883715866⟩
private def r5760 : Row := ⟨5760,269446910382,269446917705,1414599242813⟩
private def r5808 : Row := ⟨5808,266307758766,266307766084,1419329621558⟩
private def r5856 : Row := ⟨5856,263205179376,263205186690,1424074641914⟩
private def r5904 : Row := ⟨5904,260138746130,260138753443,1428834092112⟩
private def r5952 : Row := ⟨5952,257108037911,257108045217,1433607758866⟩
private def r6000 : Row := ⟨6000,254112638513,254112645815,1438395427393⟩
private def r6048 : Row := ⟨6048,251152136575,251152143874,1443196881433⟩
private def r6096 : Row := ⟨6096,248226125530,248226132824,1448011903285⟩
private def r6144 : Row := ⟨6144,245334203545,245334210832,1452840273849⟩
private def r6192 : Row := ⟨6192,242475973472,242475980751,1457681772656⟩
private def r6240 : Row := ⟨6240,239651042784,239651050055,1462536177868⟩
private def r6336 : Row := ⟨6336,234099532300,234099539566,1472282813735⟩
private def r6432 : Row := ⟨6432,228676622416,228676629672,1482078381237⟩
private def r6528 : Row := ⟨6528,223379334110,223379341351,1491921060714⟩
private def r6624 : Row := ⟨6624,218204757355,218204764583,1501809014104⟩
private def r6720 : Row := ⟨6720,213150049541,213150056751,1511740386000⟩
private def r6816 : Row := ⟨6816,208212433909,208212441093,1521713304716⟩
private def r6864 : Row := ⟨6864,205786685554,205786692728,1526714755024⟩
private def r6912 : Row := ⟨6912,203389198025,203389205185,1531725883311⟩
private def r6960 : Row := ⟨6960,201019642067,201019649218,1536746451497⟩
private def r7008 : Row := ⟨7008,198677692278,198677699415,1541776220712⟩
private def r7056 : Row := ⟨7056,196363027024,196363034155,1546814951274⟩
private def r7104 : Row := ⟨7104,194075328441,194075335564,1551862402778⟩
private def r7152 : Row := ⟨7152,191814282350,191814289465,1556918334082⟩
private def r7200 : Row := ⟨7200,189579578245,189579585346,1561982503378⟩
private def r7248 : Row := ⟨7248,187370909231,187370916324,1567054668199⟩
private def r7296 : Row := ⟨7296,185187971995,185187979074,1572134585473⟩
private def r7344 : Row := ⟨7344,183030466747,183030473812,1577222011545⟩
private def r7392 : Row := ⟨7392,180898097193,180898104250,1582316702224⟩
private def r7440 : Row := ⟨7440,178790570500,178790577545,1587418412804⟩
private def r7488 : Row := ⟨7488,176707597232,176707604268,1592526898105⟩
private def r7536 : Row := ⟨7536,174648891341,174648898365,1597641912506⟩
private def r7584 : Row := ⟨7584,172614170099,172614177112,1602763209983⟩
private def r7632 : Row := ⟨7632,170603154078,170603161080,1607890544138⟩
private def r7680 : Row := ⟨7680,168615567099,168615574097,1613023668243⟩
private def r7728 : Row := ⟨7728,166651136212,166651143200,1618162335250⟩
private def r7776 : Row := ⟨7776,164709591640,164709598613,1623306297861⟩
private def r7824 : Row := ⟨7824,162790666744,162790673709,1628455308544⟩
private def r7872 : Row := ⟨7872,160894098004,160894104959,1633609119577⟩
private def r7920 : Row := ⟨7920,159019624951,159019631900,1638767483046⟩
private def r7968 : Row := ⟨7968,157166990177,157166997114,1643930150940⟩
private def r8016 : Row := ⟨8016,155335939253,155335946179,1649096875139⟩
private def r8064 : Row := ⟨8064,153526220718,153526227632,1654267407460⟩
private def r8112 : Row := ⟨8112,151737586041,151737592944,1659441499711⟩
private def r8160 : Row := ⟨8160,149969789587,149969796481,1664618903698⟩
private def r8208 : Row := ⟨8208,148222588586,148222595472,1669799371274⟩
private def r8256 : Row := ⟨8256,146495743094,146495749973,1674982654378⟩
private def r8304 : Row := ⟨8304,144789015967,144789022826,1680168505051⟩
private def r8352 : Row := ⟨8352,143102172808,143102179656,1685356675491⟩
private def r8400 : Row := ⟨8400,141434981967,141434988806,1690546918072⟩
private def r8448 : Row := ⟨8448,139787214489,139787221315,1695738985391⟩
private def r8496 : Row := ⟨8496,138158644082,138158650899,1700932630291⟩
private def r8544 : Row := ⟨8544,136549047098,136549053902,1706127605903⟩
private def r8592 : Row := ⟨8592,134958202486,134958209284,1711323665682⟩
private def r8640 : Row := ⟨8640,133385891777,133385898558,1716520563417⟩
private def r8688 : Row := ⟨8688,131831899041,131831905810,1721718053308⟩
private def r8736 : Row := ⟨8736,130296010872,130296017623,1726915889951⟩
private def r8784 : Row := ⟨8784,128778016339,128778023076,1732113828412⟩
private def r8832 : Row := ⟨8832,127277706981,127277713701,1737311624240⟩
private def r8880 : Row := ⟨8880,125794876753,125794883461,1742509033501⟩
private def r8928 : Row := ⟨8928,124329322022,124329328717,1747705812820⟩
private def r8976 : Row := ⟨8976,122880841521,122880848201,1752901719397⟩
private def r9024 : Row := ⟨9024,121449236329,121449242997,1758096511060⟩
private def r9072 : Row := ⟨9072,120034309839,120034316494,1763289946296⟩
private def r9120 : Row := ⟨9120,118635867748,118635874387,1768481784256⟩
private def r9168 : Row := ⟨9168,117253717999,117253724623,1773671784816⟩
private def r9216 : Row := ⟨9216,115887670785,115887677390,1778859708607⟩
private def r9264 : Row := ⟨9264,114537538501,114537545088,1784045317030⟩
private def r9312 : Row := ⟨9312,113203135730,113203142306,1789228372310⟩
private def r9360 : Row := ⟨9360,111884279224,111884285787,1794408637500⟩
private def r9408 : Row := ⟨9408,110580787865,110580794411,1799585876539⟩
private def r9456 : Row := ⟨9456,109292482641,109292489169,1804759854265⟩
private def r9504 : Row := ⟨9504,108019186624,108019193140,1809930336452⟩
private def r9552 : Row := ⟨9552,106760724958,106760731460,1815097089844⟩
private def r9600 : Row := ⟨9600,105516924814,105516931303,1820259882185⟩
private def r9648 : Row := ⟨9648,104287615381,104287621855,1825418482232⟩
private def r9696 : Row := ⟨9696,103072627835,103072634297,1830572659812⟩
private def r9744 : Row := ⟨9744,101871795321,101871801772,1835722185838⟩
private def r9792 : Row := ⟨9792,100684952928,100684959370,1840866832327⟩
private def r9840 : Row := ⟨9840,99511937672,99511944099,1846006372443⟩
private def r9888 : Row := ⟨9888,98352588457,98352594866,1851140580537⟩
private def r9936 : Row := ⟨9936,97206746069,97206752464,1856269232136⟩
private def r9984 : Row := ⟨9984,96074253150,96074259528,1861392104017⟩
private def r10032 : Row := ⟨10032,94954954174,94954960535,1866508974208⟩
private def r10080 : Row := ⟨10080,93848695427,93848701772,1871619622011⟩
private def r10128 : Row := ⟨10128,92755324985,92755331312,1876723828056⟩
private def r10176 : Row := ⟨10176,91674692696,91674699005,1881821374300⟩
private def r10224 : Row := ⟨10224,90606650153,90606656446,1886912044066⟩
private def r10272 : Row := ⟨10272,89551050680,89551056955,1891995622065⟩
private def r10320 : Row := ⟨10320,88507749313,88507755576,1897071894434⟩
private def r10368 : Row := ⟨10368,87476602776,87476609025,1902140648734⟩
private def r10416 : Row := ⟨10416,86457469462,86457475694,1907201673999⟩
private def r10464 : Row := ⟨10464,85450209407,85450215626,1912254760770⟩
private def r10512 : Row := ⟨10512,84454684286,84454690496,1917299701076⟩
private def r10560 : Row := ⟨10560,83470757387,83470763581,1922336288505⟩
private def r10608 : Row := ⟨10608,82498293586,82498299763,1927364318199⟩
private def r10656 : Row := ⟨10656,81537159329,81537165493,1932383586885⟩
private def r10704 : Row := ⟨10704,80587222621,80587228775,1937393892901⟩
private def r10752 : Row := ⟨10752,79648353013,79648359156,1942395036211⟩
private def r10800 : Row := ⟨10800,78720421569,78720427694,1947386818444⟩
private def r10848 : Row := ⟨10848,77803300849,77803306966,1952369042881⟩
private def r10944 : Row := ⟨10944,76000989278,76000995367,1962304040039⟩
private def r11040 : Row := ⟨11040,74240428209,74240434269,1972198488298⟩
private def r11136 : Row := ⟨11136,72520650491,72520656526,1982050876352⟩
private def r11232 : Row := ⟨11232,70840711382,70840717395,1991859721580⟩
private def r11328 : Row := ⟨11328,69199688026,69199694012,2001623570648⟩
private def r11424 : Row := ⟨11424,67596678930,67596684889,2011341000052⟩
private def r11520 : Row := ⟨11520,66030803500,66030809433,2021010616645⟩
private def r11616 : Row := ⟨11616,64501201533,64501207444,2030631058161⟩
private def r11712 : Row := ⟨11712,63007032760,63007038642,2040200993631⟩
private def r11808 : Row := ⟨11808,61547476369,61547482225,2049719123879⟩
private def r11904 : Row := ⟨11904,60121730565,60121736402,2059184181894⟩
private def r12000 : Row := ⟨12000,58729012126,58729017934,2068594933217⟩
private def r12096 : Row := ⟨12096,57368555978,57368561757,2077950176273⟩
private def r12192 : Row := ⟨12192,56039614764,56039620513,2087248742718⟩
private def r12288 : Row := ⟨12288,54741458434,54741464159,2096489497729⟩
private def r12384 : Row := ⟨12384,53473373870,53473379569,2105671340204⟩
private def r12480 : Row := ⟨12480,52234664447,52234670125,2114793203044⟩
private def r12576 : Row := ⟨12576,51024649699,51024655354,2123854053337⟩
private def r12672 : Row := ⟨12672,49842664914,49842670543,2132852892497⟩
private def r12768 : Row := ⟨12768,48688060780,48688066381,2141788756418⟩
private def r12816 : Row := ⟨12816,48120827666,48120833256,2146232780833⟩
private def r12864 : Row := ⟨12864,47560203019,47560208599,2150660715576⟩
private def r12912 : Row := ⟨12912,47006109844,47006115414,2155072449869⟩
private def r12960 : Row := ⟨12960,46458472051,46458477612,2159467875106⟩
private def r13008 : Row := ⟨13008,45917214436,45917219981,2163846884857⟩
private def r13056 : Row := ⟨13056,45382262658,45382268194,2168209374842⟩
private def r13104 : Row := ⟨13104,44853543258,44853548786,2172555242973⟩
private def r13152 : Row := ⟨13152,44330983626,44330989145,2176884389323⟩
private def r13200 : Row := ⟨13200,43814511997,43814517503,2181196716131⟩
private def r13248 : Row := ⟨13248,43304057447,43304062942,2185492127797⟩
private def r13344 : Row := ⟨13344,42300919990,42300925460,2194031834184⟩
private def r13440 : Row := ⟨13440,41321020185,41321025632,2202502786985⟩
private def r13536 : Row := ⟨13536,40363819732,40363825164,2210904299203⟩
private def r13632 : Row := ⟨13632,39428792806,39428798222,2219235718217⟩
private def r13728 : Row := ⟨13728,38515425755,38515431154,2227496425630⟩
private def r13824 : Row := ⟨13824,37623216828,37623222205,2235685837085⟩
private def r13920 : Row := ⟨13920,36751675897,36751681259,2243803402092⟩
private def r14016 : Row := ⟨14016,35900324194,35900329534,2251848603784⟩
private def r14112 : Row := ⟨14112,35068694031,35068699358,2259820958663⟩
private def r14208 : Row := ⟨14208,34256328562,34256333864,2267720016328⟩
private def r14304 : Row := ⟨14304,33462781517,33462786803,2275545359211⟩
private def r14400 : Row := ⟨14400,32687616970,32687622240,2283296602234⟩
private def r14496 : Row := ⟨14496,31930409084,31930414339,2290973392472⟩
private def r14592 : Row := ⟨14592,31190741904,31190747138,2298575408821⟩
private def r14688 : Row := ⟨14688,30468209101,30468214315,2306102361577⟩
private def r14784 : Row := ⟨14784,29762413753,29762418949,2313553992118⟩
private def r14880 : Row := ⟨14880,29072968134,29072973311,2320930072413⟩
private def r14976 : Row := ⟨14976,28399493503,28399498666,2328230404618⟩
private def r15072 : Row := ⟨15072,27741619896,27741625044,2335454820667⟩
private def r15168 : Row := ⟨15168,27098985912,27098991047,2342603181773⟩
private def r15264 : Row := ⟨15264,26471238529,26471243646,2349675377947⟩
private def r15360 : Row := ⟨15360,25858032900,25858038003,2356671327552⟩
private def r15456 : Row := ⟨15456,25259032161,25259037249,2363590976768⟩
private def r15552 : Row := ⟨15552,24673907266,24673912334,2370434299106⟩
private def r15648 : Row := ⟨15648,24102336772,24102341817,2377201294849⟩
private def r15744 : Row := ⟨15744,23544006692,23544011720,2383891990547⟩
private def r15840 : Row := ⟨15840,22998610315,22998615328,2390506438469⟩
private def r15936 : Row := ⟨15936,22465848029,22465853030,2397044716047⟩
private def r16032 : Row := ⟨16032,21945427171,21945432160,2403506925311⟩
private def r16128 : Row := ⟨16128,21437061854,21437066820,2409893192331⟩
private def r16224 : Row := ⟨16224,20940472802,20940477754,2416203666662⟩
private def r16320 : Row := ⟨16320,20455387223,20455392159,2422438520720⟩
private def r16416 : Row := ⟨16416,19981538637,19981543563,2428597949249⟩
private def r16512 : Row := ⟨16512,19518666746,19518671656,2434682168698⟩
private def r16608 : Row := ⟨16608,19066517270,19066522162,2440691416657⟩
private def r16704 : Row := ⟨16704,18624841827,18624846702,2446625951267⟩
private def r16896 : Row := ⟨16896,17771948130,17771952979,2458272012044⟩
private def r17088 : Row := ⟨17088,16958111284,16958116103,2469622804311⟩
private def r17280 : Row := ⟨17280,16181542732,16181547527,2480681071929⟩
private def r17472 : Row := ⟨17472,15440535847,15440540613,2491449830479⟩
private def r17664 : Row := ⟨17664,14733462143,14733466880,2501932348379⟩
private def r17856 : Row := ⟨17856,14058767690,14058772411,2512132128302⟩
private def r18048 : Row := ⟨18048,13414969753,13414974451,2522052888872⟩
private def r18240 : Row := ⟨18240,12800653464,12800658139,2531698546596⟩
private def r18432 : Row := ⟨18432,12214468773,12214473428,2541073198334⟩
private def r18624 : Row := ⟨18624,11655127423,11655132056,2550181104022⟩
private def r18816 : Row := ⟨18816,11121400186,11121404800,2559026670067⟩
private def r19008 : Row := ⟨19008,10612114098,10612118696,2567614433129⟩
private def r19200 : Row := ⟨19200,10126149913,10126154502,2575949044443⟩
private def r19392 : Row := ⟨19392,9662439647,9662444228,2584035254814⟩
private def r19584 : Row := ⟨19584,9219964229,9219968796,2591877900124⟩
private def r19776 : Row := ⟨19776,8797751237,8797755785,2599481887480⟩
private def r19968 : Row := ⟨19968,8394872780,8394877316,2606852181954⟩
private def r20160 : Row := ⟨20160,8010443466,8010447991,2613993794086⟩
private def r20352 : Row := ⟨20352,7643618459,7643622971,2620911767864⟩
private def r20544 : Row := ⟨20544,7293591587,7293596087,2627611169427⟩
private def r20736 : Row := ⟨20736,6959593620,6959598102,2634097076405⟩
private def r21120 : Row := ⟨21120,6336781914,6336786375,2646448715082⟩
private def r21504 : Row := ⟨21504,5769705402,5769709834,2658007169284⟩
private def r21888 : Row := ⟨21888,5253376359,5253380765,2668812530500⟩
private def r22272 : Row := ⟨22272,4783253423,4783257802,2678904262502⟩
private def r22656 : Row := ⟨22656,4355201617,4355205975,2688321002935⟩
private def r23040 : Row := ⟨23040,3965456017,3965460358,2697100398278⟩
private def r23424 : Row := ⟨23424,3610588607,3610592934,2705278969291⟩
private def r23808 : Row := ⟨23808,3287478154,3287482460,2712892004575⟩
private def r24192 : Row := ⟨24192,2993282730,2993287022,2719973479288⟩
private def r24576 : Row := ⟨24576,2725414753,2725419028,2726555996352⟩
private def r24960 : Row := ⟨24960,2481518193,2481522458,2732670747616⟩
private def r25344 : Row := ⟨25344,2259447845,2259452102,2738347492321⟩
private def r25856 : Row := ⟨25856,1993955488,1993959727,2745283883414⟩
private def r26112 : Row := ⟨26112,1873147710,1873151941,2748498809802⟩
private def r26624 : Row := ⟨26624,1653046804,1653051019,2754459515373⟩
private def r27136 : Row := ⟨27136,1458808448,1458812657,2759841364920⟩
private def r27648 : Row := ⟨27648,1287393701,1287397896,2764696668681⟩
private def r28160 : Row := ⟨28160,1136120708,1136124892,2769073671089⟩
private def r28672 : Row := ⟨28672,1002622746,1002626922,2773016748800⟩
private def r29184 : Row := ⟨29184,884811220,884815392,2776566622616⟩
private def r29696 : Row := ⟨29696,780842921,780847085,2779760577088⟩
private def r30208 : Row := ⟨30208,689091222,689095380,2782632682667⟩
private def r30720 : Row := ⟨30720,608120623,608124776,2785214016442⟩
private def r31232 : Row := ⟨31232,536664328,536668476,2787532878383⟩
private def r31744 : Row := ⟨31744,473604364,473608506,2789615000832⟩
private def r32256 : Row := ⟨32256,417954148,417958289,2791483749356⟩
private def r32768 : Row := ⟨32768,368843005,368847141,2793160313609⟩
private def r33280 : Row := ⟨33280,325502565,325506694,2794663887833⟩
private def r33792 : Row := ⟨33792,287254774,287258899,2796011840331⟩
private def r34304 : Row := ⟨34304,253501216,253505335,2797219871938⟩
private def r34816 : Row := ⟨34816,223713803,223717917,2798302163375⟩
private def r35328 : Row := ⟨35328,197426502,197430615,2799271511758⟩
private def r35840 : Row := ⟨35840,174228040,174232153,2800139456834⟩
private def r36352 : Row := ⟨36352,153755473,153759585,2800916397222⟩
private def r36864 : Row := ⟨36864,135688482,135692592,2801611697013⟩
private def r37376 : Row := ⟨37376,119744420,119748529,2802233783556⟩
private def r37888 : Row := ⟨37888,105673838,105677947,2802790237247⟩
private def r38400 : Row := ⟨38400,93256598,93260706,2803287872595⟩
private def r38912 : Row := ⟨38912,82298415,82302520,2803732812938⟩
private def r39424 : Row := ⟨39424,72627857,72631959,2804130557749⟩
private def r39936 : Row := ⟨39936,64093626,64097728,2804486044385⟩
private def r40448 : Row := ⟨40448,56562189,56566291,2804803703626⟩
private def r40960 : Row := ⟨40960,49915731,49919833,2805087510026⟩
private def r41472 : Row := ⟨41472,44050237,44054339,2805341027807⟩
private def r41984 : Row := ⟨41984,38873955,38878056,2805567451976⟩
private def r42496 : Row := ⟨42496,34305904,34310005,2805769645743⟩
private def r43008 : Row := ⟨43008,30274617,30278718,2805950174348⟩
private def r43520 : Row := ⟨43520,26717017,26721118,2806111335274⟩
private def r44032 : Row := ⟨44032,23577448,23581549,2806255185628⟩
private def r44544 : Row := ⟨44544,20806780,20810881,2806383566867⟩
private def r45056 : Row := ⟨45056,18361681,18365781,2806498126954⟩
private def r45568 : Row := ⟨45568,16203859,16207959,2806600340366⟩
private def r46080 : Row := ⟨46080,14299615,14303715,2806691525962⟩
private def r46592 : Row := ⟨46592,12619127,12623227,2806772863645⟩
private def r47104 : Row := ⟨47104,11136101,11140200,2806845408277⟩
private def r47616 : Row := ⟨47616,9827334,9831433,2806910102785⟩
private def r48128 : Row := ⟨48128,8672354,8676452,2806967790059⟩
private def r48640 : Row := ⟨48640,7653092,7657190,2807019223443⟩
private def r49152 : Row := ⟨49152,6753589,6757687,2807065075848⟩
private def r49664 : Row := ⟨49664,5959779,5963877,2807105948505⟩
private def r50176 : Row := ⟨50176,5259234,5263331,2807142378354⟩
private def r50688 : Row := ⟨50688,4641015,4645112,2807174844986⟩
private def r51200 : Row := ⟨51200,4095446,4099543,2807203776782⟩
private def r51712 : Row := ⟨51712,3613974,3618071,2807229556132⟩
private def r52224 : Row := ⟨52224,3189081,3193178,2807252524253⟩
private def r52736 : Row := ⟨52736,2814112,2818209,2807272985821⟩
private def r53248 : Row := ⟨53248,2483208,2487305,2807291212756⟩
private def r53760 : Row := ⟨53760,2191186,2195283,2807307447643⟩
private def r54272 : Row := ⟨54272,1933469,1937566,2807321906850⟩
private def r54784 : Row := ⟨54784,1706042,1710139,2807334783483⟩
private def r55296 : Row := ⟨55296,1505336,1509432,2807346249782⟩
private def r55808 : Row := ⟨55808,1328215,1332311,2807356459350⟩
private def r56320 : Row := ⟨56320,1171902,1175998,2807365549165⟩
private def r56832 : Row := ⟨56832,1033957,1038053,2807373641339⟩
private def r57344 : Row := ⟨57344,912226,916322,2807380844782⟩
private def r57856 : Row := ⟨57856,804795,808891,2807387256617⟩
private def r58368 : Row := ⟨58368,709988,714084,2807392963361⟩
private def r58880 : Row := ⟨58880,626320,630416,2807398042146⟩
private def r59392 : Row := ⟨59392,552487,556583,2807402561713⟩
private def r59904 : Row := ⟨59904,487326,491422,2807406583336⟩
private def r60416 : Row := ⟨60416,429823,433919,2807410161579⟩
private def r60928 : Row := ⟨60928,379080,383176,2807413345060⟩
private def r61440 : Row := ⟨61440,334297,338393,2807416177088⟩
private def r61952 : Row := ⟨61952,294770,298866,2807418696265⟩
private def r62464 : Row := ⟨62464,259899,263995,2807420936953⟩
private def r62976 : Row := ⟨62976,229115,233211,2807422929799⟩
private def r63488 : Row := ⟨63488,201959,206055,2807424702048⟩
private def r64000 : Row := ⟨64000,177991,182087,2807426277966⟩
private def r64512 : Row := ⟨64512,156836,160932,2807427679182⟩
private def r65024 : Row := ⟨65024,138168,142264,2807428924934⟩
private def r65536 : Row := ⟨65536,121695,125791,2807430032348⟩
private def r66048 : Row := ⟨66048,107151,111247,2807431016679⟩
private def r66560 : Row := ⟨66560,94311,98407,2807431891472⟩
private def r67072 : Row := ⟨67072,83004,87100,2807432668833⟩
private def r67584 : Row := ⟨67584,73008,77104,2807433359448⟩
private def r68096 : Row := ⟨68096,64200,68296,2807433972957⟩
private def r68608 : Row := ⟨68608,56413,60510,2807434517873⟩
private def r69120 : Row := ⟨69120,49531,53628,2807435001757⟩
private def r69632 : Row := ⟨69632,43499,47596,2807435431219⟩
private def r70144 : Row := ⟨70144,38148,42245,2807435812448⟩
private def r70656 : Row := ⟨70656,33412,37509,2807436150605⟩
private def r71168 : Row := ⟨71168,29244,33341,2807436450469⟩
private def r71680 : Row := ⟨71680,25588,29685,2807436716266⟩
private def r72192 : Row := ⟨72192,22371,26468,2807436951614⟩
private def r72704 : Row := ⟨72704,19496,23593,2807437159771⟩
private def r73216 : Row := ⟨73216,16936,21033,2807437344442⟩
private def r73728 : Row := ⟨73728,14778,18874,2807437506991⟩
private def r74240 : Row := ⟨74240,12730,16826,2807437651041⟩
private def r74752 : Row := ⟨74752,11083,15180,2807437777034⟩
private def r75264 : Row := ⟨75264,9547,13644,2807437889360⟩
private def r75776 : Row := ⟨75776,8071,12168,2807437986113⟩
private def r76288 : Row := ⟨76288,7047,11144,2807438071291⟩
private def r76800 : Row := ⟨76800,6023,10120,2807438147417⟩
private def r77312 : Row := ⟨77312,4999,9096,2807438213006⟩
private def r77824 : Row := ⟨77824,4035,8132,2807438266448⟩
private def r78336 : Row := ⟨78336,3523,7620,2807438312498⟩
private def r78848 : Row := ⟨78848,3011,7108,2807438354497⟩
private def r79360 : Row := ⟨79360,2499,6596,2807438391775⟩
private def r79872 : Row := ⟨79872,1987,6084,2807438423551⟩
private def r80384 : Row := ⟨80384,1475,5572,2807438448950⟩
private def r80896 : Row := ⟨80896,963,5060,2807438467004⟩
private def r81408 : Row := ⟨81408,451,4548,2807438476554⟩
private def r81920 : Row := ⟨81920,0,4096,2807438476438⟩
private def r82432 : Row := ⟨82432,0,4096,2807438472219⟩
private def r82944 : Row := ⟨82944,0,4096,2807438468036⟩
private def r83456 : Row := ⟨83456,0,4096,2807438463878⟩
private def r83968 : Row := ⟨83968,0,4096,2807438459746⟩
private def r84480 : Row := ⟨84480,0,4096,2807438455643⟩
private def r84992 : Row := ⟨84992,0,4096,2807438451578⟩
private def r85504 : Row := ⟨85504,0,4096,2807438447557⟩
private def r86016 : Row := ⟨86016,0,4096,2807438443586⟩
private def r86528 : Row := ⟨86528,0,4096,2807438439671⟩
private def r87040 : Row := ⟨87040,0,4096,2807438435822⟩
private def r87552 : Row := ⟨87552,0,4096,2807438432048⟩
private def r88064 : Row := ⟨88064,0,4096,2807438428347⟩
private def r88576 : Row := ⟨88576,0,4096,2807438424693⟩
private def r89088 : Row := ⟨89088,0,4096,2807438421140⟩
private def r89600 : Row := ⟨89600,0,4096,2807438417738⟩
private def r90112 : Row := ⟨90112,0,4096,2807438414503⟩
private def r90624 : Row := ⟨90624,0,4096,2807438411448⟩
private def r91136 : Row := ⟨91136,0,4096,2807438408499⟩
private def r91648 : Row := ⟨91648,0,4096,2807438405727⟩
private def r92160 : Row := ⟨92160,0,4096,2807438403277⟩
private def r92672 : Row := ⟨92672,0,4096,2807438400943⟩
private def r93184 : Row := ⟨93184,0,4096,2807438399010⟩
private def r93696 : Row := ⟨93696,0,4096,2807438397257⟩
private def r94208 : Row := ⟨94208,0,4096,2807438396050⟩
private def r94720 : Row := ⟨94720,0,4096,2807438395286⟩
private def r95232 : Row := ⟨95232,0,4096,2807438394660⟩
private def r95744 : Row := ⟨95744,0,4096,2807438394580⟩
private def r96256 : Row := ⟨96256,0,4096,2807438395046⟩
private def r96768 : Row := ⟨96768,0,4096,2807438396365⟩
private def r97280 : Row := ⟨97280,0,4096,2807438398470⟩
private def r97792 : Row := ⟨97792,0,4096,2807438401410⟩
private def r98304 : Row := ⟨98304,0,4096,2807438405307⟩

private theorem page0 : Transfer r0 r12 (.leaf r0) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page12 : Transfer r12 r24 (.leaf r12) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b0_24 : Book := .join 12 (.leaf r0) (.leaf r12)
private theorem s0_24 : Transfer r0 r24 b0_24 := transfer_join page0 page12
private theorem page24 : Transfer r24 r36 (.leaf r24) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page36 : Transfer r36 r48 (.leaf r36) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b24_48 : Book := .join 36 (.leaf r24) (.leaf r36)
private theorem s24_48 : Transfer r24 r48 b24_48 := transfer_join page24 page36
private def b0_48 : Book := .join 24 b0_24 b24_48
private theorem s0_48 : Transfer r0 r48 b0_48 := transfer_join s0_24 s24_48
private theorem page48 : Transfer r48 r72 (.leaf r48) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page72 : Transfer r72 r96 (.leaf r72) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b48_96 : Book := .join 72 (.leaf r48) (.leaf r72)
private theorem s48_96 : Transfer r48 r96 b48_96 := transfer_join page48 page72
private theorem page96 : Transfer r96 r120 (.leaf r96) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page120 : Transfer r120 r144 (.leaf r120) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b96_144 : Book := .join 120 (.leaf r96) (.leaf r120)
private theorem s96_144 : Transfer r96 r144 b96_144 := transfer_join page96 page120
private def b48_144 : Book := .join 96 b48_96 b96_144
private theorem s48_144 : Transfer r48 r144 b48_144 := transfer_join s48_96 s96_144
private def b0_144 : Book := .join 48 b0_48 b48_144
private theorem s0_144 : Transfer r0 r144 b0_144 := transfer_join s0_48 s48_144
private theorem page144 : Transfer r144 r168 (.leaf r144) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page168 : Transfer r168 r192 (.leaf r168) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b144_192 : Book := .join 168 (.leaf r144) (.leaf r168)
private theorem s144_192 : Transfer r144 r192 b144_192 := transfer_join page144 page168
private theorem page192 : Transfer r192 r216 (.leaf r192) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page216 : Transfer r216 r240 (.leaf r216) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b192_240 : Book := .join 216 (.leaf r192) (.leaf r216)
private theorem s192_240 : Transfer r192 r240 b192_240 := transfer_join page192 page216
private def b144_240 : Book := .join 192 b144_192 b192_240
private theorem s144_240 : Transfer r144 r240 b144_240 := transfer_join s144_192 s192_240
private theorem page240 : Transfer r240 r264 (.leaf r240) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page264 : Transfer r264 r288 (.leaf r264) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b240_288 : Book := .join 264 (.leaf r240) (.leaf r264)
private theorem s240_288 : Transfer r240 r288 b240_288 := transfer_join page240 page264
private theorem page288 : Transfer r288 r312 (.leaf r288) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page312 : Transfer r312 r336 (.leaf r312) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page336 : Transfer r336 r360 (.leaf r336) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b312_360 : Book := .join 336 (.leaf r312) (.leaf r336)
private theorem s312_360 : Transfer r312 r360 b312_360 := transfer_join page312 page336
private def b288_360 : Book := .join 312 (.leaf r288) b312_360
private theorem s288_360 : Transfer r288 r360 b288_360 := transfer_join page288 s312_360
private def b240_360 : Book := .join 288 b240_288 b288_360
private theorem s240_360 : Transfer r240 r360 b240_360 := transfer_join s240_288 s288_360
private def b144_360 : Book := .join 240 b144_240 b240_360
private theorem s144_360 : Transfer r144 r360 b144_360 := transfer_join s144_240 s240_360
private def b0_360 : Book := .join 144 b0_144 b144_360
private theorem s0_360 : Transfer r0 r360 b0_360 := transfer_join s0_144 s144_360
private theorem page360 : Transfer r360 r384 (.leaf r360) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page384 : Transfer r384 r408 (.leaf r384) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b360_408 : Book := .join 384 (.leaf r360) (.leaf r384)
private theorem s360_408 : Transfer r360 r408 b360_408 := transfer_join page360 page384
private theorem page408 : Transfer r408 r432 (.leaf r408) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page432 : Transfer r432 r456 (.leaf r432) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b408_456 : Book := .join 432 (.leaf r408) (.leaf r432)
private theorem s408_456 : Transfer r408 r456 b408_456 := transfer_join page408 page432
private def b360_456 : Book := .join 408 b360_408 b408_456
private theorem s360_456 : Transfer r360 r456 b360_456 := transfer_join s360_408 s408_456
private theorem page456 : Transfer r456 r480 (.leaf r456) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page480 : Transfer r480 r504 (.leaf r480) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b456_504 : Book := .join 480 (.leaf r456) (.leaf r480)
private theorem s456_504 : Transfer r456 r504 b456_504 := transfer_join page456 page480
private theorem page504 : Transfer r504 r528 (.leaf r504) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page528 : Transfer r528 r552 (.leaf r528) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b504_552 : Book := .join 528 (.leaf r504) (.leaf r528)
private theorem s504_552 : Transfer r504 r552 b504_552 := transfer_join page504 page528
private def b456_552 : Book := .join 504 b456_504 b504_552
private theorem s456_552 : Transfer r456 r552 b456_552 := transfer_join s456_504 s504_552
private def b360_552 : Book := .join 456 b360_456 b456_552
private theorem s360_552 : Transfer r360 r552 b360_552 := transfer_join s360_456 s456_552
private theorem page552 : Transfer r552 r576 (.leaf r552) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page576 : Transfer r576 r600 (.leaf r576) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b552_600 : Book := .join 576 (.leaf r552) (.leaf r576)
private theorem s552_600 : Transfer r552 r600 b552_600 := transfer_join page552 page576
private theorem page600 : Transfer r600 r624 (.leaf r600) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page624 : Transfer r624 r648 (.leaf r624) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b600_648 : Book := .join 624 (.leaf r600) (.leaf r624)
private theorem s600_648 : Transfer r600 r648 b600_648 := transfer_join page600 page624
private def b552_648 : Book := .join 600 b552_600 b600_648
private theorem s552_648 : Transfer r552 r648 b552_648 := transfer_join s552_600 s600_648
private theorem page648 : Transfer r648 r672 (.leaf r648) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page672 : Transfer r672 r696 (.leaf r672) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b648_696 : Book := .join 672 (.leaf r648) (.leaf r672)
private theorem s648_696 : Transfer r648 r696 b648_696 := transfer_join page648 page672
private theorem page696 : Transfer r696 r720 (.leaf r696) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page720 : Transfer r720 r744 (.leaf r720) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page744 : Transfer r744 r768 (.leaf r744) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b720_768 : Book := .join 744 (.leaf r720) (.leaf r744)
private theorem s720_768 : Transfer r720 r768 b720_768 := transfer_join page720 page744
private def b696_768 : Book := .join 720 (.leaf r696) b720_768
private theorem s696_768 : Transfer r696 r768 b696_768 := transfer_join page696 s720_768
private def b648_768 : Book := .join 696 b648_696 b696_768
private theorem s648_768 : Transfer r648 r768 b648_768 := transfer_join s648_696 s696_768
private def b552_768 : Book := .join 648 b552_648 b648_768
private theorem s552_768 : Transfer r552 r768 b552_768 := transfer_join s552_648 s648_768
private def b360_768 : Book := .join 552 b360_552 b552_768
private theorem s360_768 : Transfer r360 r768 b360_768 := transfer_join s360_552 s552_768
private def b0_768 : Book := .join 360 b0_360 b360_768
private theorem s0_768 : Transfer r0 r768 b0_768 := transfer_join s0_360 s360_768
private theorem page768 : Transfer r768 r792 (.leaf r768) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page792 : Transfer r792 r816 (.leaf r792) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b768_816 : Book := .join 792 (.leaf r768) (.leaf r792)
private theorem s768_816 : Transfer r768 r816 b768_816 := transfer_join page768 page792
private theorem page816 : Transfer r816 r840 (.leaf r816) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page840 : Transfer r840 r864 (.leaf r840) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b816_864 : Book := .join 840 (.leaf r816) (.leaf r840)
private theorem s816_864 : Transfer r816 r864 b816_864 := transfer_join page816 page840
private def b768_864 : Book := .join 816 b768_816 b816_864
private theorem s768_864 : Transfer r768 r864 b768_864 := transfer_join s768_816 s816_864
private theorem page864 : Transfer r864 r888 (.leaf r864) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page888 : Transfer r888 r912 (.leaf r888) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b864_912 : Book := .join 888 (.leaf r864) (.leaf r888)
private theorem s864_912 : Transfer r864 r912 b864_912 := transfer_join page864 page888
private theorem page912 : Transfer r912 r936 (.leaf r912) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page936 : Transfer r936 r960 (.leaf r936) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b912_960 : Book := .join 936 (.leaf r912) (.leaf r936)
private theorem s912_960 : Transfer r912 r960 b912_960 := transfer_join page912 page936
private def b864_960 : Book := .join 912 b864_912 b912_960
private theorem s864_960 : Transfer r864 r960 b864_960 := transfer_join s864_912 s912_960
private def b768_960 : Book := .join 864 b768_864 b864_960
private theorem s768_960 : Transfer r768 r960 b768_960 := transfer_join s768_864 s864_960
private theorem page960 : Transfer r960 r984 (.leaf r960) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page984 : Transfer r984 r1008 (.leaf r984) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b960_1008 : Book := .join 984 (.leaf r960) (.leaf r984)
private theorem s960_1008 : Transfer r960 r1008 b960_1008 := transfer_join page960 page984
private theorem page1008 : Transfer r1008 r1032 (.leaf r1008) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1032 : Transfer r1032 r1044 (.leaf r1032) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1008_1044 : Book := .join 1032 (.leaf r1008) (.leaf r1032)
private theorem s1008_1044 : Transfer r1008 r1044 b1008_1044 := transfer_join page1008 page1032
private def b960_1044 : Book := .join 1008 b960_1008 b1008_1044
private theorem s960_1044 : Transfer r960 r1044 b960_1044 := transfer_join s960_1008 s1008_1044
private theorem page1044 : Transfer r1044 r1056 (.leaf r1044) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1056 : Transfer r1056 r1080 (.leaf r1056) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1044_1080 : Book := .join 1056 (.leaf r1044) (.leaf r1056)
private theorem s1044_1080 : Transfer r1044 r1080 b1044_1080 := transfer_join page1044 page1056
private theorem page1080 : Transfer r1080 r1104 (.leaf r1080) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1104 : Transfer r1104 r1128 (.leaf r1104) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1128 : Transfer r1128 r1152 (.leaf r1128) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1104_1152 : Book := .join 1128 (.leaf r1104) (.leaf r1128)
private theorem s1104_1152 : Transfer r1104 r1152 b1104_1152 := transfer_join page1104 page1128
private def b1080_1152 : Book := .join 1104 (.leaf r1080) b1104_1152
private theorem s1080_1152 : Transfer r1080 r1152 b1080_1152 := transfer_join page1080 s1104_1152
private def b1044_1152 : Book := .join 1080 b1044_1080 b1080_1152
private theorem s1044_1152 : Transfer r1044 r1152 b1044_1152 := transfer_join s1044_1080 s1080_1152
private def b960_1152 : Book := .join 1044 b960_1044 b1044_1152
private theorem s960_1152 : Transfer r960 r1152 b960_1152 := transfer_join s960_1044 s1044_1152
private def b768_1152 : Book := .join 960 b768_960 b960_1152
private theorem s768_1152 : Transfer r768 r1152 b768_1152 := transfer_join s768_960 s960_1152
private theorem page1152 : Transfer r1152 r1176 (.leaf r1152) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1176 : Transfer r1176 r1200 (.leaf r1176) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1152_1200 : Book := .join 1176 (.leaf r1152) (.leaf r1176)
private theorem s1152_1200 : Transfer r1152 r1200 b1152_1200 := transfer_join page1152 page1176
private theorem page1200 : Transfer r1200 r1212 (.leaf r1200) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1212 : Transfer r1212 r1224 (.leaf r1212) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1200_1224 : Book := .join 1212 (.leaf r1200) (.leaf r1212)
private theorem s1200_1224 : Transfer r1200 r1224 b1200_1224 := transfer_join page1200 page1212
private def b1152_1224 : Book := .join 1200 b1152_1200 b1200_1224
private theorem s1152_1224 : Transfer r1152 r1224 b1152_1224 := transfer_join s1152_1200 s1200_1224
private theorem page1224 : Transfer r1224 r1248 (.leaf r1224) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1248 : Transfer r1248 r1260 (.leaf r1248) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1224_1260 : Book := .join 1248 (.leaf r1224) (.leaf r1248)
private theorem s1224_1260 : Transfer r1224 r1260 b1224_1260 := transfer_join page1224 page1248
private theorem page1260 : Transfer r1260 r1272 (.leaf r1260) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1272 : Transfer r1272 r1284 (.leaf r1272) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1260_1284 : Book := .join 1272 (.leaf r1260) (.leaf r1272)
private theorem s1260_1284 : Transfer r1260 r1284 b1260_1284 := transfer_join page1260 page1272
private def b1224_1284 : Book := .join 1260 b1224_1260 b1260_1284
private theorem s1224_1284 : Transfer r1224 r1284 b1224_1284 := transfer_join s1224_1260 s1260_1284
private def b1152_1284 : Book := .join 1224 b1152_1224 b1224_1284
private theorem s1152_1284 : Transfer r1152 r1284 b1152_1284 := transfer_join s1152_1224 s1224_1284
private theorem page1284 : Transfer r1284 r1296 (.leaf r1284) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1296 : Transfer r1296 r1308 (.leaf r1296) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1284_1308 : Book := .join 1296 (.leaf r1284) (.leaf r1296)
private theorem s1284_1308 : Transfer r1284 r1308 b1284_1308 := transfer_join page1284 page1296
private theorem page1308 : Transfer r1308 r1320 (.leaf r1308) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1320 : Transfer r1320 r1344 (.leaf r1320) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1308_1344 : Book := .join 1320 (.leaf r1308) (.leaf r1320)
private theorem s1308_1344 : Transfer r1308 r1344 b1308_1344 := transfer_join page1308 page1320
private def b1284_1344 : Book := .join 1308 b1284_1308 b1308_1344
private theorem s1284_1344 : Transfer r1284 r1344 b1284_1344 := transfer_join s1284_1308 s1308_1344
private theorem page1344 : Transfer r1344 r1368 (.leaf r1344) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1368 : Transfer r1368 r1392 (.leaf r1368) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1344_1392 : Book := .join 1368 (.leaf r1344) (.leaf r1368)
private theorem s1344_1392 : Transfer r1344 r1392 b1344_1392 := transfer_join page1344 page1368
private theorem page1392 : Transfer r1392 r1416 (.leaf r1392) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1416 : Transfer r1416 r1440 (.leaf r1416) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1440 : Transfer r1440 r1464 (.leaf r1440) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1416_1464 : Book := .join 1440 (.leaf r1416) (.leaf r1440)
private theorem s1416_1464 : Transfer r1416 r1464 b1416_1464 := transfer_join page1416 page1440
private def b1392_1464 : Book := .join 1416 (.leaf r1392) b1416_1464
private theorem s1392_1464 : Transfer r1392 r1464 b1392_1464 := transfer_join page1392 s1416_1464
private def b1344_1464 : Book := .join 1392 b1344_1392 b1392_1464
private theorem s1344_1464 : Transfer r1344 r1464 b1344_1464 := transfer_join s1344_1392 s1392_1464
private def b1284_1464 : Book := .join 1344 b1284_1344 b1344_1464
private theorem s1284_1464 : Transfer r1284 r1464 b1284_1464 := transfer_join s1284_1344 s1344_1464
private def b1152_1464 : Book := .join 1284 b1152_1284 b1284_1464
private theorem s1152_1464 : Transfer r1152 r1464 b1152_1464 := transfer_join s1152_1284 s1284_1464
private def b768_1464 : Book := .join 1152 b768_1152 b1152_1464
private theorem s768_1464 : Transfer r768 r1464 b768_1464 := transfer_join s768_1152 s1152_1464
private def b0_1464 : Book := .join 768 b0_768 b768_1464
private theorem s0_1464 : Transfer r0 r1464 b0_1464 := transfer_join s0_768 s768_1464
private theorem page1464 : Transfer r1464 r1488 (.leaf r1464) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1488 : Transfer r1488 r1512 (.leaf r1488) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1464_1512 : Book := .join 1488 (.leaf r1464) (.leaf r1488)
private theorem s1464_1512 : Transfer r1464 r1512 b1464_1512 := transfer_join page1464 page1488
private theorem page1512 : Transfer r1512 r1524 (.leaf r1512) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1524 : Transfer r1524 r1536 (.leaf r1524) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1512_1536 : Book := .join 1524 (.leaf r1512) (.leaf r1524)
private theorem s1512_1536 : Transfer r1512 r1536 b1512_1536 := transfer_join page1512 page1524
private def b1464_1536 : Book := .join 1512 b1464_1512 b1512_1536
private theorem s1464_1536 : Transfer r1464 r1536 b1464_1536 := transfer_join s1464_1512 s1512_1536
private theorem page1536 : Transfer r1536 r1560 (.leaf r1536) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1560 : Transfer r1560 r1572 (.leaf r1560) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1536_1572 : Book := .join 1560 (.leaf r1536) (.leaf r1560)
private theorem s1536_1572 : Transfer r1536 r1572 b1536_1572 := transfer_join page1536 page1560
private theorem page1572 : Transfer r1572 r1584 (.leaf r1572) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1584 : Transfer r1584 r1608 (.leaf r1584) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1572_1608 : Book := .join 1584 (.leaf r1572) (.leaf r1584)
private theorem s1572_1608 : Transfer r1572 r1608 b1572_1608 := transfer_join page1572 page1584
private def b1536_1608 : Book := .join 1572 b1536_1572 b1572_1608
private theorem s1536_1608 : Transfer r1536 r1608 b1536_1608 := transfer_join s1536_1572 s1572_1608
private def b1464_1608 : Book := .join 1536 b1464_1536 b1536_1608
private theorem s1464_1608 : Transfer r1464 r1608 b1464_1608 := transfer_join s1464_1536 s1536_1608
private theorem page1608 : Transfer r1608 r1620 (.leaf r1608) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1620 : Transfer r1620 r1632 (.leaf r1620) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1608_1632 : Book := .join 1620 (.leaf r1608) (.leaf r1620)
private theorem s1608_1632 : Transfer r1608 r1632 b1608_1632 := transfer_join page1608 page1620
private theorem page1632 : Transfer r1632 r1656 (.leaf r1632) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1656 : Transfer r1656 r1668 (.leaf r1656) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1632_1668 : Book := .join 1656 (.leaf r1632) (.leaf r1656)
private theorem s1632_1668 : Transfer r1632 r1668 b1632_1668 := transfer_join page1632 page1656
private def b1608_1668 : Book := .join 1632 b1608_1632 b1632_1668
private theorem s1608_1668 : Transfer r1608 r1668 b1608_1668 := transfer_join s1608_1632 s1632_1668
private theorem page1668 : Transfer r1668 r1680 (.leaf r1668) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1680 : Transfer r1680 r1704 (.leaf r1680) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1668_1704 : Book := .join 1680 (.leaf r1668) (.leaf r1680)
private theorem s1668_1704 : Transfer r1668 r1704 b1668_1704 := transfer_join page1668 page1680
private theorem page1704 : Transfer r1704 r1716 (.leaf r1704) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1716 : Transfer r1716 r1728 (.leaf r1716) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1728 : Transfer r1728 r1752 (.leaf r1728) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1716_1752 : Book := .join 1728 (.leaf r1716) (.leaf r1728)
private theorem s1716_1752 : Transfer r1716 r1752 b1716_1752 := transfer_join page1716 page1728
private def b1704_1752 : Book := .join 1716 (.leaf r1704) b1716_1752
private theorem s1704_1752 : Transfer r1704 r1752 b1704_1752 := transfer_join page1704 s1716_1752
private def b1668_1752 : Book := .join 1704 b1668_1704 b1704_1752
private theorem s1668_1752 : Transfer r1668 r1752 b1668_1752 := transfer_join s1668_1704 s1704_1752
private def b1608_1752 : Book := .join 1668 b1608_1668 b1668_1752
private theorem s1608_1752 : Transfer r1608 r1752 b1608_1752 := transfer_join s1608_1668 s1668_1752
private def b1464_1752 : Book := .join 1608 b1464_1608 b1608_1752
private theorem s1464_1752 : Transfer r1464 r1752 b1464_1752 := transfer_join s1464_1608 s1608_1752
private theorem page1752 : Transfer r1752 r1764 (.leaf r1752) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1764 : Transfer r1764 r1776 (.leaf r1764) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1752_1776 : Book := .join 1764 (.leaf r1752) (.leaf r1764)
private theorem s1752_1776 : Transfer r1752 r1776 b1752_1776 := transfer_join page1752 page1764
private theorem page1776 : Transfer r1776 r1800 (.leaf r1776) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1800 : Transfer r1800 r1812 (.leaf r1800) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1776_1812 : Book := .join 1800 (.leaf r1776) (.leaf r1800)
private theorem s1776_1812 : Transfer r1776 r1812 b1776_1812 := transfer_join page1776 page1800
private def b1752_1812 : Book := .join 1776 b1752_1776 b1776_1812
private theorem s1752_1812 : Transfer r1752 r1812 b1752_1812 := transfer_join s1752_1776 s1776_1812
private theorem page1812 : Transfer r1812 r1824 (.leaf r1812) :=
  transfer_page 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1824 : Transfer r1824 r1848 (.leaf r1824) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1812_1848 : Book := .join 1824 (.leaf r1812) (.leaf r1824)
private theorem s1812_1848 : Transfer r1812 r1848 b1812_1848 := transfer_join page1812 page1824
private theorem page1848 : Transfer r1848 r1872 (.leaf r1848) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1872 : Transfer r1872 r1896 (.leaf r1872) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1848_1896 : Book := .join 1872 (.leaf r1848) (.leaf r1872)
private theorem s1848_1896 : Transfer r1848 r1896 b1848_1896 := transfer_join page1848 page1872
private def b1812_1896 : Book := .join 1848 b1812_1848 b1848_1896
private theorem s1812_1896 : Transfer r1812 r1896 b1812_1896 := transfer_join s1812_1848 s1848_1896
private def b1752_1896 : Book := .join 1812 b1752_1812 b1812_1896
private theorem s1752_1896 : Transfer r1752 r1896 b1752_1896 := transfer_join s1752_1812 s1812_1896
private theorem page1896 : Transfer r1896 r1920 (.leaf r1896) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1920 : Transfer r1920 r1944 (.leaf r1920) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1896_1944 : Book := .join 1920 (.leaf r1896) (.leaf r1920)
private theorem s1896_1944 : Transfer r1896 r1944 b1896_1944 := transfer_join page1896 page1920
private theorem page1944 : Transfer r1944 r1968 (.leaf r1944) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page1968 : Transfer r1968 r1992 (.leaf r1968) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1944_1992 : Book := .join 1968 (.leaf r1944) (.leaf r1968)
private theorem s1944_1992 : Transfer r1944 r1992 b1944_1992 := transfer_join page1944 page1968
private def b1896_1992 : Book := .join 1944 b1896_1944 b1944_1992
private theorem s1896_1992 : Transfer r1896 r1992 b1896_1992 := transfer_join s1896_1944 s1944_1992
private theorem page1992 : Transfer r1992 r2016 (.leaf r1992) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2016 : Transfer r2016 r2040 (.leaf r2016) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b1992_2040 : Book := .join 2016 (.leaf r1992) (.leaf r2016)
private theorem s1992_2040 : Transfer r1992 r2040 b1992_2040 := transfer_join page1992 page2016
private theorem page2040 : Transfer r2040 r2064 (.leaf r2040) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2064 : Transfer r2064 r2088 (.leaf r2064) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2088 : Transfer r2088 r2112 (.leaf r2088) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2064_2112 : Book := .join 2088 (.leaf r2064) (.leaf r2088)
private theorem s2064_2112 : Transfer r2064 r2112 b2064_2112 := transfer_join page2064 page2088
private def b2040_2112 : Book := .join 2064 (.leaf r2040) b2064_2112
private theorem s2040_2112 : Transfer r2040 r2112 b2040_2112 := transfer_join page2040 s2064_2112
private def b1992_2112 : Book := .join 2040 b1992_2040 b2040_2112
private theorem s1992_2112 : Transfer r1992 r2112 b1992_2112 := transfer_join s1992_2040 s2040_2112
private def b1896_2112 : Book := .join 1992 b1896_1992 b1992_2112
private theorem s1896_2112 : Transfer r1896 r2112 b1896_2112 := transfer_join s1896_1992 s1992_2112
private def b1752_2112 : Book := .join 1896 b1752_1896 b1896_2112
private theorem s1752_2112 : Transfer r1752 r2112 b1752_2112 := transfer_join s1752_1896 s1896_2112
private def b1464_2112 : Book := .join 1752 b1464_1752 b1752_2112
private theorem s1464_2112 : Transfer r1464 r2112 b1464_2112 := transfer_join s1464_1752 s1752_2112
private theorem page2112 : Transfer r2112 r2136 (.leaf r2112) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2136 : Transfer r2136 r2160 (.leaf r2136) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2112_2160 : Book := .join 2136 (.leaf r2112) (.leaf r2136)
private theorem s2112_2160 : Transfer r2112 r2160 b2112_2160 := transfer_join page2112 page2136
private theorem page2160 : Transfer r2160 r2184 (.leaf r2160) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2184 : Transfer r2184 r2208 (.leaf r2184) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2160_2208 : Book := .join 2184 (.leaf r2160) (.leaf r2184)
private theorem s2160_2208 : Transfer r2160 r2208 b2160_2208 := transfer_join page2160 page2184
private def b2112_2208 : Book := .join 2160 b2112_2160 b2160_2208
private theorem s2112_2208 : Transfer r2112 r2208 b2112_2208 := transfer_join s2112_2160 s2160_2208
private theorem page2208 : Transfer r2208 r2232 (.leaf r2208) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2232 : Transfer r2232 r2256 (.leaf r2232) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2208_2256 : Book := .join 2232 (.leaf r2208) (.leaf r2232)
private theorem s2208_2256 : Transfer r2208 r2256 b2208_2256 := transfer_join page2208 page2232
private theorem page2256 : Transfer r2256 r2280 (.leaf r2256) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2280 : Transfer r2280 r2304 (.leaf r2280) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2256_2304 : Book := .join 2280 (.leaf r2256) (.leaf r2280)
private theorem s2256_2304 : Transfer r2256 r2304 b2256_2304 := transfer_join page2256 page2280
private def b2208_2304 : Book := .join 2256 b2208_2256 b2256_2304
private theorem s2208_2304 : Transfer r2208 r2304 b2208_2304 := transfer_join s2208_2256 s2256_2304
private def b2112_2304 : Book := .join 2208 b2112_2208 b2208_2304
private theorem s2112_2304 : Transfer r2112 r2304 b2112_2304 := transfer_join s2112_2208 s2208_2304
private theorem page2304 : Transfer r2304 r2328 (.leaf r2304) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2328 : Transfer r2328 r2352 (.leaf r2328) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2304_2352 : Book := .join 2328 (.leaf r2304) (.leaf r2328)
private theorem s2304_2352 : Transfer r2304 r2352 b2304_2352 := transfer_join page2304 page2328
private theorem page2352 : Transfer r2352 r2376 (.leaf r2352) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2376 : Transfer r2376 r2400 (.leaf r2376) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2352_2400 : Book := .join 2376 (.leaf r2352) (.leaf r2376)
private theorem s2352_2400 : Transfer r2352 r2400 b2352_2400 := transfer_join page2352 page2376
private def b2304_2400 : Book := .join 2352 b2304_2352 b2352_2400
private theorem s2304_2400 : Transfer r2304 r2400 b2304_2400 := transfer_join s2304_2352 s2352_2400
private theorem page2400 : Transfer r2400 r2424 (.leaf r2400) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2424 : Transfer r2424 r2448 (.leaf r2424) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2400_2448 : Book := .join 2424 (.leaf r2400) (.leaf r2424)
private theorem s2400_2448 : Transfer r2400 r2448 b2400_2448 := transfer_join page2400 page2424
private theorem page2448 : Transfer r2448 r2472 (.leaf r2448) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2472 : Transfer r2472 r2496 (.leaf r2472) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2496 : Transfer r2496 r2520 (.leaf r2496) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2472_2520 : Book := .join 2496 (.leaf r2472) (.leaf r2496)
private theorem s2472_2520 : Transfer r2472 r2520 b2472_2520 := transfer_join page2472 page2496
private def b2448_2520 : Book := .join 2472 (.leaf r2448) b2472_2520
private theorem s2448_2520 : Transfer r2448 r2520 b2448_2520 := transfer_join page2448 s2472_2520
private def b2400_2520 : Book := .join 2448 b2400_2448 b2448_2520
private theorem s2400_2520 : Transfer r2400 r2520 b2400_2520 := transfer_join s2400_2448 s2448_2520
private def b2304_2520 : Book := .join 2400 b2304_2400 b2400_2520
private theorem s2304_2520 : Transfer r2304 r2520 b2304_2520 := transfer_join s2304_2400 s2400_2520
private def b2112_2520 : Book := .join 2304 b2112_2304 b2304_2520
private theorem s2112_2520 : Transfer r2112 r2520 b2112_2520 := transfer_join s2112_2304 s2304_2520
private theorem page2520 : Transfer r2520 r2544 (.leaf r2520) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2544 : Transfer r2544 r2568 (.leaf r2544) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2520_2568 : Book := .join 2544 (.leaf r2520) (.leaf r2544)
private theorem s2520_2568 : Transfer r2520 r2568 b2520_2568 := transfer_join page2520 page2544
private theorem page2568 : Transfer r2568 r2592 (.leaf r2568) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2592 : Transfer r2592 r2616 (.leaf r2592) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2568_2616 : Book := .join 2592 (.leaf r2568) (.leaf r2592)
private theorem s2568_2616 : Transfer r2568 r2616 b2568_2616 := transfer_join page2568 page2592
private def b2520_2616 : Book := .join 2568 b2520_2568 b2568_2616
private theorem s2520_2616 : Transfer r2520 r2616 b2520_2616 := transfer_join s2520_2568 s2568_2616
private theorem page2616 : Transfer r2616 r2640 (.leaf r2616) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2640 : Transfer r2640 r2664 (.leaf r2640) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2616_2664 : Book := .join 2640 (.leaf r2616) (.leaf r2640)
private theorem s2616_2664 : Transfer r2616 r2664 b2616_2664 := transfer_join page2616 page2640
private theorem page2664 : Transfer r2664 r2688 (.leaf r2664) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2688 : Transfer r2688 r2712 (.leaf r2688) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2664_2712 : Book := .join 2688 (.leaf r2664) (.leaf r2688)
private theorem s2664_2712 : Transfer r2664 r2712 b2664_2712 := transfer_join page2664 page2688
private def b2616_2712 : Book := .join 2664 b2616_2664 b2664_2712
private theorem s2616_2712 : Transfer r2616 r2712 b2616_2712 := transfer_join s2616_2664 s2664_2712
private def b2520_2712 : Book := .join 2616 b2520_2616 b2616_2712
private theorem s2520_2712 : Transfer r2520 r2712 b2520_2712 := transfer_join s2520_2616 s2616_2712
private theorem page2712 : Transfer r2712 r2736 (.leaf r2712) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2736 : Transfer r2736 r2760 (.leaf r2736) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2712_2760 : Book := .join 2736 (.leaf r2712) (.leaf r2736)
private theorem s2712_2760 : Transfer r2712 r2760 b2712_2760 := transfer_join page2712 page2736
private theorem page2760 : Transfer r2760 r2784 (.leaf r2760) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2784 : Transfer r2784 r2808 (.leaf r2784) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2760_2808 : Book := .join 2784 (.leaf r2760) (.leaf r2784)
private theorem s2760_2808 : Transfer r2760 r2808 b2760_2808 := transfer_join page2760 page2784
private def b2712_2808 : Book := .join 2760 b2712_2760 b2760_2808
private theorem s2712_2808 : Transfer r2712 r2808 b2712_2808 := transfer_join s2712_2760 s2760_2808
private theorem page2808 : Transfer r2808 r2832 (.leaf r2808) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2832 : Transfer r2832 r2856 (.leaf r2832) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2808_2856 : Book := .join 2832 (.leaf r2808) (.leaf r2832)
private theorem s2808_2856 : Transfer r2808 r2856 b2808_2856 := transfer_join page2808 page2832
private theorem page2856 : Transfer r2856 r2880 (.leaf r2856) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2880 : Transfer r2880 r2904 (.leaf r2880) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2904 : Transfer r2904 r2928 (.leaf r2904) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2880_2928 : Book := .join 2904 (.leaf r2880) (.leaf r2904)
private theorem s2880_2928 : Transfer r2880 r2928 b2880_2928 := transfer_join page2880 page2904
private def b2856_2928 : Book := .join 2880 (.leaf r2856) b2880_2928
private theorem s2856_2928 : Transfer r2856 r2928 b2856_2928 := transfer_join page2856 s2880_2928
private def b2808_2928 : Book := .join 2856 b2808_2856 b2856_2928
private theorem s2808_2928 : Transfer r2808 r2928 b2808_2928 := transfer_join s2808_2856 s2856_2928
private def b2712_2928 : Book := .join 2808 b2712_2808 b2808_2928
private theorem s2712_2928 : Transfer r2712 r2928 b2712_2928 := transfer_join s2712_2808 s2808_2928
private def b2520_2928 : Book := .join 2712 b2520_2712 b2712_2928
private theorem s2520_2928 : Transfer r2520 r2928 b2520_2928 := transfer_join s2520_2712 s2712_2928
private def b2112_2928 : Book := .join 2520 b2112_2520 b2520_2928
private theorem s2112_2928 : Transfer r2112 r2928 b2112_2928 := transfer_join s2112_2520 s2520_2928
private def b1464_2928 : Book := .join 2112 b1464_2112 b2112_2928
private theorem s1464_2928 : Transfer r1464 r2928 b1464_2928 := transfer_join s1464_2112 s2112_2928
private def b0_2928 : Book := .join 1464 b0_1464 b1464_2928
private theorem s0_2928 : Transfer r0 r2928 b0_2928 := transfer_join s0_1464 s1464_2928
private theorem page2928 : Transfer r2928 r2952 (.leaf r2928) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page2952 : Transfer r2952 r2976 (.leaf r2952) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2928_2976 : Book := .join 2952 (.leaf r2928) (.leaf r2952)
private theorem s2928_2976 : Transfer r2928 r2976 b2928_2976 := transfer_join page2928 page2952
private theorem page2976 : Transfer r2976 r3000 (.leaf r2976) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3000 : Transfer r3000 r3024 (.leaf r3000) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b2976_3024 : Book := .join 3000 (.leaf r2976) (.leaf r3000)
private theorem s2976_3024 : Transfer r2976 r3024 b2976_3024 := transfer_join page2976 page3000
private def b2928_3024 : Book := .join 2976 b2928_2976 b2976_3024
private theorem s2928_3024 : Transfer r2928 r3024 b2928_3024 := transfer_join s2928_2976 s2976_3024
private theorem page3024 : Transfer r3024 r3048 (.leaf r3024) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3048 : Transfer r3048 r3072 (.leaf r3048) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b3024_3072 : Book := .join 3048 (.leaf r3024) (.leaf r3048)
private theorem s3024_3072 : Transfer r3024 r3072 b3024_3072 := transfer_join page3024 page3048
private theorem page3072 : Transfer r3072 r3096 (.leaf r3072) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3096 : Transfer r3096 r3120 (.leaf r3096) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b3072_3120 : Book := .join 3096 (.leaf r3072) (.leaf r3096)
private theorem s3072_3120 : Transfer r3072 r3120 b3072_3120 := transfer_join page3072 page3096
private def b3024_3120 : Book := .join 3072 b3024_3072 b3072_3120
private theorem s3024_3120 : Transfer r3024 r3120 b3024_3120 := transfer_join s3024_3072 s3072_3120
private def b2928_3120 : Book := .join 3024 b2928_3024 b3024_3120
private theorem s2928_3120 : Transfer r2928 r3120 b2928_3120 := transfer_join s2928_3024 s3024_3120
private theorem page3120 : Transfer r3120 r3144 (.leaf r3120) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3144 : Transfer r3144 r3168 (.leaf r3144) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b3120_3168 : Book := .join 3144 (.leaf r3120) (.leaf r3144)
private theorem s3120_3168 : Transfer r3120 r3168 b3120_3168 := transfer_join page3120 page3144
private theorem page3168 : Transfer r3168 r3192 (.leaf r3168) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3192 : Transfer r3192 r3216 (.leaf r3192) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b3168_3216 : Book := .join 3192 (.leaf r3168) (.leaf r3192)
private theorem s3168_3216 : Transfer r3168 r3216 b3168_3216 := transfer_join page3168 page3192
private def b3120_3216 : Book := .join 3168 b3120_3168 b3168_3216
private theorem s3120_3216 : Transfer r3120 r3216 b3120_3216 := transfer_join s3120_3168 s3168_3216
private theorem page3216 : Transfer r3216 r3264 (.leaf r3216) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3264 : Transfer r3264 r3312 (.leaf r3264) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b3216_3312 : Book := .join 3264 (.leaf r3216) (.leaf r3264)
private theorem s3216_3312 : Transfer r3216 r3312 b3216_3312 := transfer_join page3216 page3264
private theorem page3312 : Transfer r3312 r3360 (.leaf r3312) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3360 : Transfer r3360 r3408 (.leaf r3360) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3408 : Transfer r3408 r3456 (.leaf r3408) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b3360_3456 : Book := .join 3408 (.leaf r3360) (.leaf r3408)
private theorem s3360_3456 : Transfer r3360 r3456 b3360_3456 := transfer_join page3360 page3408
private def b3312_3456 : Book := .join 3360 (.leaf r3312) b3360_3456
private theorem s3312_3456 : Transfer r3312 r3456 b3312_3456 := transfer_join page3312 s3360_3456
private def b3216_3456 : Book := .join 3312 b3216_3312 b3312_3456
private theorem s3216_3456 : Transfer r3216 r3456 b3216_3456 := transfer_join s3216_3312 s3312_3456
private def b3120_3456 : Book := .join 3216 b3120_3216 b3216_3456
private theorem s3120_3456 : Transfer r3120 r3456 b3120_3456 := transfer_join s3120_3216 s3216_3456
private def b2928_3456 : Book := .join 3120 b2928_3120 b3120_3456
private theorem s2928_3456 : Transfer r2928 r3456 b2928_3456 := transfer_join s2928_3120 s3120_3456
private theorem page3456 : Transfer r3456 r3504 (.leaf r3456) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3504 : Transfer r3504 r3552 (.leaf r3504) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b3456_3552 : Book := .join 3504 (.leaf r3456) (.leaf r3504)
private theorem s3456_3552 : Transfer r3456 r3552 b3456_3552 := transfer_join page3456 page3504
private theorem page3552 : Transfer r3552 r3600 (.leaf r3552) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3600 : Transfer r3600 r3648 (.leaf r3600) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b3552_3648 : Book := .join 3600 (.leaf r3552) (.leaf r3600)
private theorem s3552_3648 : Transfer r3552 r3648 b3552_3648 := transfer_join page3552 page3600
private def b3456_3648 : Book := .join 3552 b3456_3552 b3552_3648
private theorem s3456_3648 : Transfer r3456 r3648 b3456_3648 := transfer_join s3456_3552 s3552_3648
private theorem page3648 : Transfer r3648 r3696 (.leaf r3648) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3696 : Transfer r3696 r3744 (.leaf r3696) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b3648_3744 : Book := .join 3696 (.leaf r3648) (.leaf r3696)
private theorem s3648_3744 : Transfer r3648 r3744 b3648_3744 := transfer_join page3648 page3696
private theorem page3744 : Transfer r3744 r3792 (.leaf r3744) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3792 : Transfer r3792 r3840 (.leaf r3792) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b3744_3840 : Book := .join 3792 (.leaf r3744) (.leaf r3792)
private theorem s3744_3840 : Transfer r3744 r3840 b3744_3840 := transfer_join page3744 page3792
private def b3648_3840 : Book := .join 3744 b3648_3744 b3744_3840
private theorem s3648_3840 : Transfer r3648 r3840 b3648_3840 := transfer_join s3648_3744 s3744_3840
private def b3456_3840 : Book := .join 3648 b3456_3648 b3648_3840
private theorem s3456_3840 : Transfer r3456 r3840 b3456_3840 := transfer_join s3456_3648 s3648_3840
private theorem page3840 : Transfer r3840 r3888 (.leaf r3840) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3888 : Transfer r3888 r3936 (.leaf r3888) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b3840_3936 : Book := .join 3888 (.leaf r3840) (.leaf r3888)
private theorem s3840_3936 : Transfer r3840 r3936 b3840_3936 := transfer_join page3840 page3888
private theorem page3936 : Transfer r3936 r3984 (.leaf r3936) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page3984 : Transfer r3984 r4032 (.leaf r3984) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b3936_4032 : Book := .join 3984 (.leaf r3936) (.leaf r3984)
private theorem s3936_4032 : Transfer r3936 r4032 b3936_4032 := transfer_join page3936 page3984
private def b3840_4032 : Book := .join 3936 b3840_3936 b3936_4032
private theorem s3840_4032 : Transfer r3840 r4032 b3840_4032 := transfer_join s3840_3936 s3936_4032
private theorem page4032 : Transfer r4032 r4080 (.leaf r4032) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page4080 : Transfer r4080 r4128 (.leaf r4080) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b4032_4128 : Book := .join 4080 (.leaf r4032) (.leaf r4080)
private theorem s4032_4128 : Transfer r4032 r4128 b4032_4128 := transfer_join page4032 page4080
private theorem page4128 : Transfer r4128 r4176 (.leaf r4128) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page4176 : Transfer r4176 r4224 (.leaf r4176) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page4224 : Transfer r4224 r4272 (.leaf r4224) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b4176_4272 : Book := .join 4224 (.leaf r4176) (.leaf r4224)
private theorem s4176_4272 : Transfer r4176 r4272 b4176_4272 := transfer_join page4176 page4224
private def b4128_4272 : Book := .join 4176 (.leaf r4128) b4176_4272
private theorem s4128_4272 : Transfer r4128 r4272 b4128_4272 := transfer_join page4128 s4176_4272
private def b4032_4272 : Book := .join 4128 b4032_4128 b4128_4272
private theorem s4032_4272 : Transfer r4032 r4272 b4032_4272 := transfer_join s4032_4128 s4128_4272
private def b3840_4272 : Book := .join 4032 b3840_4032 b4032_4272
private theorem s3840_4272 : Transfer r3840 r4272 b3840_4272 := transfer_join s3840_4032 s4032_4272
private def b3456_4272 : Book := .join 3840 b3456_3840 b3840_4272
private theorem s3456_4272 : Transfer r3456 r4272 b3456_4272 := transfer_join s3456_3840 s3840_4272
private def b2928_4272 : Book := .join 3456 b2928_3456 b3456_4272
private theorem s2928_4272 : Transfer r2928 r4272 b2928_4272 := transfer_join s2928_3456 s3456_4272
private theorem page4272 : Transfer r4272 r4320 (.leaf r4272) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page4320 : Transfer r4320 r4368 (.leaf r4320) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b4272_4368 : Book := .join 4320 (.leaf r4272) (.leaf r4320)
private theorem s4272_4368 : Transfer r4272 r4368 b4272_4368 := transfer_join page4272 page4320
private theorem page4368 : Transfer r4368 r4416 (.leaf r4368) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page4416 : Transfer r4416 r4464 (.leaf r4416) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b4368_4464 : Book := .join 4416 (.leaf r4368) (.leaf r4416)
private theorem s4368_4464 : Transfer r4368 r4464 b4368_4464 := transfer_join page4368 page4416
private def b4272_4464 : Book := .join 4368 b4272_4368 b4368_4464
private theorem s4272_4464 : Transfer r4272 r4464 b4272_4464 := transfer_join s4272_4368 s4368_4464
private theorem page4464 : Transfer r4464 r4512 (.leaf r4464) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page4512 : Transfer r4512 r4560 (.leaf r4512) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b4464_4560 : Book := .join 4512 (.leaf r4464) (.leaf r4512)
private theorem s4464_4560 : Transfer r4464 r4560 b4464_4560 := transfer_join page4464 page4512
private theorem page4560 : Transfer r4560 r4608 (.leaf r4560) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page4608 : Transfer r4608 r4656 (.leaf r4608) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b4560_4656 : Book := .join 4608 (.leaf r4560) (.leaf r4608)
private theorem s4560_4656 : Transfer r4560 r4656 b4560_4656 := transfer_join page4560 page4608
private def b4464_4656 : Book := .join 4560 b4464_4560 b4560_4656
private theorem s4464_4656 : Transfer r4464 r4656 b4464_4656 := transfer_join s4464_4560 s4560_4656
private def b4272_4656 : Book := .join 4464 b4272_4464 b4464_4656
private theorem s4272_4656 : Transfer r4272 r4656 b4272_4656 := transfer_join s4272_4464 s4464_4656
private theorem page4656 : Transfer r4656 r4704 (.leaf r4656) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page4704 : Transfer r4704 r4752 (.leaf r4704) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b4656_4752 : Book := .join 4704 (.leaf r4656) (.leaf r4704)
private theorem s4656_4752 : Transfer r4656 r4752 b4656_4752 := transfer_join page4656 page4704
private theorem page4752 : Transfer r4752 r4776 (.leaf r4752) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page4776 : Transfer r4776 r4800 (.leaf r4776) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b4752_4800 : Book := .join 4776 (.leaf r4752) (.leaf r4776)
private theorem s4752_4800 : Transfer r4752 r4800 b4752_4800 := transfer_join page4752 page4776
private def b4656_4800 : Book := .join 4752 b4656_4752 b4752_4800
private theorem s4656_4800 : Transfer r4656 r4800 b4656_4800 := transfer_join s4656_4752 s4752_4800
private theorem page4800 : Transfer r4800 r4824 (.leaf r4800) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page4824 : Transfer r4824 r4848 (.leaf r4824) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b4800_4848 : Book := .join 4824 (.leaf r4800) (.leaf r4824)
private theorem s4800_4848 : Transfer r4800 r4848 b4800_4848 := transfer_join page4800 page4824
private theorem page4848 : Transfer r4848 r4872 (.leaf r4848) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page4872 : Transfer r4872 r4896 (.leaf r4872) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page4896 : Transfer r4896 r4920 (.leaf r4896) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b4872_4920 : Book := .join 4896 (.leaf r4872) (.leaf r4896)
private theorem s4872_4920 : Transfer r4872 r4920 b4872_4920 := transfer_join page4872 page4896
private def b4848_4920 : Book := .join 4872 (.leaf r4848) b4872_4920
private theorem s4848_4920 : Transfer r4848 r4920 b4848_4920 := transfer_join page4848 s4872_4920
private def b4800_4920 : Book := .join 4848 b4800_4848 b4848_4920
private theorem s4800_4920 : Transfer r4800 r4920 b4800_4920 := transfer_join s4800_4848 s4848_4920
private def b4656_4920 : Book := .join 4800 b4656_4800 b4800_4920
private theorem s4656_4920 : Transfer r4656 r4920 b4656_4920 := transfer_join s4656_4800 s4800_4920
private def b4272_4920 : Book := .join 4656 b4272_4656 b4656_4920
private theorem s4272_4920 : Transfer r4272 r4920 b4272_4920 := transfer_join s4272_4656 s4656_4920
private theorem page4920 : Transfer r4920 r4944 (.leaf r4920) :=
  transfer_page 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page4944 : Transfer r4944 r4992 (.leaf r4944) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b4920_4992 : Book := .join 4944 (.leaf r4920) (.leaf r4944)
private theorem s4920_4992 : Transfer r4920 r4992 b4920_4992 := transfer_join page4920 page4944
private theorem page4992 : Transfer r4992 r5040 (.leaf r4992) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page5040 : Transfer r5040 r5088 (.leaf r5040) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b4992_5088 : Book := .join 5040 (.leaf r4992) (.leaf r5040)
private theorem s4992_5088 : Transfer r4992 r5088 b4992_5088 := transfer_join page4992 page5040
private def b4920_5088 : Book := .join 4992 b4920_4992 b4992_5088
private theorem s4920_5088 : Transfer r4920 r5088 b4920_5088 := transfer_join s4920_4992 s4992_5088
private theorem page5088 : Transfer r5088 r5136 (.leaf r5088) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page5136 : Transfer r5136 r5184 (.leaf r5136) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b5088_5184 : Book := .join 5136 (.leaf r5088) (.leaf r5136)
private theorem s5088_5184 : Transfer r5088 r5184 b5088_5184 := transfer_join page5088 page5136
private theorem page5184 : Transfer r5184 r5232 (.leaf r5184) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page5232 : Transfer r5232 r5280 (.leaf r5232) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b5184_5280 : Book := .join 5232 (.leaf r5184) (.leaf r5232)
private theorem s5184_5280 : Transfer r5184 r5280 b5184_5280 := transfer_join page5184 page5232
private def b5088_5280 : Book := .join 5184 b5088_5184 b5184_5280
private theorem s5088_5280 : Transfer r5088 r5280 b5088_5280 := transfer_join s5088_5184 s5184_5280
private def b4920_5280 : Book := .join 5088 b4920_5088 b5088_5280
private theorem s4920_5280 : Transfer r4920 r5280 b4920_5280 := transfer_join s4920_5088 s5088_5280
private theorem page5280 : Transfer r5280 r5328 (.leaf r5280) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page5328 : Transfer r5328 r5376 (.leaf r5328) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b5280_5376 : Book := .join 5328 (.leaf r5280) (.leaf r5328)
private theorem s5280_5376 : Transfer r5280 r5376 b5280_5376 := transfer_join page5280 page5328
private theorem page5376 : Transfer r5376 r5424 (.leaf r5376) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page5424 : Transfer r5424 r5472 (.leaf r5424) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b5376_5472 : Book := .join 5424 (.leaf r5376) (.leaf r5424)
private theorem s5376_5472 : Transfer r5376 r5472 b5376_5472 := transfer_join page5376 page5424
private def b5280_5472 : Book := .join 5376 b5280_5376 b5376_5472
private theorem s5280_5472 : Transfer r5280 r5472 b5280_5472 := transfer_join s5280_5376 s5376_5472
private theorem page5472 : Transfer r5472 r5520 (.leaf r5472) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page5520 : Transfer r5520 r5568 (.leaf r5520) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b5472_5568 : Book := .join 5520 (.leaf r5472) (.leaf r5520)
private theorem s5472_5568 : Transfer r5472 r5568 b5472_5568 := transfer_join page5472 page5520
private theorem page5568 : Transfer r5568 r5616 (.leaf r5568) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page5616 : Transfer r5616 r5664 (.leaf r5616) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page5664 : Transfer r5664 r5712 (.leaf r5664) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b5616_5712 : Book := .join 5664 (.leaf r5616) (.leaf r5664)
private theorem s5616_5712 : Transfer r5616 r5712 b5616_5712 := transfer_join page5616 page5664
private def b5568_5712 : Book := .join 5616 (.leaf r5568) b5616_5712
private theorem s5568_5712 : Transfer r5568 r5712 b5568_5712 := transfer_join page5568 s5616_5712
private def b5472_5712 : Book := .join 5568 b5472_5568 b5568_5712
private theorem s5472_5712 : Transfer r5472 r5712 b5472_5712 := transfer_join s5472_5568 s5568_5712
private def b5280_5712 : Book := .join 5472 b5280_5472 b5472_5712
private theorem s5280_5712 : Transfer r5280 r5712 b5280_5712 := transfer_join s5280_5472 s5472_5712
private def b4920_5712 : Book := .join 5280 b4920_5280 b5280_5712
private theorem s4920_5712 : Transfer r4920 r5712 b4920_5712 := transfer_join s4920_5280 s5280_5712
private def b4272_5712 : Book := .join 4920 b4272_4920 b4920_5712
private theorem s4272_5712 : Transfer r4272 r5712 b4272_5712 := transfer_join s4272_4920 s4920_5712
private def b2928_5712 : Book := .join 4272 b2928_4272 b4272_5712
private theorem s2928_5712 : Transfer r2928 r5712 b2928_5712 := transfer_join s2928_4272 s4272_5712
private theorem page5712 : Transfer r5712 r5760 (.leaf r5712) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page5760 : Transfer r5760 r5808 (.leaf r5760) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b5712_5808 : Book := .join 5760 (.leaf r5712) (.leaf r5760)
private theorem s5712_5808 : Transfer r5712 r5808 b5712_5808 := transfer_join page5712 page5760
private theorem page5808 : Transfer r5808 r5856 (.leaf r5808) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page5856 : Transfer r5856 r5904 (.leaf r5856) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b5808_5904 : Book := .join 5856 (.leaf r5808) (.leaf r5856)
private theorem s5808_5904 : Transfer r5808 r5904 b5808_5904 := transfer_join page5808 page5856
private def b5712_5904 : Book := .join 5808 b5712_5808 b5808_5904
private theorem s5712_5904 : Transfer r5712 r5904 b5712_5904 := transfer_join s5712_5808 s5808_5904
private theorem page5904 : Transfer r5904 r5952 (.leaf r5904) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page5952 : Transfer r5952 r6000 (.leaf r5952) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b5904_6000 : Book := .join 5952 (.leaf r5904) (.leaf r5952)
private theorem s5904_6000 : Transfer r5904 r6000 b5904_6000 := transfer_join page5904 page5952
private theorem page6000 : Transfer r6000 r6048 (.leaf r6000) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page6048 : Transfer r6048 r6096 (.leaf r6048) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b6000_6096 : Book := .join 6048 (.leaf r6000) (.leaf r6048)
private theorem s6000_6096 : Transfer r6000 r6096 b6000_6096 := transfer_join page6000 page6048
private def b5904_6096 : Book := .join 6000 b5904_6000 b6000_6096
private theorem s5904_6096 : Transfer r5904 r6096 b5904_6096 := transfer_join s5904_6000 s6000_6096
private def b5712_6096 : Book := .join 5904 b5712_5904 b5904_6096
private theorem s5712_6096 : Transfer r5712 r6096 b5712_6096 := transfer_join s5712_5904 s5904_6096
private theorem page6096 : Transfer r6096 r6144 (.leaf r6096) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page6144 : Transfer r6144 r6192 (.leaf r6144) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b6096_6192 : Book := .join 6144 (.leaf r6096) (.leaf r6144)
private theorem s6096_6192 : Transfer r6096 r6192 b6096_6192 := transfer_join page6096 page6144
private theorem page6192 : Transfer r6192 r6240 (.leaf r6192) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page6240 : Transfer r6240 r6336 (.leaf r6240) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b6192_6336 : Book := .join 6240 (.leaf r6192) (.leaf r6240)
private theorem s6192_6336 : Transfer r6192 r6336 b6192_6336 := transfer_join page6192 page6240
private def b6096_6336 : Book := .join 6192 b6096_6192 b6192_6336
private theorem s6096_6336 : Transfer r6096 r6336 b6096_6336 := transfer_join s6096_6192 s6192_6336
private theorem page6336 : Transfer r6336 r6432 (.leaf r6336) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page6432 : Transfer r6432 r6528 (.leaf r6432) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b6336_6528 : Book := .join 6432 (.leaf r6336) (.leaf r6432)
private theorem s6336_6528 : Transfer r6336 r6528 b6336_6528 := transfer_join page6336 page6432
private theorem page6528 : Transfer r6528 r6624 (.leaf r6528) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page6624 : Transfer r6624 r6720 (.leaf r6624) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page6720 : Transfer r6720 r6816 (.leaf r6720) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b6624_6816 : Book := .join 6720 (.leaf r6624) (.leaf r6720)
private theorem s6624_6816 : Transfer r6624 r6816 b6624_6816 := transfer_join page6624 page6720
private def b6528_6816 : Book := .join 6624 (.leaf r6528) b6624_6816
private theorem s6528_6816 : Transfer r6528 r6816 b6528_6816 := transfer_join page6528 s6624_6816
private def b6336_6816 : Book := .join 6528 b6336_6528 b6528_6816
private theorem s6336_6816 : Transfer r6336 r6816 b6336_6816 := transfer_join s6336_6528 s6528_6816
private def b6096_6816 : Book := .join 6336 b6096_6336 b6336_6816
private theorem s6096_6816 : Transfer r6096 r6816 b6096_6816 := transfer_join s6096_6336 s6336_6816
private def b5712_6816 : Book := .join 6096 b5712_6096 b6096_6816
private theorem s5712_6816 : Transfer r5712 r6816 b5712_6816 := transfer_join s5712_6096 s6096_6816
private theorem page6816 : Transfer r6816 r6864 (.leaf r6816) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page6864 : Transfer r6864 r6912 (.leaf r6864) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b6816_6912 : Book := .join 6864 (.leaf r6816) (.leaf r6864)
private theorem s6816_6912 : Transfer r6816 r6912 b6816_6912 := transfer_join page6816 page6864
private theorem page6912 : Transfer r6912 r6960 (.leaf r6912) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page6960 : Transfer r6960 r7008 (.leaf r6960) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b6912_7008 : Book := .join 6960 (.leaf r6912) (.leaf r6960)
private theorem s6912_7008 : Transfer r6912 r7008 b6912_7008 := transfer_join page6912 page6960
private def b6816_7008 : Book := .join 6912 b6816_6912 b6912_7008
private theorem s6816_7008 : Transfer r6816 r7008 b6816_7008 := transfer_join s6816_6912 s6912_7008
private theorem page7008 : Transfer r7008 r7056 (.leaf r7008) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page7056 : Transfer r7056 r7104 (.leaf r7056) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b7008_7104 : Book := .join 7056 (.leaf r7008) (.leaf r7056)
private theorem s7008_7104 : Transfer r7008 r7104 b7008_7104 := transfer_join page7008 page7056
private theorem page7104 : Transfer r7104 r7152 (.leaf r7104) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page7152 : Transfer r7152 r7200 (.leaf r7152) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b7104_7200 : Book := .join 7152 (.leaf r7104) (.leaf r7152)
private theorem s7104_7200 : Transfer r7104 r7200 b7104_7200 := transfer_join page7104 page7152
private def b7008_7200 : Book := .join 7104 b7008_7104 b7104_7200
private theorem s7008_7200 : Transfer r7008 r7200 b7008_7200 := transfer_join s7008_7104 s7104_7200
private def b6816_7200 : Book := .join 7008 b6816_7008 b7008_7200
private theorem s6816_7200 : Transfer r6816 r7200 b6816_7200 := transfer_join s6816_7008 s7008_7200
private theorem page7200 : Transfer r7200 r7248 (.leaf r7200) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page7248 : Transfer r7248 r7296 (.leaf r7248) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b7200_7296 : Book := .join 7248 (.leaf r7200) (.leaf r7248)
private theorem s7200_7296 : Transfer r7200 r7296 b7200_7296 := transfer_join page7200 page7248
private theorem page7296 : Transfer r7296 r7344 (.leaf r7296) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page7344 : Transfer r7344 r7392 (.leaf r7344) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b7296_7392 : Book := .join 7344 (.leaf r7296) (.leaf r7344)
private theorem s7296_7392 : Transfer r7296 r7392 b7296_7392 := transfer_join page7296 page7344
private def b7200_7392 : Book := .join 7296 b7200_7296 b7296_7392
private theorem s7200_7392 : Transfer r7200 r7392 b7200_7392 := transfer_join s7200_7296 s7296_7392
private theorem page7392 : Transfer r7392 r7440 (.leaf r7392) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page7440 : Transfer r7440 r7488 (.leaf r7440) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b7392_7488 : Book := .join 7440 (.leaf r7392) (.leaf r7440)
private theorem s7392_7488 : Transfer r7392 r7488 b7392_7488 := transfer_join page7392 page7440
private theorem page7488 : Transfer r7488 r7536 (.leaf r7488) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page7536 : Transfer r7536 r7584 (.leaf r7536) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page7584 : Transfer r7584 r7632 (.leaf r7584) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b7536_7632 : Book := .join 7584 (.leaf r7536) (.leaf r7584)
private theorem s7536_7632 : Transfer r7536 r7632 b7536_7632 := transfer_join page7536 page7584
private def b7488_7632 : Book := .join 7536 (.leaf r7488) b7536_7632
private theorem s7488_7632 : Transfer r7488 r7632 b7488_7632 := transfer_join page7488 s7536_7632
private def b7392_7632 : Book := .join 7488 b7392_7488 b7488_7632
private theorem s7392_7632 : Transfer r7392 r7632 b7392_7632 := transfer_join s7392_7488 s7488_7632
private def b7200_7632 : Book := .join 7392 b7200_7392 b7392_7632
private theorem s7200_7632 : Transfer r7200 r7632 b7200_7632 := transfer_join s7200_7392 s7392_7632
private def b6816_7632 : Book := .join 7200 b6816_7200 b7200_7632
private theorem s6816_7632 : Transfer r6816 r7632 b6816_7632 := transfer_join s6816_7200 s7200_7632
private def b5712_7632 : Book := .join 6816 b5712_6816 b6816_7632
private theorem s5712_7632 : Transfer r5712 r7632 b5712_7632 := transfer_join s5712_6816 s6816_7632
private theorem page7632 : Transfer r7632 r7680 (.leaf r7632) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page7680 : Transfer r7680 r7728 (.leaf r7680) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b7632_7728 : Book := .join 7680 (.leaf r7632) (.leaf r7680)
private theorem s7632_7728 : Transfer r7632 r7728 b7632_7728 := transfer_join page7632 page7680
private theorem page7728 : Transfer r7728 r7776 (.leaf r7728) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page7776 : Transfer r7776 r7824 (.leaf r7776) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b7728_7824 : Book := .join 7776 (.leaf r7728) (.leaf r7776)
private theorem s7728_7824 : Transfer r7728 r7824 b7728_7824 := transfer_join page7728 page7776
private def b7632_7824 : Book := .join 7728 b7632_7728 b7728_7824
private theorem s7632_7824 : Transfer r7632 r7824 b7632_7824 := transfer_join s7632_7728 s7728_7824
private theorem page7824 : Transfer r7824 r7872 (.leaf r7824) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page7872 : Transfer r7872 r7920 (.leaf r7872) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b7824_7920 : Book := .join 7872 (.leaf r7824) (.leaf r7872)
private theorem s7824_7920 : Transfer r7824 r7920 b7824_7920 := transfer_join page7824 page7872
private theorem page7920 : Transfer r7920 r7968 (.leaf r7920) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page7968 : Transfer r7968 r8016 (.leaf r7968) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b7920_8016 : Book := .join 7968 (.leaf r7920) (.leaf r7968)
private theorem s7920_8016 : Transfer r7920 r8016 b7920_8016 := transfer_join page7920 page7968
private def b7824_8016 : Book := .join 7920 b7824_7920 b7920_8016
private theorem s7824_8016 : Transfer r7824 r8016 b7824_8016 := transfer_join s7824_7920 s7920_8016
private def b7632_8016 : Book := .join 7824 b7632_7824 b7824_8016
private theorem s7632_8016 : Transfer r7632 r8016 b7632_8016 := transfer_join s7632_7824 s7824_8016
private theorem page8016 : Transfer r8016 r8064 (.leaf r8016) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page8064 : Transfer r8064 r8112 (.leaf r8064) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b8016_8112 : Book := .join 8064 (.leaf r8016) (.leaf r8064)
private theorem s8016_8112 : Transfer r8016 r8112 b8016_8112 := transfer_join page8016 page8064
private theorem page8112 : Transfer r8112 r8160 (.leaf r8112) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page8160 : Transfer r8160 r8208 (.leaf r8160) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b8112_8208 : Book := .join 8160 (.leaf r8112) (.leaf r8160)
private theorem s8112_8208 : Transfer r8112 r8208 b8112_8208 := transfer_join page8112 page8160
private def b8016_8208 : Book := .join 8112 b8016_8112 b8112_8208
private theorem s8016_8208 : Transfer r8016 r8208 b8016_8208 := transfer_join s8016_8112 s8112_8208
private theorem page8208 : Transfer r8208 r8256 (.leaf r8208) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page8256 : Transfer r8256 r8304 (.leaf r8256) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b8208_8304 : Book := .join 8256 (.leaf r8208) (.leaf r8256)
private theorem s8208_8304 : Transfer r8208 r8304 b8208_8304 := transfer_join page8208 page8256
private theorem page8304 : Transfer r8304 r8352 (.leaf r8304) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page8352 : Transfer r8352 r8400 (.leaf r8352) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page8400 : Transfer r8400 r8448 (.leaf r8400) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b8352_8448 : Book := .join 8400 (.leaf r8352) (.leaf r8400)
private theorem s8352_8448 : Transfer r8352 r8448 b8352_8448 := transfer_join page8352 page8400
private def b8304_8448 : Book := .join 8352 (.leaf r8304) b8352_8448
private theorem s8304_8448 : Transfer r8304 r8448 b8304_8448 := transfer_join page8304 s8352_8448
private def b8208_8448 : Book := .join 8304 b8208_8304 b8304_8448
private theorem s8208_8448 : Transfer r8208 r8448 b8208_8448 := transfer_join s8208_8304 s8304_8448
private def b8016_8448 : Book := .join 8208 b8016_8208 b8208_8448
private theorem s8016_8448 : Transfer r8016 r8448 b8016_8448 := transfer_join s8016_8208 s8208_8448
private def b7632_8448 : Book := .join 8016 b7632_8016 b8016_8448
private theorem s7632_8448 : Transfer r7632 r8448 b7632_8448 := transfer_join s7632_8016 s8016_8448
private theorem page8448 : Transfer r8448 r8496 (.leaf r8448) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page8496 : Transfer r8496 r8544 (.leaf r8496) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b8448_8544 : Book := .join 8496 (.leaf r8448) (.leaf r8496)
private theorem s8448_8544 : Transfer r8448 r8544 b8448_8544 := transfer_join page8448 page8496
private theorem page8544 : Transfer r8544 r8592 (.leaf r8544) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page8592 : Transfer r8592 r8640 (.leaf r8592) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b8544_8640 : Book := .join 8592 (.leaf r8544) (.leaf r8592)
private theorem s8544_8640 : Transfer r8544 r8640 b8544_8640 := transfer_join page8544 page8592
private def b8448_8640 : Book := .join 8544 b8448_8544 b8544_8640
private theorem s8448_8640 : Transfer r8448 r8640 b8448_8640 := transfer_join s8448_8544 s8544_8640
private theorem page8640 : Transfer r8640 r8688 (.leaf r8640) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page8688 : Transfer r8688 r8736 (.leaf r8688) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b8640_8736 : Book := .join 8688 (.leaf r8640) (.leaf r8688)
private theorem s8640_8736 : Transfer r8640 r8736 b8640_8736 := transfer_join page8640 page8688
private theorem page8736 : Transfer r8736 r8784 (.leaf r8736) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page8784 : Transfer r8784 r8832 (.leaf r8784) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page8832 : Transfer r8832 r8880 (.leaf r8832) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b8784_8880 : Book := .join 8832 (.leaf r8784) (.leaf r8832)
private theorem s8784_8880 : Transfer r8784 r8880 b8784_8880 := transfer_join page8784 page8832
private def b8736_8880 : Book := .join 8784 (.leaf r8736) b8784_8880
private theorem s8736_8880 : Transfer r8736 r8880 b8736_8880 := transfer_join page8736 s8784_8880
private def b8640_8880 : Book := .join 8736 b8640_8736 b8736_8880
private theorem s8640_8880 : Transfer r8640 r8880 b8640_8880 := transfer_join s8640_8736 s8736_8880
private def b8448_8880 : Book := .join 8640 b8448_8640 b8640_8880
private theorem s8448_8880 : Transfer r8448 r8880 b8448_8880 := transfer_join s8448_8640 s8640_8880
private theorem page8880 : Transfer r8880 r8928 (.leaf r8880) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page8928 : Transfer r8928 r8976 (.leaf r8928) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b8880_8976 : Book := .join 8928 (.leaf r8880) (.leaf r8928)
private theorem s8880_8976 : Transfer r8880 r8976 b8880_8976 := transfer_join page8880 page8928
private theorem page8976 : Transfer r8976 r9024 (.leaf r8976) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page9024 : Transfer r9024 r9072 (.leaf r9024) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b8976_9072 : Book := .join 9024 (.leaf r8976) (.leaf r9024)
private theorem s8976_9072 : Transfer r8976 r9072 b8976_9072 := transfer_join page8976 page9024
private def b8880_9072 : Book := .join 8976 b8880_8976 b8976_9072
private theorem s8880_9072 : Transfer r8880 r9072 b8880_9072 := transfer_join s8880_8976 s8976_9072
private theorem page9072 : Transfer r9072 r9120 (.leaf r9072) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page9120 : Transfer r9120 r9168 (.leaf r9120) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b9072_9168 : Book := .join 9120 (.leaf r9072) (.leaf r9120)
private theorem s9072_9168 : Transfer r9072 r9168 b9072_9168 := transfer_join page9072 page9120
private theorem page9168 : Transfer r9168 r9216 (.leaf r9168) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page9216 : Transfer r9216 r9264 (.leaf r9216) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page9264 : Transfer r9264 r9312 (.leaf r9264) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b9216_9312 : Book := .join 9264 (.leaf r9216) (.leaf r9264)
private theorem s9216_9312 : Transfer r9216 r9312 b9216_9312 := transfer_join page9216 page9264
private def b9168_9312 : Book := .join 9216 (.leaf r9168) b9216_9312
private theorem s9168_9312 : Transfer r9168 r9312 b9168_9312 := transfer_join page9168 s9216_9312
private def b9072_9312 : Book := .join 9168 b9072_9168 b9168_9312
private theorem s9072_9312 : Transfer r9072 r9312 b9072_9312 := transfer_join s9072_9168 s9168_9312
private def b8880_9312 : Book := .join 9072 b8880_9072 b9072_9312
private theorem s8880_9312 : Transfer r8880 r9312 b8880_9312 := transfer_join s8880_9072 s9072_9312
private def b8448_9312 : Book := .join 8880 b8448_8880 b8880_9312
private theorem s8448_9312 : Transfer r8448 r9312 b8448_9312 := transfer_join s8448_8880 s8880_9312
private def b7632_9312 : Book := .join 8448 b7632_8448 b8448_9312
private theorem s7632_9312 : Transfer r7632 r9312 b7632_9312 := transfer_join s7632_8448 s8448_9312
private def b5712_9312 : Book := .join 7632 b5712_7632 b7632_9312
private theorem s5712_9312 : Transfer r5712 r9312 b5712_9312 := transfer_join s5712_7632 s7632_9312
private def b2928_9312 : Book := .join 5712 b2928_5712 b5712_9312
private theorem s2928_9312 : Transfer r2928 r9312 b2928_9312 := transfer_join s2928_5712 s5712_9312
private def b0_9312 : Book := .join 2928 b0_2928 b2928_9312
private theorem s0_9312 : Transfer r0 r9312 b0_9312 := transfer_join s0_2928 s2928_9312
private theorem page9312 : Transfer r9312 r9360 (.leaf r9312) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page9360 : Transfer r9360 r9408 (.leaf r9360) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b9312_9408 : Book := .join 9360 (.leaf r9312) (.leaf r9360)
private theorem s9312_9408 : Transfer r9312 r9408 b9312_9408 := transfer_join page9312 page9360
private theorem page9408 : Transfer r9408 r9456 (.leaf r9408) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page9456 : Transfer r9456 r9504 (.leaf r9456) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b9408_9504 : Book := .join 9456 (.leaf r9408) (.leaf r9456)
private theorem s9408_9504 : Transfer r9408 r9504 b9408_9504 := transfer_join page9408 page9456
private def b9312_9504 : Book := .join 9408 b9312_9408 b9408_9504
private theorem s9312_9504 : Transfer r9312 r9504 b9312_9504 := transfer_join s9312_9408 s9408_9504
private theorem page9504 : Transfer r9504 r9552 (.leaf r9504) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page9552 : Transfer r9552 r9600 (.leaf r9552) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b9504_9600 : Book := .join 9552 (.leaf r9504) (.leaf r9552)
private theorem s9504_9600 : Transfer r9504 r9600 b9504_9600 := transfer_join page9504 page9552
private theorem page9600 : Transfer r9600 r9648 (.leaf r9600) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page9648 : Transfer r9648 r9696 (.leaf r9648) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b9600_9696 : Book := .join 9648 (.leaf r9600) (.leaf r9648)
private theorem s9600_9696 : Transfer r9600 r9696 b9600_9696 := transfer_join page9600 page9648
private def b9504_9696 : Book := .join 9600 b9504_9600 b9600_9696
private theorem s9504_9696 : Transfer r9504 r9696 b9504_9696 := transfer_join s9504_9600 s9600_9696
private def b9312_9696 : Book := .join 9504 b9312_9504 b9504_9696
private theorem s9312_9696 : Transfer r9312 r9696 b9312_9696 := transfer_join s9312_9504 s9504_9696
private theorem page9696 : Transfer r9696 r9744 (.leaf r9696) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page9744 : Transfer r9744 r9792 (.leaf r9744) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b9696_9792 : Book := .join 9744 (.leaf r9696) (.leaf r9744)
private theorem s9696_9792 : Transfer r9696 r9792 b9696_9792 := transfer_join page9696 page9744
private theorem page9792 : Transfer r9792 r9840 (.leaf r9792) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page9840 : Transfer r9840 r9888 (.leaf r9840) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b9792_9888 : Book := .join 9840 (.leaf r9792) (.leaf r9840)
private theorem s9792_9888 : Transfer r9792 r9888 b9792_9888 := transfer_join page9792 page9840
private def b9696_9888 : Book := .join 9792 b9696_9792 b9792_9888
private theorem s9696_9888 : Transfer r9696 r9888 b9696_9888 := transfer_join s9696_9792 s9792_9888
private theorem page9888 : Transfer r9888 r9936 (.leaf r9888) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page9936 : Transfer r9936 r9984 (.leaf r9936) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b9888_9984 : Book := .join 9936 (.leaf r9888) (.leaf r9936)
private theorem s9888_9984 : Transfer r9888 r9984 b9888_9984 := transfer_join page9888 page9936
private theorem page9984 : Transfer r9984 r10032 (.leaf r9984) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page10032 : Transfer r10032 r10080 (.leaf r10032) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page10080 : Transfer r10080 r10128 (.leaf r10080) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b10032_10128 : Book := .join 10080 (.leaf r10032) (.leaf r10080)
private theorem s10032_10128 : Transfer r10032 r10128 b10032_10128 := transfer_join page10032 page10080
private def b9984_10128 : Book := .join 10032 (.leaf r9984) b10032_10128
private theorem s9984_10128 : Transfer r9984 r10128 b9984_10128 := transfer_join page9984 s10032_10128
private def b9888_10128 : Book := .join 9984 b9888_9984 b9984_10128
private theorem s9888_10128 : Transfer r9888 r10128 b9888_10128 := transfer_join s9888_9984 s9984_10128
private def b9696_10128 : Book := .join 9888 b9696_9888 b9888_10128
private theorem s9696_10128 : Transfer r9696 r10128 b9696_10128 := transfer_join s9696_9888 s9888_10128
private def b9312_10128 : Book := .join 9696 b9312_9696 b9696_10128
private theorem s9312_10128 : Transfer r9312 r10128 b9312_10128 := transfer_join s9312_9696 s9696_10128
private theorem page10128 : Transfer r10128 r10176 (.leaf r10128) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page10176 : Transfer r10176 r10224 (.leaf r10176) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b10128_10224 : Book := .join 10176 (.leaf r10128) (.leaf r10176)
private theorem s10128_10224 : Transfer r10128 r10224 b10128_10224 := transfer_join page10128 page10176
private theorem page10224 : Transfer r10224 r10272 (.leaf r10224) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page10272 : Transfer r10272 r10320 (.leaf r10272) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b10224_10320 : Book := .join 10272 (.leaf r10224) (.leaf r10272)
private theorem s10224_10320 : Transfer r10224 r10320 b10224_10320 := transfer_join page10224 page10272
private def b10128_10320 : Book := .join 10224 b10128_10224 b10224_10320
private theorem s10128_10320 : Transfer r10128 r10320 b10128_10320 := transfer_join s10128_10224 s10224_10320
private theorem page10320 : Transfer r10320 r10368 (.leaf r10320) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page10368 : Transfer r10368 r10416 (.leaf r10368) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b10320_10416 : Book := .join 10368 (.leaf r10320) (.leaf r10368)
private theorem s10320_10416 : Transfer r10320 r10416 b10320_10416 := transfer_join page10320 page10368
private theorem page10416 : Transfer r10416 r10464 (.leaf r10416) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page10464 : Transfer r10464 r10512 (.leaf r10464) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b10416_10512 : Book := .join 10464 (.leaf r10416) (.leaf r10464)
private theorem s10416_10512 : Transfer r10416 r10512 b10416_10512 := transfer_join page10416 page10464
private def b10320_10512 : Book := .join 10416 b10320_10416 b10416_10512
private theorem s10320_10512 : Transfer r10320 r10512 b10320_10512 := transfer_join s10320_10416 s10416_10512
private def b10128_10512 : Book := .join 10320 b10128_10320 b10320_10512
private theorem s10128_10512 : Transfer r10128 r10512 b10128_10512 := transfer_join s10128_10320 s10320_10512
private theorem page10512 : Transfer r10512 r10560 (.leaf r10512) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page10560 : Transfer r10560 r10608 (.leaf r10560) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b10512_10608 : Book := .join 10560 (.leaf r10512) (.leaf r10560)
private theorem s10512_10608 : Transfer r10512 r10608 b10512_10608 := transfer_join page10512 page10560
private theorem page10608 : Transfer r10608 r10656 (.leaf r10608) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page10656 : Transfer r10656 r10704 (.leaf r10656) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b10608_10704 : Book := .join 10656 (.leaf r10608) (.leaf r10656)
private theorem s10608_10704 : Transfer r10608 r10704 b10608_10704 := transfer_join page10608 page10656
private def b10512_10704 : Book := .join 10608 b10512_10608 b10608_10704
private theorem s10512_10704 : Transfer r10512 r10704 b10512_10704 := transfer_join s10512_10608 s10608_10704
private theorem page10704 : Transfer r10704 r10752 (.leaf r10704) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page10752 : Transfer r10752 r10800 (.leaf r10752) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b10704_10800 : Book := .join 10752 (.leaf r10704) (.leaf r10752)
private theorem s10704_10800 : Transfer r10704 r10800 b10704_10800 := transfer_join page10704 page10752
private theorem page10800 : Transfer r10800 r10848 (.leaf r10800) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page10848 : Transfer r10848 r10944 (.leaf r10848) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page10944 : Transfer r10944 r11040 (.leaf r10944) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b10848_11040 : Book := .join 10944 (.leaf r10848) (.leaf r10944)
private theorem s10848_11040 : Transfer r10848 r11040 b10848_11040 := transfer_join page10848 page10944
private def b10800_11040 : Book := .join 10848 (.leaf r10800) b10848_11040
private theorem s10800_11040 : Transfer r10800 r11040 b10800_11040 := transfer_join page10800 s10848_11040
private def b10704_11040 : Book := .join 10800 b10704_10800 b10800_11040
private theorem s10704_11040 : Transfer r10704 r11040 b10704_11040 := transfer_join s10704_10800 s10800_11040
private def b10512_11040 : Book := .join 10704 b10512_10704 b10704_11040
private theorem s10512_11040 : Transfer r10512 r11040 b10512_11040 := transfer_join s10512_10704 s10704_11040
private def b10128_11040 : Book := .join 10512 b10128_10512 b10512_11040
private theorem s10128_11040 : Transfer r10128 r11040 b10128_11040 := transfer_join s10128_10512 s10512_11040
private def b9312_11040 : Book := .join 10128 b9312_10128 b10128_11040
private theorem s9312_11040 : Transfer r9312 r11040 b9312_11040 := transfer_join s9312_10128 s10128_11040
private theorem page11040 : Transfer r11040 r11136 (.leaf r11040) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page11136 : Transfer r11136 r11232 (.leaf r11136) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b11040_11232 : Book := .join 11136 (.leaf r11040) (.leaf r11136)
private theorem s11040_11232 : Transfer r11040 r11232 b11040_11232 := transfer_join page11040 page11136
private theorem page11232 : Transfer r11232 r11328 (.leaf r11232) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page11328 : Transfer r11328 r11424 (.leaf r11328) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b11232_11424 : Book := .join 11328 (.leaf r11232) (.leaf r11328)
private theorem s11232_11424 : Transfer r11232 r11424 b11232_11424 := transfer_join page11232 page11328
private def b11040_11424 : Book := .join 11232 b11040_11232 b11232_11424
private theorem s11040_11424 : Transfer r11040 r11424 b11040_11424 := transfer_join s11040_11232 s11232_11424
private theorem page11424 : Transfer r11424 r11520 (.leaf r11424) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page11520 : Transfer r11520 r11616 (.leaf r11520) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b11424_11616 : Book := .join 11520 (.leaf r11424) (.leaf r11520)
private theorem s11424_11616 : Transfer r11424 r11616 b11424_11616 := transfer_join page11424 page11520
private theorem page11616 : Transfer r11616 r11712 (.leaf r11616) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page11712 : Transfer r11712 r11808 (.leaf r11712) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b11616_11808 : Book := .join 11712 (.leaf r11616) (.leaf r11712)
private theorem s11616_11808 : Transfer r11616 r11808 b11616_11808 := transfer_join page11616 page11712
private def b11424_11808 : Book := .join 11616 b11424_11616 b11616_11808
private theorem s11424_11808 : Transfer r11424 r11808 b11424_11808 := transfer_join s11424_11616 s11616_11808
private def b11040_11808 : Book := .join 11424 b11040_11424 b11424_11808
private theorem s11040_11808 : Transfer r11040 r11808 b11040_11808 := transfer_join s11040_11424 s11424_11808
private theorem page11808 : Transfer r11808 r11904 (.leaf r11808) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page11904 : Transfer r11904 r12000 (.leaf r11904) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b11808_12000 : Book := .join 11904 (.leaf r11808) (.leaf r11904)
private theorem s11808_12000 : Transfer r11808 r12000 b11808_12000 := transfer_join page11808 page11904
private theorem page12000 : Transfer r12000 r12096 (.leaf r12000) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page12096 : Transfer r12096 r12192 (.leaf r12096) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b12000_12192 : Book := .join 12096 (.leaf r12000) (.leaf r12096)
private theorem s12000_12192 : Transfer r12000 r12192 b12000_12192 := transfer_join page12000 page12096
private def b11808_12192 : Book := .join 12000 b11808_12000 b12000_12192
private theorem s11808_12192 : Transfer r11808 r12192 b11808_12192 := transfer_join s11808_12000 s12000_12192
private theorem page12192 : Transfer r12192 r12288 (.leaf r12192) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page12288 : Transfer r12288 r12384 (.leaf r12288) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b12192_12384 : Book := .join 12288 (.leaf r12192) (.leaf r12288)
private theorem s12192_12384 : Transfer r12192 r12384 b12192_12384 := transfer_join page12192 page12288
private theorem page12384 : Transfer r12384 r12480 (.leaf r12384) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page12480 : Transfer r12480 r12576 (.leaf r12480) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page12576 : Transfer r12576 r12672 (.leaf r12576) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b12480_12672 : Book := .join 12576 (.leaf r12480) (.leaf r12576)
private theorem s12480_12672 : Transfer r12480 r12672 b12480_12672 := transfer_join page12480 page12576
private def b12384_12672 : Book := .join 12480 (.leaf r12384) b12480_12672
private theorem s12384_12672 : Transfer r12384 r12672 b12384_12672 := transfer_join page12384 s12480_12672
private def b12192_12672 : Book := .join 12384 b12192_12384 b12384_12672
private theorem s12192_12672 : Transfer r12192 r12672 b12192_12672 := transfer_join s12192_12384 s12384_12672
private def b11808_12672 : Book := .join 12192 b11808_12192 b12192_12672
private theorem s11808_12672 : Transfer r11808 r12672 b11808_12672 := transfer_join s11808_12192 s12192_12672
private def b11040_12672 : Book := .join 11808 b11040_11808 b11808_12672
private theorem s11040_12672 : Transfer r11040 r12672 b11040_12672 := transfer_join s11040_11808 s11808_12672
private theorem page12672 : Transfer r12672 r12768 (.leaf r12672) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page12768 : Transfer r12768 r12816 (.leaf r12768) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b12672_12816 : Book := .join 12768 (.leaf r12672) (.leaf r12768)
private theorem s12672_12816 : Transfer r12672 r12816 b12672_12816 := transfer_join page12672 page12768
private theorem page12816 : Transfer r12816 r12864 (.leaf r12816) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page12864 : Transfer r12864 r12912 (.leaf r12864) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b12816_12912 : Book := .join 12864 (.leaf r12816) (.leaf r12864)
private theorem s12816_12912 : Transfer r12816 r12912 b12816_12912 := transfer_join page12816 page12864
private def b12672_12912 : Book := .join 12816 b12672_12816 b12816_12912
private theorem s12672_12912 : Transfer r12672 r12912 b12672_12912 := transfer_join s12672_12816 s12816_12912
private theorem page12912 : Transfer r12912 r12960 (.leaf r12912) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page12960 : Transfer r12960 r13008 (.leaf r12960) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b12912_13008 : Book := .join 12960 (.leaf r12912) (.leaf r12960)
private theorem s12912_13008 : Transfer r12912 r13008 b12912_13008 := transfer_join page12912 page12960
private theorem page13008 : Transfer r13008 r13056 (.leaf r13008) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page13056 : Transfer r13056 r13104 (.leaf r13056) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b13008_13104 : Book := .join 13056 (.leaf r13008) (.leaf r13056)
private theorem s13008_13104 : Transfer r13008 r13104 b13008_13104 := transfer_join page13008 page13056
private def b12912_13104 : Book := .join 13008 b12912_13008 b13008_13104
private theorem s12912_13104 : Transfer r12912 r13104 b12912_13104 := transfer_join s12912_13008 s13008_13104
private def b12672_13104 : Book := .join 12912 b12672_12912 b12912_13104
private theorem s12672_13104 : Transfer r12672 r13104 b12672_13104 := transfer_join s12672_12912 s12912_13104
private theorem page13104 : Transfer r13104 r13152 (.leaf r13104) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page13152 : Transfer r13152 r13200 (.leaf r13152) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b13104_13200 : Book := .join 13152 (.leaf r13104) (.leaf r13152)
private theorem s13104_13200 : Transfer r13104 r13200 b13104_13200 := transfer_join page13104 page13152
private theorem page13200 : Transfer r13200 r13248 (.leaf r13200) :=
  transfer_page 48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page13248 : Transfer r13248 r13344 (.leaf r13248) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b13200_13344 : Book := .join 13248 (.leaf r13200) (.leaf r13248)
private theorem s13200_13344 : Transfer r13200 r13344 b13200_13344 := transfer_join page13200 page13248
private def b13104_13344 : Book := .join 13200 b13104_13200 b13200_13344
private theorem s13104_13344 : Transfer r13104 r13344 b13104_13344 := transfer_join s13104_13200 s13200_13344
private theorem page13344 : Transfer r13344 r13440 (.leaf r13344) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page13440 : Transfer r13440 r13536 (.leaf r13440) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b13344_13536 : Book := .join 13440 (.leaf r13344) (.leaf r13440)
private theorem s13344_13536 : Transfer r13344 r13536 b13344_13536 := transfer_join page13344 page13440
private theorem page13536 : Transfer r13536 r13632 (.leaf r13536) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page13632 : Transfer r13632 r13728 (.leaf r13632) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page13728 : Transfer r13728 r13824 (.leaf r13728) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b13632_13824 : Book := .join 13728 (.leaf r13632) (.leaf r13728)
private theorem s13632_13824 : Transfer r13632 r13824 b13632_13824 := transfer_join page13632 page13728
private def b13536_13824 : Book := .join 13632 (.leaf r13536) b13632_13824
private theorem s13536_13824 : Transfer r13536 r13824 b13536_13824 := transfer_join page13536 s13632_13824
private def b13344_13824 : Book := .join 13536 b13344_13536 b13536_13824
private theorem s13344_13824 : Transfer r13344 r13824 b13344_13824 := transfer_join s13344_13536 s13536_13824
private def b13104_13824 : Book := .join 13344 b13104_13344 b13344_13824
private theorem s13104_13824 : Transfer r13104 r13824 b13104_13824 := transfer_join s13104_13344 s13344_13824
private def b12672_13824 : Book := .join 13104 b12672_13104 b13104_13824
private theorem s12672_13824 : Transfer r12672 r13824 b12672_13824 := transfer_join s12672_13104 s13104_13824
private def b11040_13824 : Book := .join 12672 b11040_12672 b12672_13824
private theorem s11040_13824 : Transfer r11040 r13824 b11040_13824 := transfer_join s11040_12672 s12672_13824
private def b9312_13824 : Book := .join 11040 b9312_11040 b11040_13824
private theorem s9312_13824 : Transfer r9312 r13824 b9312_13824 := transfer_join s9312_11040 s11040_13824
private theorem page13824 : Transfer r13824 r13920 (.leaf r13824) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page13920 : Transfer r13920 r14016 (.leaf r13920) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b13824_14016 : Book := .join 13920 (.leaf r13824) (.leaf r13920)
private theorem s13824_14016 : Transfer r13824 r14016 b13824_14016 := transfer_join page13824 page13920
private theorem page14016 : Transfer r14016 r14112 (.leaf r14016) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page14112 : Transfer r14112 r14208 (.leaf r14112) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b14016_14208 : Book := .join 14112 (.leaf r14016) (.leaf r14112)
private theorem s14016_14208 : Transfer r14016 r14208 b14016_14208 := transfer_join page14016 page14112
private def b13824_14208 : Book := .join 14016 b13824_14016 b14016_14208
private theorem s13824_14208 : Transfer r13824 r14208 b13824_14208 := transfer_join s13824_14016 s14016_14208
private theorem page14208 : Transfer r14208 r14304 (.leaf r14208) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page14304 : Transfer r14304 r14400 (.leaf r14304) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b14208_14400 : Book := .join 14304 (.leaf r14208) (.leaf r14304)
private theorem s14208_14400 : Transfer r14208 r14400 b14208_14400 := transfer_join page14208 page14304
private theorem page14400 : Transfer r14400 r14496 (.leaf r14400) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page14496 : Transfer r14496 r14592 (.leaf r14496) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b14400_14592 : Book := .join 14496 (.leaf r14400) (.leaf r14496)
private theorem s14400_14592 : Transfer r14400 r14592 b14400_14592 := transfer_join page14400 page14496
private def b14208_14592 : Book := .join 14400 b14208_14400 b14400_14592
private theorem s14208_14592 : Transfer r14208 r14592 b14208_14592 := transfer_join s14208_14400 s14400_14592
private def b13824_14592 : Book := .join 14208 b13824_14208 b14208_14592
private theorem s13824_14592 : Transfer r13824 r14592 b13824_14592 := transfer_join s13824_14208 s14208_14592
private theorem page14592 : Transfer r14592 r14688 (.leaf r14592) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page14688 : Transfer r14688 r14784 (.leaf r14688) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b14592_14784 : Book := .join 14688 (.leaf r14592) (.leaf r14688)
private theorem s14592_14784 : Transfer r14592 r14784 b14592_14784 := transfer_join page14592 page14688
private theorem page14784 : Transfer r14784 r14880 (.leaf r14784) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page14880 : Transfer r14880 r14976 (.leaf r14880) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b14784_14976 : Book := .join 14880 (.leaf r14784) (.leaf r14880)
private theorem s14784_14976 : Transfer r14784 r14976 b14784_14976 := transfer_join page14784 page14880
private def b14592_14976 : Book := .join 14784 b14592_14784 b14784_14976
private theorem s14592_14976 : Transfer r14592 r14976 b14592_14976 := transfer_join s14592_14784 s14784_14976
private theorem page14976 : Transfer r14976 r15072 (.leaf r14976) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page15072 : Transfer r15072 r15168 (.leaf r15072) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b14976_15168 : Book := .join 15072 (.leaf r14976) (.leaf r15072)
private theorem s14976_15168 : Transfer r14976 r15168 b14976_15168 := transfer_join page14976 page15072
private theorem page15168 : Transfer r15168 r15264 (.leaf r15168) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page15264 : Transfer r15264 r15360 (.leaf r15264) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page15360 : Transfer r15360 r15456 (.leaf r15360) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b15264_15456 : Book := .join 15360 (.leaf r15264) (.leaf r15360)
private theorem s15264_15456 : Transfer r15264 r15456 b15264_15456 := transfer_join page15264 page15360
private def b15168_15456 : Book := .join 15264 (.leaf r15168) b15264_15456
private theorem s15168_15456 : Transfer r15168 r15456 b15168_15456 := transfer_join page15168 s15264_15456
private def b14976_15456 : Book := .join 15168 b14976_15168 b15168_15456
private theorem s14976_15456 : Transfer r14976 r15456 b14976_15456 := transfer_join s14976_15168 s15168_15456
private def b14592_15456 : Book := .join 14976 b14592_14976 b14976_15456
private theorem s14592_15456 : Transfer r14592 r15456 b14592_15456 := transfer_join s14592_14976 s14976_15456
private def b13824_15456 : Book := .join 14592 b13824_14592 b14592_15456
private theorem s13824_15456 : Transfer r13824 r15456 b13824_15456 := transfer_join s13824_14592 s14592_15456
private theorem page15456 : Transfer r15456 r15552 (.leaf r15456) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page15552 : Transfer r15552 r15648 (.leaf r15552) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b15456_15648 : Book := .join 15552 (.leaf r15456) (.leaf r15552)
private theorem s15456_15648 : Transfer r15456 r15648 b15456_15648 := transfer_join page15456 page15552
private theorem page15648 : Transfer r15648 r15744 (.leaf r15648) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page15744 : Transfer r15744 r15840 (.leaf r15744) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b15648_15840 : Book := .join 15744 (.leaf r15648) (.leaf r15744)
private theorem s15648_15840 : Transfer r15648 r15840 b15648_15840 := transfer_join page15648 page15744
private def b15456_15840 : Book := .join 15648 b15456_15648 b15648_15840
private theorem s15456_15840 : Transfer r15456 r15840 b15456_15840 := transfer_join s15456_15648 s15648_15840
private theorem page15840 : Transfer r15840 r15936 (.leaf r15840) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page15936 : Transfer r15936 r16032 (.leaf r15936) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b15840_16032 : Book := .join 15936 (.leaf r15840) (.leaf r15936)
private theorem s15840_16032 : Transfer r15840 r16032 b15840_16032 := transfer_join page15840 page15936
private theorem page16032 : Transfer r16032 r16128 (.leaf r16032) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page16128 : Transfer r16128 r16224 (.leaf r16128) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b16032_16224 : Book := .join 16128 (.leaf r16032) (.leaf r16128)
private theorem s16032_16224 : Transfer r16032 r16224 b16032_16224 := transfer_join page16032 page16128
private def b15840_16224 : Book := .join 16032 b15840_16032 b16032_16224
private theorem s15840_16224 : Transfer r15840 r16224 b15840_16224 := transfer_join s15840_16032 s16032_16224
private def b15456_16224 : Book := .join 15840 b15456_15840 b15840_16224
private theorem s15456_16224 : Transfer r15456 r16224 b15456_16224 := transfer_join s15456_15840 s15840_16224
private theorem page16224 : Transfer r16224 r16320 (.leaf r16224) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page16320 : Transfer r16320 r16416 (.leaf r16320) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b16224_16416 : Book := .join 16320 (.leaf r16224) (.leaf r16320)
private theorem s16224_16416 : Transfer r16224 r16416 b16224_16416 := transfer_join page16224 page16320
private theorem page16416 : Transfer r16416 r16512 (.leaf r16416) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page16512 : Transfer r16512 r16608 (.leaf r16512) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b16416_16608 : Book := .join 16512 (.leaf r16416) (.leaf r16512)
private theorem s16416_16608 : Transfer r16416 r16608 b16416_16608 := transfer_join page16416 page16512
private def b16224_16608 : Book := .join 16416 b16224_16416 b16416_16608
private theorem s16224_16608 : Transfer r16224 r16608 b16224_16608 := transfer_join s16224_16416 s16416_16608
private theorem page16608 : Transfer r16608 r16704 (.leaf r16608) :=
  transfer_page 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page16704 : Transfer r16704 r16896 (.leaf r16704) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b16608_16896 : Book := .join 16704 (.leaf r16608) (.leaf r16704)
private theorem s16608_16896 : Transfer r16608 r16896 b16608_16896 := transfer_join page16608 page16704
private theorem page16896 : Transfer r16896 r17088 (.leaf r16896) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page17088 : Transfer r17088 r17280 (.leaf r17088) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page17280 : Transfer r17280 r17472 (.leaf r17280) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b17088_17472 : Book := .join 17280 (.leaf r17088) (.leaf r17280)
private theorem s17088_17472 : Transfer r17088 r17472 b17088_17472 := transfer_join page17088 page17280
private def b16896_17472 : Book := .join 17088 (.leaf r16896) b17088_17472
private theorem s16896_17472 : Transfer r16896 r17472 b16896_17472 := transfer_join page16896 s17088_17472
private def b16608_17472 : Book := .join 16896 b16608_16896 b16896_17472
private theorem s16608_17472 : Transfer r16608 r17472 b16608_17472 := transfer_join s16608_16896 s16896_17472
private def b16224_17472 : Book := .join 16608 b16224_16608 b16608_17472
private theorem s16224_17472 : Transfer r16224 r17472 b16224_17472 := transfer_join s16224_16608 s16608_17472
private def b15456_17472 : Book := .join 16224 b15456_16224 b16224_17472
private theorem s15456_17472 : Transfer r15456 r17472 b15456_17472 := transfer_join s15456_16224 s16224_17472
private def b13824_17472 : Book := .join 15456 b13824_15456 b15456_17472
private theorem s13824_17472 : Transfer r13824 r17472 b13824_17472 := transfer_join s13824_15456 s15456_17472
private theorem page17472 : Transfer r17472 r17664 (.leaf r17472) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page17664 : Transfer r17664 r17856 (.leaf r17664) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b17472_17856 : Book := .join 17664 (.leaf r17472) (.leaf r17664)
private theorem s17472_17856 : Transfer r17472 r17856 b17472_17856 := transfer_join page17472 page17664
private theorem page17856 : Transfer r17856 r18048 (.leaf r17856) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page18048 : Transfer r18048 r18240 (.leaf r18048) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b17856_18240 : Book := .join 18048 (.leaf r17856) (.leaf r18048)
private theorem s17856_18240 : Transfer r17856 r18240 b17856_18240 := transfer_join page17856 page18048
private def b17472_18240 : Book := .join 17856 b17472_17856 b17856_18240
private theorem s17472_18240 : Transfer r17472 r18240 b17472_18240 := transfer_join s17472_17856 s17856_18240
private theorem page18240 : Transfer r18240 r18432 (.leaf r18240) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page18432 : Transfer r18432 r18624 (.leaf r18432) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b18240_18624 : Book := .join 18432 (.leaf r18240) (.leaf r18432)
private theorem s18240_18624 : Transfer r18240 r18624 b18240_18624 := transfer_join page18240 page18432
private theorem page18624 : Transfer r18624 r18816 (.leaf r18624) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page18816 : Transfer r18816 r19008 (.leaf r18816) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b18624_19008 : Book := .join 18816 (.leaf r18624) (.leaf r18816)
private theorem s18624_19008 : Transfer r18624 r19008 b18624_19008 := transfer_join page18624 page18816
private def b18240_19008 : Book := .join 18624 b18240_18624 b18624_19008
private theorem s18240_19008 : Transfer r18240 r19008 b18240_19008 := transfer_join s18240_18624 s18624_19008
private def b17472_19008 : Book := .join 18240 b17472_18240 b18240_19008
private theorem s17472_19008 : Transfer r17472 r19008 b17472_19008 := transfer_join s17472_18240 s18240_19008
private theorem page19008 : Transfer r19008 r19200 (.leaf r19008) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page19200 : Transfer r19200 r19392 (.leaf r19200) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b19008_19392 : Book := .join 19200 (.leaf r19008) (.leaf r19200)
private theorem s19008_19392 : Transfer r19008 r19392 b19008_19392 := transfer_join page19008 page19200
private theorem page19392 : Transfer r19392 r19584 (.leaf r19392) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page19584 : Transfer r19584 r19776 (.leaf r19584) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b19392_19776 : Book := .join 19584 (.leaf r19392) (.leaf r19584)
private theorem s19392_19776 : Transfer r19392 r19776 b19392_19776 := transfer_join page19392 page19584
private def b19008_19776 : Book := .join 19392 b19008_19392 b19392_19776
private theorem s19008_19776 : Transfer r19008 r19776 b19008_19776 := transfer_join s19008_19392 s19392_19776
private theorem page19776 : Transfer r19776 r19968 (.leaf r19776) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page19968 : Transfer r19968 r20160 (.leaf r19968) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b19776_20160 : Book := .join 19968 (.leaf r19776) (.leaf r19968)
private theorem s19776_20160 : Transfer r19776 r20160 b19776_20160 := transfer_join page19776 page19968
private theorem page20160 : Transfer r20160 r20352 (.leaf r20160) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page20352 : Transfer r20352 r20544 (.leaf r20352) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page20544 : Transfer r20544 r20736 (.leaf r20544) :=
  transfer_page 192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b20352_20736 : Book := .join 20544 (.leaf r20352) (.leaf r20544)
private theorem s20352_20736 : Transfer r20352 r20736 b20352_20736 := transfer_join page20352 page20544
private def b20160_20736 : Book := .join 20352 (.leaf r20160) b20352_20736
private theorem s20160_20736 : Transfer r20160 r20736 b20160_20736 := transfer_join page20160 s20352_20736
private def b19776_20736 : Book := .join 20160 b19776_20160 b20160_20736
private theorem s19776_20736 : Transfer r19776 r20736 b19776_20736 := transfer_join s19776_20160 s20160_20736
private def b19008_20736 : Book := .join 19776 b19008_19776 b19776_20736
private theorem s19008_20736 : Transfer r19008 r20736 b19008_20736 := transfer_join s19008_19776 s19776_20736
private def b17472_20736 : Book := .join 19008 b17472_19008 b19008_20736
private theorem s17472_20736 : Transfer r17472 r20736 b17472_20736 := transfer_join s17472_19008 s19008_20736
private theorem page20736 : Transfer r20736 r21120 (.leaf r20736) :=
  transfer_page 384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page21120 : Transfer r21120 r21504 (.leaf r21120) :=
  transfer_page 384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b20736_21504 : Book := .join 21120 (.leaf r20736) (.leaf r21120)
private theorem s20736_21504 : Transfer r20736 r21504 b20736_21504 := transfer_join page20736 page21120
private theorem page21504 : Transfer r21504 r21888 (.leaf r21504) :=
  transfer_page 384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page21888 : Transfer r21888 r22272 (.leaf r21888) :=
  transfer_page 384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b21504_22272 : Book := .join 21888 (.leaf r21504) (.leaf r21888)
private theorem s21504_22272 : Transfer r21504 r22272 b21504_22272 := transfer_join page21504 page21888
private def b20736_22272 : Book := .join 21504 b20736_21504 b21504_22272
private theorem s20736_22272 : Transfer r20736 r22272 b20736_22272 := transfer_join s20736_21504 s21504_22272
private theorem page22272 : Transfer r22272 r22656 (.leaf r22272) :=
  transfer_page 384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page22656 : Transfer r22656 r23040 (.leaf r22656) :=
  transfer_page 384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b22272_23040 : Book := .join 22656 (.leaf r22272) (.leaf r22656)
private theorem s22272_23040 : Transfer r22272 r23040 b22272_23040 := transfer_join page22272 page22656
private theorem page23040 : Transfer r23040 r23424 (.leaf r23040) :=
  transfer_page 384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page23424 : Transfer r23424 r23808 (.leaf r23424) :=
  transfer_page 384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page23808 : Transfer r23808 r24192 (.leaf r23808) :=
  transfer_page 384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b23424_24192 : Book := .join 23808 (.leaf r23424) (.leaf r23808)
private theorem s23424_24192 : Transfer r23424 r24192 b23424_24192 := transfer_join page23424 page23808
private def b23040_24192 : Book := .join 23424 (.leaf r23040) b23424_24192
private theorem s23040_24192 : Transfer r23040 r24192 b23040_24192 := transfer_join page23040 s23424_24192
private def b22272_24192 : Book := .join 23040 b22272_23040 b23040_24192
private theorem s22272_24192 : Transfer r22272 r24192 b22272_24192 := transfer_join s22272_23040 s23040_24192
private def b20736_24192 : Book := .join 22272 b20736_22272 b22272_24192
private theorem s20736_24192 : Transfer r20736 r24192 b20736_24192 := transfer_join s20736_22272 s22272_24192
private theorem page24192 : Transfer r24192 r24576 (.leaf r24192) :=
  transfer_page 384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page24576 : Transfer r24576 r24960 (.leaf r24576) :=
  transfer_page 384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b24192_24960 : Book := .join 24576 (.leaf r24192) (.leaf r24576)
private theorem s24192_24960 : Transfer r24192 r24960 b24192_24960 := transfer_join page24192 page24576
private theorem page24960 : Transfer r24960 r25344 (.leaf r24960) :=
  transfer_page 384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page25344 : Transfer r25344 r25856 (.leaf r25344) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b24960_25856 : Book := .join 25344 (.leaf r24960) (.leaf r25344)
private theorem s24960_25856 : Transfer r24960 r25856 b24960_25856 := transfer_join page24960 page25344
private def b24192_25856 : Book := .join 24960 b24192_24960 b24960_25856
private theorem s24192_25856 : Transfer r24192 r25856 b24192_25856 := transfer_join s24192_24960 s24960_25856
private theorem page25856 : Transfer r25856 r26112 (.leaf r25856) :=
  transfer_page 256 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page26112 : Transfer r26112 r26624 (.leaf r26112) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b25856_26624 : Book := .join 26112 (.leaf r25856) (.leaf r26112)
private theorem s25856_26624 : Transfer r25856 r26624 b25856_26624 := transfer_join page25856 page26112
private theorem page26624 : Transfer r26624 r27136 (.leaf r26624) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page27136 : Transfer r27136 r27648 (.leaf r27136) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page27648 : Transfer r27648 r28160 (.leaf r27648) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b27136_28160 : Book := .join 27648 (.leaf r27136) (.leaf r27648)
private theorem s27136_28160 : Transfer r27136 r28160 b27136_28160 := transfer_join page27136 page27648
private def b26624_28160 : Book := .join 27136 (.leaf r26624) b27136_28160
private theorem s26624_28160 : Transfer r26624 r28160 b26624_28160 := transfer_join page26624 s27136_28160
private def b25856_28160 : Book := .join 26624 b25856_26624 b26624_28160
private theorem s25856_28160 : Transfer r25856 r28160 b25856_28160 := transfer_join s25856_26624 s26624_28160
private def b24192_28160 : Book := .join 25856 b24192_25856 b25856_28160
private theorem s24192_28160 : Transfer r24192 r28160 b24192_28160 := transfer_join s24192_25856 s25856_28160
private def b20736_28160 : Book := .join 24192 b20736_24192 b24192_28160
private theorem s20736_28160 : Transfer r20736 r28160 b20736_28160 := transfer_join s20736_24192 s24192_28160
private def b17472_28160 : Book := .join 20736 b17472_20736 b20736_28160
private theorem s17472_28160 : Transfer r17472 r28160 b17472_28160 := transfer_join s17472_20736 s20736_28160
private def b13824_28160 : Book := .join 17472 b13824_17472 b17472_28160
private theorem s13824_28160 : Transfer r13824 r28160 b13824_28160 := transfer_join s13824_17472 s17472_28160
private def b9312_28160 : Book := .join 13824 b9312_13824 b13824_28160
private theorem s9312_28160 : Transfer r9312 r28160 b9312_28160 := transfer_join s9312_13824 s13824_28160
private theorem page28160 : Transfer r28160 r28672 (.leaf r28160) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page28672 : Transfer r28672 r29184 (.leaf r28672) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b28160_29184 : Book := .join 28672 (.leaf r28160) (.leaf r28672)
private theorem s28160_29184 : Transfer r28160 r29184 b28160_29184 := transfer_join page28160 page28672
private theorem page29184 : Transfer r29184 r29696 (.leaf r29184) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page29696 : Transfer r29696 r30208 (.leaf r29696) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b29184_30208 : Book := .join 29696 (.leaf r29184) (.leaf r29696)
private theorem s29184_30208 : Transfer r29184 r30208 b29184_30208 := transfer_join page29184 page29696
private def b28160_30208 : Book := .join 29184 b28160_29184 b29184_30208
private theorem s28160_30208 : Transfer r28160 r30208 b28160_30208 := transfer_join s28160_29184 s29184_30208
private theorem page30208 : Transfer r30208 r30720 (.leaf r30208) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page30720 : Transfer r30720 r31232 (.leaf r30720) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b30208_31232 : Book := .join 30720 (.leaf r30208) (.leaf r30720)
private theorem s30208_31232 : Transfer r30208 r31232 b30208_31232 := transfer_join page30208 page30720
private theorem page31232 : Transfer r31232 r31744 (.leaf r31232) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page31744 : Transfer r31744 r32256 (.leaf r31744) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b31232_32256 : Book := .join 31744 (.leaf r31232) (.leaf r31744)
private theorem s31232_32256 : Transfer r31232 r32256 b31232_32256 := transfer_join page31232 page31744
private def b30208_32256 : Book := .join 31232 b30208_31232 b31232_32256
private theorem s30208_32256 : Transfer r30208 r32256 b30208_32256 := transfer_join s30208_31232 s31232_32256
private def b28160_32256 : Book := .join 30208 b28160_30208 b30208_32256
private theorem s28160_32256 : Transfer r28160 r32256 b28160_32256 := transfer_join s28160_30208 s30208_32256
private theorem page32256 : Transfer r32256 r32768 (.leaf r32256) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page32768 : Transfer r32768 r33280 (.leaf r32768) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b32256_33280 : Book := .join 32768 (.leaf r32256) (.leaf r32768)
private theorem s32256_33280 : Transfer r32256 r33280 b32256_33280 := transfer_join page32256 page32768
private theorem page33280 : Transfer r33280 r33792 (.leaf r33280) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page33792 : Transfer r33792 r34304 (.leaf r33792) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b33280_34304 : Book := .join 33792 (.leaf r33280) (.leaf r33792)
private theorem s33280_34304 : Transfer r33280 r34304 b33280_34304 := transfer_join page33280 page33792
private def b32256_34304 : Book := .join 33280 b32256_33280 b33280_34304
private theorem s32256_34304 : Transfer r32256 r34304 b32256_34304 := transfer_join s32256_33280 s33280_34304
private theorem page34304 : Transfer r34304 r34816 (.leaf r34304) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page34816 : Transfer r34816 r35328 (.leaf r34816) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b34304_35328 : Book := .join 34816 (.leaf r34304) (.leaf r34816)
private theorem s34304_35328 : Transfer r34304 r35328 b34304_35328 := transfer_join page34304 page34816
private theorem page35328 : Transfer r35328 r35840 (.leaf r35328) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page35840 : Transfer r35840 r36352 (.leaf r35840) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page36352 : Transfer r36352 r36864 (.leaf r36352) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b35840_36864 : Book := .join 36352 (.leaf r35840) (.leaf r36352)
private theorem s35840_36864 : Transfer r35840 r36864 b35840_36864 := transfer_join page35840 page36352
private def b35328_36864 : Book := .join 35840 (.leaf r35328) b35840_36864
private theorem s35328_36864 : Transfer r35328 r36864 b35328_36864 := transfer_join page35328 s35840_36864
private def b34304_36864 : Book := .join 35328 b34304_35328 b35328_36864
private theorem s34304_36864 : Transfer r34304 r36864 b34304_36864 := transfer_join s34304_35328 s35328_36864
private def b32256_36864 : Book := .join 34304 b32256_34304 b34304_36864
private theorem s32256_36864 : Transfer r32256 r36864 b32256_36864 := transfer_join s32256_34304 s34304_36864
private def b28160_36864 : Book := .join 32256 b28160_32256 b32256_36864
private theorem s28160_36864 : Transfer r28160 r36864 b28160_36864 := transfer_join s28160_32256 s32256_36864
private theorem page36864 : Transfer r36864 r37376 (.leaf r36864) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page37376 : Transfer r37376 r37888 (.leaf r37376) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b36864_37888 : Book := .join 37376 (.leaf r36864) (.leaf r37376)
private theorem s36864_37888 : Transfer r36864 r37888 b36864_37888 := transfer_join page36864 page37376
private theorem page37888 : Transfer r37888 r38400 (.leaf r37888) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page38400 : Transfer r38400 r38912 (.leaf r38400) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b37888_38912 : Book := .join 38400 (.leaf r37888) (.leaf r38400)
private theorem s37888_38912 : Transfer r37888 r38912 b37888_38912 := transfer_join page37888 page38400
private def b36864_38912 : Book := .join 37888 b36864_37888 b37888_38912
private theorem s36864_38912 : Transfer r36864 r38912 b36864_38912 := transfer_join s36864_37888 s37888_38912
private theorem page38912 : Transfer r38912 r39424 (.leaf r38912) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page39424 : Transfer r39424 r39936 (.leaf r39424) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b38912_39936 : Book := .join 39424 (.leaf r38912) (.leaf r39424)
private theorem s38912_39936 : Transfer r38912 r39936 b38912_39936 := transfer_join page38912 page39424
private theorem page39936 : Transfer r39936 r40448 (.leaf r39936) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page40448 : Transfer r40448 r40960 (.leaf r40448) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b39936_40960 : Book := .join 40448 (.leaf r39936) (.leaf r40448)
private theorem s39936_40960 : Transfer r39936 r40960 b39936_40960 := transfer_join page39936 page40448
private def b38912_40960 : Book := .join 39936 b38912_39936 b39936_40960
private theorem s38912_40960 : Transfer r38912 r40960 b38912_40960 := transfer_join s38912_39936 s39936_40960
private def b36864_40960 : Book := .join 38912 b36864_38912 b38912_40960
private theorem s36864_40960 : Transfer r36864 r40960 b36864_40960 := transfer_join s36864_38912 s38912_40960
private theorem page40960 : Transfer r40960 r41472 (.leaf r40960) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page41472 : Transfer r41472 r41984 (.leaf r41472) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b40960_41984 : Book := .join 41472 (.leaf r40960) (.leaf r41472)
private theorem s40960_41984 : Transfer r40960 r41984 b40960_41984 := transfer_join page40960 page41472
private theorem page41984 : Transfer r41984 r42496 (.leaf r41984) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page42496 : Transfer r42496 r43008 (.leaf r42496) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b41984_43008 : Book := .join 42496 (.leaf r41984) (.leaf r42496)
private theorem s41984_43008 : Transfer r41984 r43008 b41984_43008 := transfer_join page41984 page42496
private def b40960_43008 : Book := .join 41984 b40960_41984 b41984_43008
private theorem s40960_43008 : Transfer r40960 r43008 b40960_43008 := transfer_join s40960_41984 s41984_43008
private theorem page43008 : Transfer r43008 r43520 (.leaf r43008) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page43520 : Transfer r43520 r44032 (.leaf r43520) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b43008_44032 : Book := .join 43520 (.leaf r43008) (.leaf r43520)
private theorem s43008_44032 : Transfer r43008 r44032 b43008_44032 := transfer_join page43008 page43520
private theorem page44032 : Transfer r44032 r44544 (.leaf r44032) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page44544 : Transfer r44544 r45056 (.leaf r44544) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page45056 : Transfer r45056 r45568 (.leaf r45056) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b44544_45568 : Book := .join 45056 (.leaf r44544) (.leaf r45056)
private theorem s44544_45568 : Transfer r44544 r45568 b44544_45568 := transfer_join page44544 page45056
private def b44032_45568 : Book := .join 44544 (.leaf r44032) b44544_45568
private theorem s44032_45568 : Transfer r44032 r45568 b44032_45568 := transfer_join page44032 s44544_45568
private def b43008_45568 : Book := .join 44032 b43008_44032 b44032_45568
private theorem s43008_45568 : Transfer r43008 r45568 b43008_45568 := transfer_join s43008_44032 s44032_45568
private def b40960_45568 : Book := .join 43008 b40960_43008 b43008_45568
private theorem s40960_45568 : Transfer r40960 r45568 b40960_45568 := transfer_join s40960_43008 s43008_45568
private def b36864_45568 : Book := .join 40960 b36864_40960 b40960_45568
private theorem s36864_45568 : Transfer r36864 r45568 b36864_45568 := transfer_join s36864_40960 s40960_45568
private def b28160_45568 : Book := .join 36864 b28160_36864 b36864_45568
private theorem s28160_45568 : Transfer r28160 r45568 b28160_45568 := transfer_join s28160_36864 s36864_45568
private theorem page45568 : Transfer r45568 r46080 (.leaf r45568) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page46080 : Transfer r46080 r46592 (.leaf r46080) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b45568_46592 : Book := .join 46080 (.leaf r45568) (.leaf r46080)
private theorem s45568_46592 : Transfer r45568 r46592 b45568_46592 := transfer_join page45568 page46080
private theorem page46592 : Transfer r46592 r47104 (.leaf r46592) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page47104 : Transfer r47104 r47616 (.leaf r47104) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b46592_47616 : Book := .join 47104 (.leaf r46592) (.leaf r47104)
private theorem s46592_47616 : Transfer r46592 r47616 b46592_47616 := transfer_join page46592 page47104
private def b45568_47616 : Book := .join 46592 b45568_46592 b46592_47616
private theorem s45568_47616 : Transfer r45568 r47616 b45568_47616 := transfer_join s45568_46592 s46592_47616
private theorem page47616 : Transfer r47616 r48128 (.leaf r47616) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page48128 : Transfer r48128 r48640 (.leaf r48128) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b47616_48640 : Book := .join 48128 (.leaf r47616) (.leaf r48128)
private theorem s47616_48640 : Transfer r47616 r48640 b47616_48640 := transfer_join page47616 page48128
private theorem page48640 : Transfer r48640 r49152 (.leaf r48640) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page49152 : Transfer r49152 r49664 (.leaf r49152) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b48640_49664 : Book := .join 49152 (.leaf r48640) (.leaf r49152)
private theorem s48640_49664 : Transfer r48640 r49664 b48640_49664 := transfer_join page48640 page49152
private def b47616_49664 : Book := .join 48640 b47616_48640 b48640_49664
private theorem s47616_49664 : Transfer r47616 r49664 b47616_49664 := transfer_join s47616_48640 s48640_49664
private def b45568_49664 : Book := .join 47616 b45568_47616 b47616_49664
private theorem s45568_49664 : Transfer r45568 r49664 b45568_49664 := transfer_join s45568_47616 s47616_49664
private theorem page49664 : Transfer r49664 r50176 (.leaf r49664) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page50176 : Transfer r50176 r50688 (.leaf r50176) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b49664_50688 : Book := .join 50176 (.leaf r49664) (.leaf r50176)
private theorem s49664_50688 : Transfer r49664 r50688 b49664_50688 := transfer_join page49664 page50176
private theorem page50688 : Transfer r50688 r51200 (.leaf r50688) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page51200 : Transfer r51200 r51712 (.leaf r51200) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b50688_51712 : Book := .join 51200 (.leaf r50688) (.leaf r51200)
private theorem s50688_51712 : Transfer r50688 r51712 b50688_51712 := transfer_join page50688 page51200
private def b49664_51712 : Book := .join 50688 b49664_50688 b50688_51712
private theorem s49664_51712 : Transfer r49664 r51712 b49664_51712 := transfer_join s49664_50688 s50688_51712
private theorem page51712 : Transfer r51712 r52224 (.leaf r51712) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page52224 : Transfer r52224 r52736 (.leaf r52224) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b51712_52736 : Book := .join 52224 (.leaf r51712) (.leaf r52224)
private theorem s51712_52736 : Transfer r51712 r52736 b51712_52736 := transfer_join page51712 page52224
private theorem page52736 : Transfer r52736 r53248 (.leaf r52736) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page53248 : Transfer r53248 r53760 (.leaf r53248) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page53760 : Transfer r53760 r54272 (.leaf r53760) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b53248_54272 : Book := .join 53760 (.leaf r53248) (.leaf r53760)
private theorem s53248_54272 : Transfer r53248 r54272 b53248_54272 := transfer_join page53248 page53760
private def b52736_54272 : Book := .join 53248 (.leaf r52736) b53248_54272
private theorem s52736_54272 : Transfer r52736 r54272 b52736_54272 := transfer_join page52736 s53248_54272
private def b51712_54272 : Book := .join 52736 b51712_52736 b52736_54272
private theorem s51712_54272 : Transfer r51712 r54272 b51712_54272 := transfer_join s51712_52736 s52736_54272
private def b49664_54272 : Book := .join 51712 b49664_51712 b51712_54272
private theorem s49664_54272 : Transfer r49664 r54272 b49664_54272 := transfer_join s49664_51712 s51712_54272
private def b45568_54272 : Book := .join 49664 b45568_49664 b49664_54272
private theorem s45568_54272 : Transfer r45568 r54272 b45568_54272 := transfer_join s45568_49664 s49664_54272
private theorem page54272 : Transfer r54272 r54784 (.leaf r54272) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page54784 : Transfer r54784 r55296 (.leaf r54784) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b54272_55296 : Book := .join 54784 (.leaf r54272) (.leaf r54784)
private theorem s54272_55296 : Transfer r54272 r55296 b54272_55296 := transfer_join page54272 page54784
private theorem page55296 : Transfer r55296 r55808 (.leaf r55296) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page55808 : Transfer r55808 r56320 (.leaf r55808) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b55296_56320 : Book := .join 55808 (.leaf r55296) (.leaf r55808)
private theorem s55296_56320 : Transfer r55296 r56320 b55296_56320 := transfer_join page55296 page55808
private def b54272_56320 : Book := .join 55296 b54272_55296 b55296_56320
private theorem s54272_56320 : Transfer r54272 r56320 b54272_56320 := transfer_join s54272_55296 s55296_56320
private theorem page56320 : Transfer r56320 r56832 (.leaf r56320) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page56832 : Transfer r56832 r57344 (.leaf r56832) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b56320_57344 : Book := .join 56832 (.leaf r56320) (.leaf r56832)
private theorem s56320_57344 : Transfer r56320 r57344 b56320_57344 := transfer_join page56320 page56832
private theorem page57344 : Transfer r57344 r57856 (.leaf r57344) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page57856 : Transfer r57856 r58368 (.leaf r57856) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b57344_58368 : Book := .join 57856 (.leaf r57344) (.leaf r57856)
private theorem s57344_58368 : Transfer r57344 r58368 b57344_58368 := transfer_join page57344 page57856
private def b56320_58368 : Book := .join 57344 b56320_57344 b57344_58368
private theorem s56320_58368 : Transfer r56320 r58368 b56320_58368 := transfer_join s56320_57344 s57344_58368
private def b54272_58368 : Book := .join 56320 b54272_56320 b56320_58368
private theorem s54272_58368 : Transfer r54272 r58368 b54272_58368 := transfer_join s54272_56320 s56320_58368
private theorem page58368 : Transfer r58368 r58880 (.leaf r58368) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page58880 : Transfer r58880 r59392 (.leaf r58880) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b58368_59392 : Book := .join 58880 (.leaf r58368) (.leaf r58880)
private theorem s58368_59392 : Transfer r58368 r59392 b58368_59392 := transfer_join page58368 page58880
private theorem page59392 : Transfer r59392 r59904 (.leaf r59392) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page59904 : Transfer r59904 r60416 (.leaf r59904) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b59392_60416 : Book := .join 59904 (.leaf r59392) (.leaf r59904)
private theorem s59392_60416 : Transfer r59392 r60416 b59392_60416 := transfer_join page59392 page59904
private def b58368_60416 : Book := .join 59392 b58368_59392 b59392_60416
private theorem s58368_60416 : Transfer r58368 r60416 b58368_60416 := transfer_join s58368_59392 s59392_60416
private theorem page60416 : Transfer r60416 r60928 (.leaf r60416) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page60928 : Transfer r60928 r61440 (.leaf r60928) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b60416_61440 : Book := .join 60928 (.leaf r60416) (.leaf r60928)
private theorem s60416_61440 : Transfer r60416 r61440 b60416_61440 := transfer_join page60416 page60928
private theorem page61440 : Transfer r61440 r61952 (.leaf r61440) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page61952 : Transfer r61952 r62464 (.leaf r61952) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page62464 : Transfer r62464 r62976 (.leaf r62464) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b61952_62976 : Book := .join 62464 (.leaf r61952) (.leaf r62464)
private theorem s61952_62976 : Transfer r61952 r62976 b61952_62976 := transfer_join page61952 page62464
private def b61440_62976 : Book := .join 61952 (.leaf r61440) b61952_62976
private theorem s61440_62976 : Transfer r61440 r62976 b61440_62976 := transfer_join page61440 s61952_62976
private def b60416_62976 : Book := .join 61440 b60416_61440 b61440_62976
private theorem s60416_62976 : Transfer r60416 r62976 b60416_62976 := transfer_join s60416_61440 s61440_62976
private def b58368_62976 : Book := .join 60416 b58368_60416 b60416_62976
private theorem s58368_62976 : Transfer r58368 r62976 b58368_62976 := transfer_join s58368_60416 s60416_62976
private def b54272_62976 : Book := .join 58368 b54272_58368 b58368_62976
private theorem s54272_62976 : Transfer r54272 r62976 b54272_62976 := transfer_join s54272_58368 s58368_62976
private def b45568_62976 : Book := .join 54272 b45568_54272 b54272_62976
private theorem s45568_62976 : Transfer r45568 r62976 b45568_62976 := transfer_join s45568_54272 s54272_62976
private def b28160_62976 : Book := .join 45568 b28160_45568 b45568_62976
private theorem s28160_62976 : Transfer r28160 r62976 b28160_62976 := transfer_join s28160_45568 s45568_62976
private theorem page62976 : Transfer r62976 r63488 (.leaf r62976) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page63488 : Transfer r63488 r64000 (.leaf r63488) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b62976_64000 : Book := .join 63488 (.leaf r62976) (.leaf r63488)
private theorem s62976_64000 : Transfer r62976 r64000 b62976_64000 := transfer_join page62976 page63488
private theorem page64000 : Transfer r64000 r64512 (.leaf r64000) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page64512 : Transfer r64512 r65024 (.leaf r64512) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b64000_65024 : Book := .join 64512 (.leaf r64000) (.leaf r64512)
private theorem s64000_65024 : Transfer r64000 r65024 b64000_65024 := transfer_join page64000 page64512
private def b62976_65024 : Book := .join 64000 b62976_64000 b64000_65024
private theorem s62976_65024 : Transfer r62976 r65024 b62976_65024 := transfer_join s62976_64000 s64000_65024
private theorem page65024 : Transfer r65024 r65536 (.leaf r65024) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page65536 : Transfer r65536 r66048 (.leaf r65536) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b65024_66048 : Book := .join 65536 (.leaf r65024) (.leaf r65536)
private theorem s65024_66048 : Transfer r65024 r66048 b65024_66048 := transfer_join page65024 page65536
private theorem page66048 : Transfer r66048 r66560 (.leaf r66048) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page66560 : Transfer r66560 r67072 (.leaf r66560) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b66048_67072 : Book := .join 66560 (.leaf r66048) (.leaf r66560)
private theorem s66048_67072 : Transfer r66048 r67072 b66048_67072 := transfer_join page66048 page66560
private def b65024_67072 : Book := .join 66048 b65024_66048 b66048_67072
private theorem s65024_67072 : Transfer r65024 r67072 b65024_67072 := transfer_join s65024_66048 s66048_67072
private def b62976_67072 : Book := .join 65024 b62976_65024 b65024_67072
private theorem s62976_67072 : Transfer r62976 r67072 b62976_67072 := transfer_join s62976_65024 s65024_67072
private theorem page67072 : Transfer r67072 r67584 (.leaf r67072) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page67584 : Transfer r67584 r68096 (.leaf r67584) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b67072_68096 : Book := .join 67584 (.leaf r67072) (.leaf r67584)
private theorem s67072_68096 : Transfer r67072 r68096 b67072_68096 := transfer_join page67072 page67584
private theorem page68096 : Transfer r68096 r68608 (.leaf r68096) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page68608 : Transfer r68608 r69120 (.leaf r68608) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b68096_69120 : Book := .join 68608 (.leaf r68096) (.leaf r68608)
private theorem s68096_69120 : Transfer r68096 r69120 b68096_69120 := transfer_join page68096 page68608
private def b67072_69120 : Book := .join 68096 b67072_68096 b68096_69120
private theorem s67072_69120 : Transfer r67072 r69120 b67072_69120 := transfer_join s67072_68096 s68096_69120
private theorem page69120 : Transfer r69120 r69632 (.leaf r69120) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page69632 : Transfer r69632 r70144 (.leaf r69632) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b69120_70144 : Book := .join 69632 (.leaf r69120) (.leaf r69632)
private theorem s69120_70144 : Transfer r69120 r70144 b69120_70144 := transfer_join page69120 page69632
private theorem page70144 : Transfer r70144 r70656 (.leaf r70144) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page70656 : Transfer r70656 r71168 (.leaf r70656) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page71168 : Transfer r71168 r71680 (.leaf r71168) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b70656_71680 : Book := .join 71168 (.leaf r70656) (.leaf r71168)
private theorem s70656_71680 : Transfer r70656 r71680 b70656_71680 := transfer_join page70656 page71168
private def b70144_71680 : Book := .join 70656 (.leaf r70144) b70656_71680
private theorem s70144_71680 : Transfer r70144 r71680 b70144_71680 := transfer_join page70144 s70656_71680
private def b69120_71680 : Book := .join 70144 b69120_70144 b70144_71680
private theorem s69120_71680 : Transfer r69120 r71680 b69120_71680 := transfer_join s69120_70144 s70144_71680
private def b67072_71680 : Book := .join 69120 b67072_69120 b69120_71680
private theorem s67072_71680 : Transfer r67072 r71680 b67072_71680 := transfer_join s67072_69120 s69120_71680
private def b62976_71680 : Book := .join 67072 b62976_67072 b67072_71680
private theorem s62976_71680 : Transfer r62976 r71680 b62976_71680 := transfer_join s62976_67072 s67072_71680
private theorem page71680 : Transfer r71680 r72192 (.leaf r71680) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page72192 : Transfer r72192 r72704 (.leaf r72192) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b71680_72704 : Book := .join 72192 (.leaf r71680) (.leaf r72192)
private theorem s71680_72704 : Transfer r71680 r72704 b71680_72704 := transfer_join page71680 page72192
private theorem page72704 : Transfer r72704 r73216 (.leaf r72704) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page73216 : Transfer r73216 r73728 (.leaf r73216) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b72704_73728 : Book := .join 73216 (.leaf r72704) (.leaf r73216)
private theorem s72704_73728 : Transfer r72704 r73728 b72704_73728 := transfer_join page72704 page73216
private def b71680_73728 : Book := .join 72704 b71680_72704 b72704_73728
private theorem s71680_73728 : Transfer r71680 r73728 b71680_73728 := transfer_join s71680_72704 s72704_73728
private theorem page73728 : Transfer r73728 r74240 (.leaf r73728) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page74240 : Transfer r74240 r74752 (.leaf r74240) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b73728_74752 : Book := .join 74240 (.leaf r73728) (.leaf r74240)
private theorem s73728_74752 : Transfer r73728 r74752 b73728_74752 := transfer_join page73728 page74240
private theorem page74752 : Transfer r74752 r75264 (.leaf r74752) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page75264 : Transfer r75264 r75776 (.leaf r75264) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b74752_75776 : Book := .join 75264 (.leaf r74752) (.leaf r75264)
private theorem s74752_75776 : Transfer r74752 r75776 b74752_75776 := transfer_join page74752 page75264
private def b73728_75776 : Book := .join 74752 b73728_74752 b74752_75776
private theorem s73728_75776 : Transfer r73728 r75776 b73728_75776 := transfer_join s73728_74752 s74752_75776
private def b71680_75776 : Book := .join 73728 b71680_73728 b73728_75776
private theorem s71680_75776 : Transfer r71680 r75776 b71680_75776 := transfer_join s71680_73728 s73728_75776
private theorem page75776 : Transfer r75776 r76288 (.leaf r75776) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page76288 : Transfer r76288 r76800 (.leaf r76288) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b75776_76800 : Book := .join 76288 (.leaf r75776) (.leaf r76288)
private theorem s75776_76800 : Transfer r75776 r76800 b75776_76800 := transfer_join page75776 page76288
private theorem page76800 : Transfer r76800 r77312 (.leaf r76800) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page77312 : Transfer r77312 r77824 (.leaf r77312) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b76800_77824 : Book := .join 77312 (.leaf r76800) (.leaf r77312)
private theorem s76800_77824 : Transfer r76800 r77824 b76800_77824 := transfer_join page76800 page77312
private def b75776_77824 : Book := .join 76800 b75776_76800 b76800_77824
private theorem s75776_77824 : Transfer r75776 r77824 b75776_77824 := transfer_join s75776_76800 s76800_77824
private theorem page77824 : Transfer r77824 r78336 (.leaf r77824) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page78336 : Transfer r78336 r78848 (.leaf r78336) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b77824_78848 : Book := .join 78336 (.leaf r77824) (.leaf r78336)
private theorem s77824_78848 : Transfer r77824 r78848 b77824_78848 := transfer_join page77824 page78336
private theorem page78848 : Transfer r78848 r79360 (.leaf r78848) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page79360 : Transfer r79360 r79872 (.leaf r79360) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page79872 : Transfer r79872 r80384 (.leaf r79872) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b79360_80384 : Book := .join 79872 (.leaf r79360) (.leaf r79872)
private theorem s79360_80384 : Transfer r79360 r80384 b79360_80384 := transfer_join page79360 page79872
private def b78848_80384 : Book := .join 79360 (.leaf r78848) b79360_80384
private theorem s78848_80384 : Transfer r78848 r80384 b78848_80384 := transfer_join page78848 s79360_80384
private def b77824_80384 : Book := .join 78848 b77824_78848 b78848_80384
private theorem s77824_80384 : Transfer r77824 r80384 b77824_80384 := transfer_join s77824_78848 s78848_80384
private def b75776_80384 : Book := .join 77824 b75776_77824 b77824_80384
private theorem s75776_80384 : Transfer r75776 r80384 b75776_80384 := transfer_join s75776_77824 s77824_80384
private def b71680_80384 : Book := .join 75776 b71680_75776 b75776_80384
private theorem s71680_80384 : Transfer r71680 r80384 b71680_80384 := transfer_join s71680_75776 s75776_80384
private def b62976_80384 : Book := .join 71680 b62976_71680 b71680_80384
private theorem s62976_80384 : Transfer r62976 r80384 b62976_80384 := transfer_join s62976_71680 s71680_80384
private theorem page80384 : Transfer r80384 r80896 (.leaf r80384) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page80896 : Transfer r80896 r81408 (.leaf r80896) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b80384_81408 : Book := .join 80896 (.leaf r80384) (.leaf r80896)
private theorem s80384_81408 : Transfer r80384 r81408 b80384_81408 := transfer_join page80384 page80896
private theorem page81408 : Transfer r81408 r81920 (.leaf r81408) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page81920 : Transfer r81920 r82432 (.leaf r81920) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b81408_82432 : Book := .join 81920 (.leaf r81408) (.leaf r81920)
private theorem s81408_82432 : Transfer r81408 r82432 b81408_82432 := transfer_join page81408 page81920
private def b80384_82432 : Book := .join 81408 b80384_81408 b81408_82432
private theorem s80384_82432 : Transfer r80384 r82432 b80384_82432 := transfer_join s80384_81408 s81408_82432
private theorem page82432 : Transfer r82432 r82944 (.leaf r82432) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page82944 : Transfer r82944 r83456 (.leaf r82944) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b82432_83456 : Book := .join 82944 (.leaf r82432) (.leaf r82944)
private theorem s82432_83456 : Transfer r82432 r83456 b82432_83456 := transfer_join page82432 page82944
private theorem page83456 : Transfer r83456 r83968 (.leaf r83456) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page83968 : Transfer r83968 r84480 (.leaf r83968) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b83456_84480 : Book := .join 83968 (.leaf r83456) (.leaf r83968)
private theorem s83456_84480 : Transfer r83456 r84480 b83456_84480 := transfer_join page83456 page83968
private def b82432_84480 : Book := .join 83456 b82432_83456 b83456_84480
private theorem s82432_84480 : Transfer r82432 r84480 b82432_84480 := transfer_join s82432_83456 s83456_84480
private def b80384_84480 : Book := .join 82432 b80384_82432 b82432_84480
private theorem s80384_84480 : Transfer r80384 r84480 b80384_84480 := transfer_join s80384_82432 s82432_84480
private theorem page84480 : Transfer r84480 r84992 (.leaf r84480) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page84992 : Transfer r84992 r85504 (.leaf r84992) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b84480_85504 : Book := .join 84992 (.leaf r84480) (.leaf r84992)
private theorem s84480_85504 : Transfer r84480 r85504 b84480_85504 := transfer_join page84480 page84992
private theorem page85504 : Transfer r85504 r86016 (.leaf r85504) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page86016 : Transfer r86016 r86528 (.leaf r86016) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b85504_86528 : Book := .join 86016 (.leaf r85504) (.leaf r86016)
private theorem s85504_86528 : Transfer r85504 r86528 b85504_86528 := transfer_join page85504 page86016
private def b84480_86528 : Book := .join 85504 b84480_85504 b85504_86528
private theorem s84480_86528 : Transfer r84480 r86528 b84480_86528 := transfer_join s84480_85504 s85504_86528
private theorem page86528 : Transfer r86528 r87040 (.leaf r86528) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page87040 : Transfer r87040 r87552 (.leaf r87040) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b86528_87552 : Book := .join 87040 (.leaf r86528) (.leaf r87040)
private theorem s86528_87552 : Transfer r86528 r87552 b86528_87552 := transfer_join page86528 page87040
private theorem page87552 : Transfer r87552 r88064 (.leaf r87552) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page88064 : Transfer r88064 r88576 (.leaf r88064) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page88576 : Transfer r88576 r89088 (.leaf r88576) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b88064_89088 : Book := .join 88576 (.leaf r88064) (.leaf r88576)
private theorem s88064_89088 : Transfer r88064 r89088 b88064_89088 := transfer_join page88064 page88576
private def b87552_89088 : Book := .join 88064 (.leaf r87552) b88064_89088
private theorem s87552_89088 : Transfer r87552 r89088 b87552_89088 := transfer_join page87552 s88064_89088
private def b86528_89088 : Book := .join 87552 b86528_87552 b87552_89088
private theorem s86528_89088 : Transfer r86528 r89088 b86528_89088 := transfer_join s86528_87552 s87552_89088
private def b84480_89088 : Book := .join 86528 b84480_86528 b86528_89088
private theorem s84480_89088 : Transfer r84480 r89088 b84480_89088 := transfer_join s84480_86528 s86528_89088
private def b80384_89088 : Book := .join 84480 b80384_84480 b84480_89088
private theorem s80384_89088 : Transfer r80384 r89088 b80384_89088 := transfer_join s80384_84480 s84480_89088
private theorem page89088 : Transfer r89088 r89600 (.leaf r89088) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page89600 : Transfer r89600 r90112 (.leaf r89600) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b89088_90112 : Book := .join 89600 (.leaf r89088) (.leaf r89600)
private theorem s89088_90112 : Transfer r89088 r90112 b89088_90112 := transfer_join page89088 page89600
private theorem page90112 : Transfer r90112 r90624 (.leaf r90112) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page90624 : Transfer r90624 r91136 (.leaf r90624) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b90112_91136 : Book := .join 90624 (.leaf r90112) (.leaf r90624)
private theorem s90112_91136 : Transfer r90112 r91136 b90112_91136 := transfer_join page90112 page90624
private def b89088_91136 : Book := .join 90112 b89088_90112 b90112_91136
private theorem s89088_91136 : Transfer r89088 r91136 b89088_91136 := transfer_join s89088_90112 s90112_91136
private theorem page91136 : Transfer r91136 r91648 (.leaf r91136) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page91648 : Transfer r91648 r92160 (.leaf r91648) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b91136_92160 : Book := .join 91648 (.leaf r91136) (.leaf r91648)
private theorem s91136_92160 : Transfer r91136 r92160 b91136_92160 := transfer_join page91136 page91648
private theorem page92160 : Transfer r92160 r92672 (.leaf r92160) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page92672 : Transfer r92672 r93184 (.leaf r92672) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page93184 : Transfer r93184 r93696 (.leaf r93184) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b92672_93696 : Book := .join 93184 (.leaf r92672) (.leaf r93184)
private theorem s92672_93696 : Transfer r92672 r93696 b92672_93696 := transfer_join page92672 page93184
private def b92160_93696 : Book := .join 92672 (.leaf r92160) b92672_93696
private theorem s92160_93696 : Transfer r92160 r93696 b92160_93696 := transfer_join page92160 s92672_93696
private def b91136_93696 : Book := .join 92160 b91136_92160 b92160_93696
private theorem s91136_93696 : Transfer r91136 r93696 b91136_93696 := transfer_join s91136_92160 s92160_93696
private def b89088_93696 : Book := .join 91136 b89088_91136 b91136_93696
private theorem s89088_93696 : Transfer r89088 r93696 b89088_93696 := transfer_join s89088_91136 s91136_93696
private theorem page93696 : Transfer r93696 r94208 (.leaf r93696) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page94208 : Transfer r94208 r94720 (.leaf r94208) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b93696_94720 : Book := .join 94208 (.leaf r93696) (.leaf r94208)
private theorem s93696_94720 : Transfer r93696 r94720 b93696_94720 := transfer_join page93696 page94208
private theorem page94720 : Transfer r94720 r95232 (.leaf r94720) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page95232 : Transfer r95232 r95744 (.leaf r95232) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b94720_95744 : Book := .join 95232 (.leaf r94720) (.leaf r95232)
private theorem s94720_95744 : Transfer r94720 r95744 b94720_95744 := transfer_join page94720 page95232
private def b93696_95744 : Book := .join 94720 b93696_94720 b94720_95744
private theorem s93696_95744 : Transfer r93696 r95744 b93696_95744 := transfer_join s93696_94720 s94720_95744
private theorem page95744 : Transfer r95744 r96256 (.leaf r95744) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page96256 : Transfer r96256 r96768 (.leaf r96256) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b95744_96768 : Book := .join 96256 (.leaf r95744) (.leaf r96256)
private theorem s95744_96768 : Transfer r95744 r96768 b95744_96768 := transfer_join page95744 page96256
private theorem page96768 : Transfer r96768 r97280 (.leaf r96768) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page97280 : Transfer r97280 r97792 (.leaf r97280) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem page97792 : Transfer r97792 r98304 (.leaf r97792) :=
  transfer_page 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def b97280_98304 : Book := .join 97792 (.leaf r97280) (.leaf r97792)
private theorem s97280_98304 : Transfer r97280 r98304 b97280_98304 := transfer_join page97280 page97792
private def b96768_98304 : Book := .join 97280 (.leaf r96768) b97280_98304
private theorem s96768_98304 : Transfer r96768 r98304 b96768_98304 := transfer_join page96768 s97280_98304
private def b95744_98304 : Book := .join 96768 b95744_96768 b96768_98304
private theorem s95744_98304 : Transfer r95744 r98304 b95744_98304 := transfer_join s95744_96768 s96768_98304
private def b93696_98304 : Book := .join 95744 b93696_95744 b95744_98304
private theorem s93696_98304 : Transfer r93696 r98304 b93696_98304 := transfer_join s93696_95744 s95744_98304
private def b89088_98304 : Book := .join 93696 b89088_93696 b93696_98304
private theorem s89088_98304 : Transfer r89088 r98304 b89088_98304 := transfer_join s89088_93696 s93696_98304
private def b80384_98304 : Book := .join 89088 b80384_89088 b89088_98304
private theorem s80384_98304 : Transfer r80384 r98304 b80384_98304 := transfer_join s80384_89088 s89088_98304
private def b62976_98304 : Book := .join 80384 b62976_80384 b80384_98304
private theorem s62976_98304 : Transfer r62976 r98304 b62976_98304 := transfer_join s62976_80384 s80384_98304
private def b28160_98304 : Book := .join 62976 b28160_62976 b62976_98304
private theorem s28160_98304 : Transfer r28160 r98304 b28160_98304 := transfer_join s28160_62976 s62976_98304
private def b9312_98304 : Book := .join 28160 b9312_28160 b28160_98304
private theorem s9312_98304 : Transfer r9312 r98304 b9312_98304 := transfer_join s9312_28160 s28160_98304
private def b0_98304 : Book := .join 9312 b0_9312 b9312_98304
private theorem s0_98304 : Transfer r0 r98304 b0_98304 := transfer_join s0_9312 s9312_98304

def endpoints : Book := .join 98304 b0_98304 (.leaf r98304)
theorem endpoints_valid : endpoints.Valid := by
  obtain ⟨hV,hU⟩ := s0_98304 first
  have ha := last rfl hV
  exact join_valid _ (hU ha).2 (leaf_valid ⟨hV,ha⟩)
end FreeOrder.FullInfo.Sparse
