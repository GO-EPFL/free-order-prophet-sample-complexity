import FreeOrder.FullInfo.PackedAssemble

/-! Materialized lookup pages. Each page is certified once. Later
queries only check extraction, copying and permutation of its words. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.Large
namespace Source
variable {f : Sample → B} {s u v : Source} {n m k : Nat}

def append (s : Source) (n : Nat) (v : Source) :=
  Source.mk (joinWord n s.keys v.keys) (joinWord n s.lo v.lo) (joinWord n s.hi v.hi)

theorem Valid.append (hs : s.Valid n f) (hu : u.Valid m f) :
    (s.append n u).Valid (n+m) f := by
  constructor
  · intro i hi
    by_cases h : i < n
    · simp only [Source.append,joinWord_left h,signed]; exact hs.1 i h
    · simp only [Source.append,joinWord_right (Nat.le_of_not_lt h),signed]; exact hu.1 _ (by omega)
  · intro i hi
    by_cases h : i < n
    · simp only [Source.append,joinWord_left h,signed]; exact hs.2 i h
    · simp only [Source.append,joinWord_right (Nat.le_of_not_lt h),signed]; exact hu.2 _ (by omega)

def drop (s : Source) (k : Nat) :=
  Source.mk (s.keys >>> (128*k)) (s.lo >>> (128*k)) (s.hi >>> (128*k))

theorem Valid.take (hs : s.Valid n f) (h : m ≤ n) : s.Valid m f :=
  ⟨fun i hi => hs.1 i (Nat.lt_of_lt_of_le hi h),fun i hi => hs.2 i (Nat.lt_of_lt_of_le hi h)⟩

theorem Valid.drop (hs : s.Valid n f) (h : k + m ≤ n) : (s.drop k).Valid m f := by
  constructor
  · intro i hi
    simp only [Source.drop,signed,lane_right]
    exact hs.1 (i+k) (by omega)
  · intro i hi
    simp only [Source.drop,signed,lane_right]
    exact hs.2 (i+k) (by omega)

def eqWords (n : Nat) (s u : Source) :=
  wordEqual n s.keys u.keys && wordEqual n s.lo u.lo && wordEqual n s.hi u.hi

theorem Valid.rewrite (hs : s.Valid n f) (h : eqWords n s u = true) : u.Valid n f := by
  obtain ⟨⟨hk,hl⟩,hu⟩ := (by simpa only [eqWords,Bool.and_eq_true] using h :
    (wordEqual n s.keys u.keys = true ∧ wordEqual n s.lo u.lo = true) ∧
       wordEqual n s.hi u.hi = true)
  have hkey (i : Nat) (hi : i < n) : lane s.keys i = lane u.keys i := by
    have he := wordEqual_sound hk hi
    unfold signed at he
    omega
  constructor
  · intro i hi
    rw [← hkey i hi,← wordEqual_sound hl hi]
    exact hs.1 i hi
  · intro i hi
    rw [← hkey i hi,← wordEqual_sound hu hi]
    exact hs.2 i hi

def copyFrom (n : Nat) (s v : Source) (flags : Nat) (stages : List Stage) :=
  inheritOK n flags && stages.all (Stage.ok n) &&
    copy n flags v.keys (shuffle stages s.keys) &&
    copy n flags v.lo (shuffle stages s.lo) &&
    copy n flags v.hi (shuffle stages s.hi)

theorem Valid.copyFrom (hs : s.Valid n f) {flags : Nat} {stages : List Stage}
    (h : Source.copyFrom n s v flags stages = true) : v.Valid n f := by
  simp only [Source.copyFrom,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,hk⟩,hl⟩,hu⟩ := h
  exact ⟨copies h₁ hk hl (P:=fun i x => (f (row make i)).lo = (x:Int)-offset)
    (transport h₂ (fun i x => (f (row make i)).lo = (x:Int)-offset) hs.1),copies h₁ hk hu (P:=fun i x => (f (row make i)).hi = (x:Int)-offset)
    (transport h₂ (fun i x => (f (row make i)).hi = (x:Int)-offset) hs.2)⟩

def permute (s : Source) (stages : List Stage) :=
  Source.mk (shuffle stages s.keys) (shuffle stages s.lo) (shuffle stages s.hi)

theorem Valid.permute (hs : s.Valid n f) {stages : List Stage} (h : stages.all (Stage.ok n) = true) :
    (s.permute stages).Valid n f :=
  ⟨transport h (fun i x => (f (row make i)).lo = (x:Int)-offset) hs.1,
   transport h (fun i x => (f (row make i)).hi = (x:Int)-offset) hs.2⟩
end Source

structure Page where
  key : Nat
  v₀ : Nat
  v₁ : Nat
  u₀ : Nat
  u₁ : Nat
def Page.discount (p : Page) := Source.mk p.key p.v₀ p.v₁
def Page.price (p : Page) := Source.mk p.key p.u₀ p.u₁
def Page.Valid (p : Page) (n : Nat) :=
  p.discount.Valid n Sample.v ∧ p.price.Valid n Sample.U

def Page.check (p : Page) (start n lo hi a b : Nat) : Bool :=
  match extract start n with
  | none => false
  | some d => discountOK d n lo hi a b && bounded n 60 d.lower && bounded n 60 d.upper &&
    Source.eqWords n (Source.discount n d lo hi) p.discount &&
    Source.eqWords n (Source.price n d) p.price

theorem Page.sound {p : Page} {start n lo hi a b : Nat}
    (h : p.check start n lo hi a b = true) : p.Valid n := by
  unfold check at h
  split at h
  · contradiction
  · rename_i d hd
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hv,hl⟩,hu⟩,hv'⟩,hu'⟩ := h
    have he := extract_sound hd
    exact ⟨(Source.discount_valid he hv).rewrite hv',(Source.price_valid he hl hu).rewrite hu'⟩
end FreeOrder.FullInfo.Packed
