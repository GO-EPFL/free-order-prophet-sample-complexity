import FreeOrder.FullInfo.PackedTree

/-! Rearrange solved lanes freely between levels. Concatenation truncates
the lower word at the displayed capacity, so its unused high digits cannot
affect any lane of the second batch. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.Large Oracle
variable {p : Panel} {j : Kind} {d n m : Nat} {b u v : Cubes}

def Cubes.mapWords (op : Nat → Nat) (u : Cubes) : Cubes :=
  let f := fun a : Number => Number.mk (op a.bits) true
  let g := fun q : Interval => Interval.mk (f q.l) (f q.u)
  ⟨g u.r,g u.a,g u.k,g u.b⟩

def Cubes.zipWords (op : Nat → Nat → Nat) (u v : Cubes) : Cubes :=
  let f := fun a b : Number => Number.mk (op a.bits b.bits) true
  let g := fun q r : Interval => Interval.mk (f q.l r.l) (f q.u r.u)
  ⟨g u.r v.r,g u.a v.a,g u.k v.k,g u.b v.b⟩

theorem Cubes.mapWords_get {op : Nat → Nat} {i k : Nat}
    (h : ∀ x, lane (op x) i = lane x k) : (u.mapWords op).get i = u.get k := by
  simp only [Cubes.mapWords,Cubes.get,Interval.get,Number.get,signed,h]

theorem Cubes.zipWords_get_left {op : Nat → Nat → Nat} {i k : Nat}
    (h : ∀ x y, lane (op x y) i = lane x k) : (u.zipWords op v).get i = u.get k := by
  simp only [Cubes.zipWords,Cubes.get,Interval.get,Number.get,signed,h]

theorem Cubes.zipWords_get_right {op : Nat → Nat → Nat} {i k : Nat}
    (h : ∀ x y, lane (op x y) i = lane y k) : (u.zipWords op v).get i = v.get k := by
  simp only [Cubes.zipWords,Cubes.get,Interval.get,Number.get,signed,h]

def joinWord (n x y : Nat) := (x % base^n) + (y <<< (128*n))
def Cubes.append (u : Cubes) (n : Nat) (v : Cubes) := u.zipWords (joinWord n) v

theorem joinWord_left {i : Nat} (hi : i < n) (x y : Nat) :
    lane (joinWord n x y) i = lane x i := by
  rw [joinWord,lane_add, lane_left_lo hi,Nat.add_zero]
  · rw [lane,lane,← Nat.mod_mul_right_div_self _ _ base,
      ← Nat.pow_succ,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow base hi),Nat.pow_succ,
      Nat.mod_mul_right_div_self]
  intro t ht
  rw [lane_left_lo (Nat.lt_of_le_of_lt ht hi),Nat.add_zero]
  exact lane_lt _ _

theorem joinWord_right {i : Nat} (hi : n ≤ i) (x y : Nat) :
    lane (joinWord n x y) i = lane y (i-n) := by
  have ht (a : Nat) (ha : n ≤ a) : lane (x % base^n) a = 0 :=
    lane_high (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos base_pos)) (Nat.pow_le_pow_right base_pos ha))
  rw [joinWord,lane_add,ht i hi,Nat.zero_add,lane_left hi]
  intro t _
  by_cases h : n ≤ t
  · rw [ht t h,Nat.zero_add];exact lane_lt _ _
  · rw [lane_left_lo (by omega : t < n),Nat.add_zero];exact lane_lt _ _

theorem Solved.append (hu : Solved p j d n u) (hv : Solved p j d m v) :
    Solved p j d (n+m) (u.append n v) := by
  intro i hi
  by_cases h : i < n
  · rw [Cubes.append,Cubes.zipWords_get_left (joinWord_left h)]
    exact hu i h
  rw [Cubes.append,Cubes.zipWords_get_right (joinWord_right (by omega : n ≤ i))]
  exact hv (i-n) (by omega)

def Cubes.drop (u : Cubes) (a : Nat) := u.mapWords (fun x => x >>> (128*a))
theorem Solved.slice {a : Nat} (h : Solved p j d n u) (hsize : a+m ≤ n) :
    Solved p j d m (u.drop a) := by
  intro i hi
  rw [Cubes.drop,Cubes.mapWords_get (fun x => lane_right x i a)]
  exact h (i+a) (by omega)

def Cubes.reorder (u : Cubes) (s : List Stage) := u.mapWords (shuffle s)
theorem Solved.reorder {s : List Stage} (h : Solved p j d n u) (hs : s.all (Stage.ok n) = true) :
    Solved p j d n (u.reorder s) := by
  intro i hi
  obtain ⟨k,hk,he⟩ := routed hs hi
  rw [Cubes.reorder,Cubes.mapWords_get he]
  exact h k hk

def wordEqual (n x y : Nat) := (x % base^n == y % base^n)
def intervalEqual (n : Nat) (x y : Interval) :=
  wordEqual n x.l.bits y.l.bits && wordEqual n x.u.bits y.u.bits
def Cubes.equal (u : Cubes) (n : Nat) (v : Cubes) :=
  intervalEqual n u.r v.r && intervalEqual n u.a v.a &&
  intervalEqual n u.k v.k && intervalEqual n u.b v.b

theorem wordEqual_sound {x y i : Nat} (h : wordEqual n x y = true) (hi : i < n) :
    signed x i = signed y i := by
  have hx := joinWord_left hi x 0
  have hy := joinWord_left hi y 0
  rw [signed,signed,← hx,← hy,joinWord,joinWord,beq_iff_eq.mp h]

theorem intervalEqual_sound {x y : Interval} {i : Nat} (h : intervalEqual n x y = true)
    (hi : i < n) : x.get i = y.get i := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
  exact (B.mk.injEq _ _ _ _).mpr ⟨wordEqual_sound hl hi,wordEqual_sound hu hi⟩

theorem Cubes.equal_sound {i : Nat} (h : u.equal n v = true) (hi : i < n) : u.get i = v.get i := by
  simp only [equal,Bool.and_eq_true] at h
  rw [Cubes.get,Cubes.get,intervalEqual_sound h.1.1.1 hi,intervalEqual_sound h.1.1.2 hi,
    intervalEqual_sound h.1.2 hi,intervalEqual_sound h.2 hi]

theorem Solved.replace (h : Solved p j d n u) (he : u.equal n v = true) : Solved p j d n v :=
  fun i hi => (Cubes.equal_sound he hi) ▸ h i hi

end FreeOrder.FullInfo.Packed
