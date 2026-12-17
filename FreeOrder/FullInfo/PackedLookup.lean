import FreeOrder.FullInfo.PackedGather
/-! In a packed inverse lookup, reordering the keys and the data by
the same switches preserves every functional relation between them. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.Large

structure Pull where
  insert : Nat
  toSorted : List Stage
  toTarget : List Stage
  keys : Nat
  data : Nat

def Pull.valid (n : Nat) (p : Pull) := inheritOK n p.insert &&
  p.toSorted.all (Stage.ok n) && p.toTarget.all (Stage.ok n)

def Pull.read (n : Nat) (p : Pull) (srcKeys srcData dstKeys dstData : Nat) : Bool :=
  p.valid n && copy n p.insert p.keys (shuffle p.toSorted srcKeys) &&
  copy n p.insert p.data (shuffle p.toSorted srcData) &&
  (shuffle p.toTarget p.keys == dstKeys) && (shuffle p.toTarget p.data == dstData)

theorem Pull.sound {n a b x y : Nat} {p : Pull} (h : p.read n a b x y = true)
    {P : Nat → Nat → Prop} (hp : ∀ i < n, P (lane a i) (lane b i)) :
    ∀ i < n, P (lane x i) (lane y i) := by
  simp only [read,valid,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hm,hs⟩,ht⟩,ha⟩,hb⟩,rfl⟩,rfl⟩ := h
  exact transport ht P (copies hm ha hb (transport hs P hp))

def Encodes (n keys values : Nat) (f : Nat → Int) :=
  ∀ i < n, f (lane keys i) = signed values i

theorem Pull.lookup {n a b x y : Nat} {p : Pull} (h : p.read n a b x y = true)
    {f : Nat → Int} (hp : Encodes n a b f) : Encodes n x y f :=
  p.sound h (P:=fun i v => f i = (v:Int)-offset) hp

theorem Pull.table {n a b x y : Nat} {p : Pull} (h : p.read n a b x y = true)
    {f : Sample → Int} (hp : Encodes n a b (fun j => f (row make j))) :
    ∀ i < n, f (Oracle.table (lane x i)) = signed y i := by
  rw [Oracle.exactTable]
  exact p.lookup h hp

theorem Pull.interval {n a b c x y z : Nat} {p q : Pull}
    (h : p.read n a b x y = true) (h' : q.read n a c x z = true)
    {f : Sample → B} (hp : Encodes n a b (fun j => (f (row make j)).lo))
    (hq : Encodes n a c (fun j => (f (row make j)).hi)) :
    Interval.Represents n ⟨⟨y,true⟩,⟨z,true⟩⟩
      (fun i => f (Oracle.table (lane x i))) := by
  exact ⟨fun _ i hi => (p.table (f:=fun s => (f s).lo) h hp i hi).symm,
    fun _ i hi => (q.table (f:=fun s => (f s).hi) h' hq i hi).symm⟩

end FreeOrder.FullInfo.Packed
