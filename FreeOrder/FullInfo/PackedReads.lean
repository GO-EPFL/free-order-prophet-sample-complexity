import FreeOrder.FullInfo.PackedAssemble

/-! An interface for independently certified lookup vectors. Each
source is in the order of the consuming batch and may contain duplicate
indices. A comparison against the computed keys connects the two proofs. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

variable {n : Nat} {f : Sample → B} {w : Source} {x : Number} {g : Nat → Int}

def Source.asInterval (w : Source) := Interval.mk ⟨w.lo,true⟩ ⟨w.hi,true⟩
def Source.hit (w : Source) (n : Nat) (x : Number) :=
  keyOK n x && (w.keys == keysAt n x)
def Source.nextHit (w : Source) (n : Nat) (x : Number) :=
  keyOK n x && (w.keys == following n x)

theorem Source.Valid.read (hw : w.Valid n f) :
    Interval.Represents n w.asInterval (fun i => f (table (lane w.keys i))) := by
  rw [exactTable]
  exact ⟨fun _ i hi => (hw.1 i hi).symm,fun _ i hi => (hw.2 i hi).symm⟩

theorem Source.Valid.atIndex (hw : w.Valid n f) (hx : Number.Models n x g)
    (h : w.hit n x = true) :
    Interval.Represents n w.asInterval (fun i => f (table (index (g i)))) := by
  obtain ⟨hk,he⟩ := Bool.and_eq_true_iff.mp h
  refine hw.read.change ?_
  intro i hi
  rw [beq_iff_eq.mp he,(keysAt_sound hx hk i hi).1]

theorem Source.Valid.atNext (hw : w.Valid n f) (hx : Number.Models n x g)
    (h : w.nextHit n x = true) :
    Interval.Represents n w.asInterval (fun i => f (table (index (g i)+1))) := by
  obtain ⟨hk,he⟩ := Bool.and_eq_true_iff.mp h
  refine hw.read.change ?_
  intro i hi
  rw [beq_iff_eq.mp he,following_get hx hk i hi]

theorem Source.Valid.point (hw : w.Valid n Sample.v) (hx : Number.Models n x g)
    (h : w.hit n x = true) :
    Interval.Represents n (interpolate n x w.asInterval) (fun i => evalvPoint table (g i)) ∧
    Interval.Represents n (cdfAt n x w.asInterval) (fun i => evalFPoint table (g i)) := by
  have hv := hw.atIndex hx h
  have hp := keysAt_sound hx (Bool.and_eq_true_iff.mp h).1
  exact ⟨interpolate_sound hx hv (fun i hi => (hp i hi).2),
    cdfAt_sound hx hv (fun i hi => (hp i hi).2)⟩

structure Endpoints where
  l : Source
  u : Source

def Endpoints.Valid (q : Endpoints) (n : Nat) (f : Sample → B) := q.l.Valid n f ∧ q.u.Valid n f

def Endpoints.same (q : Endpoints) (n : Nat) (x : Interval) :=
  q.l.hit n x.l && q.u.hit n x.u

def Endpoints.across (q : Endpoints) (n : Nat) (x : Interval) :=
  q.l.hit n x.l && q.u.nextHit n x.u

def Endpoints.discount (q : Endpoints) (n : Nat) (x : Interval) :=
  discRange n x q.l.asInterval q.u.asInterval

def Endpoints.coord (q : Endpoints) (n : Nat) (x : Interval) :=
  coordRange n x q.l.asInterval q.u.asInterval

def Endpoints.rising (q : Endpoints) := Interval.mk q.l.asInterval.l q.u.asInterval.u
def Endpoints.falling (q : Endpoints) := Interval.mk q.u.asInterval.l q.l.asInterval.u

variable {q : Endpoints} {a : Interval} {b : Nat → B}

theorem Endpoints.Valid.same (hq : q.Valid n Sample.v) (ha : Interval.Represents n a b)
    (h : q.same n a = true) :
    Interval.Represents n (q.discount n a) (fun i => evalvRange table (b i)) ∧
    Interval.Represents n (q.coord n a) (fun i => Oracle.FRange table (b i)) := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
  have l := hq.1.point ha.1 hl
  have u := hq.2.point ha.2 hu
  exact ⟨joinEnds u.1 l.1,joinEnds l.2 u.2⟩

theorem Endpoints.Valid.across (hq : q.Valid n f) (ha : Interval.Represents n a b)
    (h : q.across n a = true) :
    Interval.Represents n q.rising (fun i => evalinc table f (b i)) ∧
    Interval.Represents n q.falling (fun i => Oracle.dec table f (b i)) := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
  have l := hq.1.atIndex ha.1 hl
  have u := hq.2.atNext ha.2 hu
  exact ⟨joinEnds l u,joinEnds u l⟩

structure PhiRead where
  p : Source
  d : Endpoints

def PhiRead.Valid (r : PhiRead) (n : Nat) :=
  r.p.Valid n Sample.phi ∧ r.d.Valid n Sample.dphi
def PhiRead.hit (r : PhiRead) (n : Nat) (x : Number) :=
  r.p.hit n x && r.d.across n x.point
def PhiRead.eval (r : PhiRead) (n : Nat) (x : Number) :=
  Interval.add n r.p.asInterval (Interval.mul n (Number.fractional n x).point
    (Interval.hull n r.d.l.asInterval r.d.u.asInterval))

theorem PhiRead.Valid.sound {r : PhiRead} (hr : r.Valid n) (hx : Number.Models n x g)
    (h : r.hit n x = true) :
    Interval.Represents n (r.eval n x) (fun i => evalfPoint table (g i)) := by
  simp only [PhiRead.hit,Endpoints.across,Bool.and_eq_true] at h
  exact (hr.1.atIndex hx h.1).add
    (hx.fractional.point.mul ((hr.2.1.atIndex hx h.2.1).hull (hr.2.2.atNext hx h.2.2)))

structure PhiRange where
  l : PhiRead
  u : PhiRead

def PhiRange.Valid (r : PhiRange) (n : Nat) := r.l.Valid n ∧ r.u.Valid n
def PhiRange.hit (r : PhiRange) (n : Nat) (x : Interval) := r.l.hit n x.l && r.u.hit n x.u
def PhiRange.eval (r : PhiRange) (n : Nat) (x : Interval) :=
  Interval.mk (r.l.eval n x.l).l (r.u.eval n x.u).u

theorem PhiRange.Valid.sound {r : PhiRange} (hr : r.Valid n) (ha : Interval.Represents n a b)
    (h : r.hit n a = true) :
    Interval.Represents n (r.eval n a) (fun i => Oracle.fRange table (b i)) := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
  exact joinEnds (hr.1.sound ha.1 hl) (hr.2.sound ha.2 hu)

structure CutRead where
  k : Number
  v : Endpoints

def CutRead.Valid (r : CutRead) (n : Nat) := r.v.Valid n Sample.v
def CutRead.hit (r : CutRead) (n : Nat) (x : Number) :=
  r.v.across n r.k.point && Cutoff.check n x r.k r.v.l.asInterval r.v.u.asInterval

theorem CutRead.Valid.sound {r : CutRead} (hr : r.Valid n) (hx : Number.Models n x g)
    (h : r.hit n x = true) :
    Number.Models n (Cutoff.answer n x r.k) (fun i => evalcutoff table (g i)) := by
  simp only [CutRead.hit,Endpoints.across,Bool.and_eq_true] at h
  have hk := Number.self n r.k
  exact Cutoff.checked Cutoff.table_regular hx hk (hr.1.atIndex hk h.1.1)
    (hr.2.atNext hk h.1.2) h.2

end FreeOrder.FullInfo.Packed
