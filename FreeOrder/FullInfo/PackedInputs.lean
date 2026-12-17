import FreeOrder.FullInfo.PackedContract
/-! Table queries for the affine variables. The two nonnegative coordinate
maps are evaluated at the same center. A disabled auxiliary column
cannot enter a successful arithmetic check. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle
variable {n : Nat} {q : Region} {s : Nat → Local} {j : Kind} {v : Batch} {x : Nat → A}
    {d : Interval} {g : Nat → B}

structure AffineRead where
  point : Source
  across : Endpoints
  fallback : Endpoints

def AffineRead.Valid (a : AffineRead) (n : Nat) :=
  a.point.Valid n Sample.v ∧ a.across.Valid n Sample.v ∧ a.fallback.Valid n Sample.v

def AffineRead.test (a : AffineRead) (n : Nat) (v : Batch) (d : Interval) :=
  let c := nonnegative n v
  a.point.hit n c && a.across.same n (Interval.hull n d c.point) && a.fallback.same n d

def AffineRead.disc (a : AffineRead) (n : Nat) (v : Batch) (d : Interval) :=
  let c := nonnegative n v
  linearV n v (interpolate n c a.point.asInterval)
    (a.across.discount n (Interval.hull n d c.point)) (a.fallback.discount n d)

def AffineRead.coord (a : AffineRead) (n : Nat) (v : Batch) (d : Interval) :=
  let c := nonnegative n v
  linearF n v d (cdfAt n c a.point.asInterval)
    (a.across.discount n (Interval.hull n d c.point)) (a.fallback.coord n d)

theorem AffineRead.Valid.sound {a : AffineRead} (h : a.Valid n) (hv : v.Models n x)
    (hd : Interval.Represents n d g) (ht : a.test n v d = true) :
    Batch.Models n (a.disc n v d) (fun i => evalvLinear table (x i) (g i)) ∧
    Batch.Models n (a.coord n v d) (fun i => evalFLinear table (x i) (g i)) := by
  simp only [test,Bool.and_eq_true] at ht
  have hp := h.1.point hv.nonnegative ht.1.1
  have ha := h.2.1.same (hd.hull hv.nonnegative.point) ht.1.2
  have hf := h.2.2.same hd ht.2
  exact ⟨linearV_correct hv hp.1 ha.1 hf.1,linearF_correct hv hd hp.2 ha.1 hf.2⟩

structure PhiAffine where
  center : PhiRead
  deriv : Endpoints
  fallback : PhiRange

def PhiAffine.Valid (a : PhiAffine) (n : Nat) :=
  a.center.Valid n ∧ a.deriv.Valid n Sample.dphi ∧ a.fallback.Valid n
def PhiAffine.test (a : PhiAffine) (n : Nat) (v : Batch) (d : Interval) :=
  let c := restricted n v
  a.center.hit n c && a.deriv.across n (Interval.hull n d c.point) && a.fallback.hit n d

def PhiAffine.eval (a : PhiAffine) (n : Nat) (v : Batch) (d : Interval) :=
  linearPhi n v (a.center.eval n (restricted n v)) a.deriv.rising (a.fallback.eval n d)

theorem PhiAffine.Valid.sound {a : PhiAffine} (h : a.Valid n) (hv : v.Models n x)
    (hd : Interval.Represents n d g) (ht : a.test n v d = true) :
    Batch.Models n (a.eval n v d) (fun i => evalphiLinear table (x i) (g i)) := by
  simp only [test,Bool.and_eq_true] at ht
  exact linearPhi_correct hv (h.1.sound hv.restricted ht.1.1)
    (h.2.1.across (hd.hull hv.restricted.point) ht.1.2).1 (h.2.2.sound hd ht.2)

structure PsiAffine where
  center : Endpoints
  deriv : Endpoints
  phi : PhiRange
  fallback : Endpoints
  r : Recips

def PsiAffine.Valid (a : PsiAffine) (n : Nat) :=
  a.center.Valid n Sample.psi ∧ a.deriv.Valid n Sample.dphi ∧ a.phi.Valid n ∧
  a.fallback.Valid n Sample.psi
def PsiAffine.test (a : PsiAffine) (n : Nat) (v : Batch) (d : Interval) :=
  let c := (restricted n v).point
  let h := Interval.hull n d c
  a.center.across n c && a.deriv.across n h && a.phi.hit n h && a.fallback.across n d

def PsiAffine.eval (a : PsiAffine) (n : Nat) (v : Batch) (d : Interval) :=
  let h := Interval.hull n d (restricted n v).point
  linearPsi n v d a.center.rising a.deriv.rising (a.phi.eval n h) a.fallback.rising a.r

theorem PsiAffine.Valid.sound {a : PsiAffine} (h : a.Valid n) (hv : v.Models n x)
    (hd : Interval.Represents n d g) (ht : a.test n v d = true) :
    Batch.Models n (a.eval n v d) (fun i => evalpsiLinear table (x i) (g i)) := by
  simp only [test,Bool.and_eq_true] at ht
  have c := hv.restricted.point
  have k := hd.hull c
  exact linearPsi_correct hv hd (h.1.across c ht.1.1.1).1
    (h.2.1.across k ht.1.1.2).1 (h.2.2.1.sound k ht.1.2) (h.2.2.2.across hd ht.2).1 a.r

def Region.height (q : Region) (n : Nat) := Batch.thin n
  (Batch.mul n (Interval.varY n q.box.a) (Interval.varZ n q.box.k)) q.h

theorem Region.Valid.height (h : q.Valid n s) (j : Kind) :
    Batch.Models n (q.height n) (fun i => (evalvars table j (s i)).h) :=
  (h.box.a.varY.mul h.box.k.varZ).thin h.h

structure InputsRead where
  midpoint : Source
  phi : Option PhiAffine

def InputsRead.Valid (a : InputsRead) (n : Nat) :=
  a.midpoint.Valid n Sample.v ∧ ∀ t, a.phi = some t → t.Valid n

def InputsRead.test (a : InputsRead) (n : Nat) (q : Region) :=
  a.midpoint.hit n (Interval.center n q.box.r) &&
  match a.phi with
  | none => true
  | some t => t.test n (q.height n) q.h

def InputsRead.eval (a : InputsRead) (n : Nat) (q : Region) :=
  let c := Interval.center n q.box.r
  let b := a.midpoint.asInterval
  let phi := match a.phi with
    | none => Batch.mk (scalar n 0) false
    | some t => t.eval n (q.height n) q.h
  q.data (interpolate n c b) (cdfAt n c b) phi

theorem InputsRead.Valid.sound {a : InputsRead} (h : a.Valid n) (hq : q.Valid n s)
    (ht : a.test n q = true) (j : Kind) :
    (a.eval n q).Valid n s j := by
  obtain ⟨hc,hp⟩ := Bool.and_eq_true_iff.mp ht
  have hm := h.1.point (hq.box.r.1.midpoint hq.box.r.2) hc
  unfold InputsRead.eval
  apply hq.data hm.1 hm.2
  cases he : a.phi with
  | none => intro hfalse; contradiction
  | some t =>
    rw [he] at hp
    exact (h.2 t he).sound (hq.height j) hq.h hp

end FreeOrder.FullInfo.Packed
