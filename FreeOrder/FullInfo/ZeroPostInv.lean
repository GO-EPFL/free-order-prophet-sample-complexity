import FreeOrder.FullInfo.WideContract

/-! Large reciprocal slopes can approach the signed lane limit even
when both endpoints fit. Form the center from one endpoint and half
the difference to keep the intermediate integers small. -/
namespace FreeOrder.FullInfo.Packed
open Cert Cert.B Cert.Large Oracle

def Number.stable (n : Nat) (x y : Number) :=
  Number.add n x (Number.mul n (Number.sub n y x) (Number.two n))
theorem Number.Models.stable {n : Nat} {a b : Number} {f g : Nat → Int}
    (ha : Number.Models n a f) (hb : Number.Models n b g) :
    Number.Models n (Number.stable n a b) (fun i => (f i+g i)/2) := by
  intro H i hi
  refine (ha.add ((hb.sub ha).mul (Number.literal n (unit/2))) H i hi).trans ?_
  dsimp only
  unfold unit
  omega

def Interval.stableBall (n : Nat) (a : Interval) : Batch :=
  let z := zeroVec n
  let c := Number.stable n a.l a.u
  let e := Number.hi n (Number.sub n c a.l) (Number.sub n a.u c)
  ⟨⟨c.bits,z,z,z,z,e.bits⟩,c.ok && e.ok⟩

theorem Interval.Represents.stableBall {n : Nat} {a : Interval} {f : Nat → B}
    (h : Interval.Represents n a f) :
    Batch.Models n (Interval.stableBall n a) (fun i => A.ball (f i)) := by
  intro H i hi
  obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp H
  have hz : signed (zeroVec n) i = 0 := valAt_get (a:=0) hi (by decide +kernel)
  have m := h.1.stable h.2
  have r := (m.sub h.1).hi (h.2.sub m)
  simp only [Batch.projectAt,Interval.stableBall,Aff.get,hz,A.ball]
  exact A.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ |>.mpr ⟨m hc i hi,rfl,rfl,rfl,rfl,r hr i hi⟩

namespace Batch
variable {n : Nat} {a : Batch} {f : Nat → A}
def stableApprox (n : Nat) (a : Batch) (q slope : Interval) :=
  add n (Interval.ball n q) (mul n (sub n a (scalarVec n a.centerField)) (Interval.stableBall n slope))

theorem Models.stableApprox {q slope : Interval} {v w : Nat → B} (h : Models n a f)
    (hq : Interval.Represents n q v) (hs : Interval.Represents n slope w) :
    Models n (stableApprox n a q slope) (fun i => (f i).approx (v i) (w i)) :=
  hq.ball.add ((h.sub (scalarVec_correct h.centerField)).mul hs.stableBall)

def stableInverse (n : Nat) (a : Batch) (x : Interval) (r : InverseHint) :=
  let u := Interval.flip n x r.lower r.upper
  let t := Interval.mk a.centerField a.centerField
  let p := Interval.mk (Number.hi n t.l (Number.lit n 1)) (Number.hi n t.u (Number.lit n 1))
  let c := Interval.flip n p r.lc r.uc
  let v := stableApprox n a c (Interval.neg n (Interval.mul n c u))
  let s := Interval.ball n u
  let twice := Number.add n (radius n a) (radius n a)
  choose n (Number.lit n 1) a.centerField (choose n twice a.centerField v s) s

theorem Models.stableInverse {r : Interval} {v : Nat → B} (h : Models n a f)
    (hr : Interval.Represents n r v) (w : InverseHint) :
    Models n (stableInverse n a r w) (fun i => (f i).inverse (v i)) := by
  let p := Interval.mk (Number.hi n a.centerField (Number.lit n 1))
    (Number.hi n a.centerField (Number.lit n 1))
  have hp : Interval.Represents n p (fun i => B.pt (max (f i).c 1)) :=
    ⟨h.centerField.hi (Number.literal n _),h.centerField.hi (Number.literal n _)⟩
  have hu := hr.flip w.lower w.upper
  have hc := hp.flip w.lc w.uc
  have hv := h.stableApprox hc (hc.mul hu).neg
  have hm := hv.choose hu.ball (h.radius.add h.radius) h.centerField
  have hfull := hm.choose hu.ball (Number.literal n 1) h.centerField
  intro H i hi
  refine (hfull H i hi).trans ?_
  simp only [A.inverse,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hl : 1 ≤ (f i).c
  · rw [if_pos hl,Int.max_eq_left hl]
    split <;> split <;> first | rfl | omega
  · rw [if_neg hl,if_neg (by omega)]

end Batch
end FreeOrder.FullInfo.Packed
