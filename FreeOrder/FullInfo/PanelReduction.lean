import FreeOrder.FullInfo.PackedPanel
import FreeOrder.FullInfo.BigLeaf

/-! Eliminate the two Horner evaluations from a leaf by giving the
corresponding projections from one verified batch. -/
namespace FreeOrder.FullInfo.Oracle
open Cert hiding half
open Cert.B Cert.Large Packed

def residualPart (p : Panel) (j : Kind) (s : Local) (x : Vars) (b : A × A) : A × A :=
  let vi := x.v*x.a.inverse s.box.a
  let q := p.q x.Y
  if j.pre then
    let g := (s.Y+s.w-C 1).pos
    let ρ := if g.hi ≤ 0 then C 0 else g.share s.w
    let q0 := p.qD s.Y*g*ρ*(s.v*s.box.a.flip)
    let q1 := if 0 < s.w.lo && 0 < g.lo then
        let u := (A.C 1-x.Y)*x.w.inverse s.w
        q*vi*(A.C 1-u*u)
      else A.ball (p.qB s.Y*(s.v*s.box.a.flip)*(C 1-(C 1-ρ).sec).pct)
    (b.1-A.ball q0,b.2-q1)
  else (b.1+A.times 2 (q*vi), b.2-q*vi)

def shortened (p : Panel) (j : Kind) (s : Local) (a : A × A) : Bool :=
  let x := evalvars table j s
  let b := residualPart p j s x a
  let loss := if j.pre then A.C 0 else A.scale tau.lo (x.v*x.a.inverse s.box.a)
  let base := b.1 + A.scale p.η x.v - loss
  let y : Test := ⟨base,x.h*base+b.2,evalZ table j s x,evalsurvival table j s⟩
  evalR0 table j s x y && evalR1 table j s x y

structure Inputs where
  X : Batch
  Y : Batch
  H : Batch
  L : Batch
  w : Batch
  e : Batch

def Inputs.eval (u : Inputs) (n : Nat) (p : Panel) (pre : Bool) :=
  Batch.panel n p u.X u.Y u.H u.L u.w u.e pre

def Inputs.matchRow (u : Inputs) (i : Nat) (s : Local) (j : Kind) : Prop :=
  let x := evalvars table j s
  u.X.projectAt i = (A.times 6 x.v).squash (C 6*s.v) ∧
  u.Y.projectAt i = x.Y ∧
  u.H.projectAt i = x.h.squash s.h ∧
  u.L.projectAt i = x.w.squash s.w ∧
  u.w.projectAt i = x.w ∧ u.e.projectAt i = x.e

theorem batch_leaf {n i : Nat} {p : Panel} {j : Kind} {s : Local} {u : Inputs}
    (hu : (u.eval n p j.pre).ok = true) (hi : i < n)
    (hs : u.matchRow i s j)
    (hv : shortened p j s ((u.eval n p j.pre).base.projectAt i,
      (u.eval n p j.pre).part.projectAt i) = true) :
    evalpass table p j s = true := by
  obtain ⟨hX,hY,hH,hL,hw,he⟩ := hs
  unfold Inputs.eval at hu hv
  rw [Batch.panel_get hu i hi,hX,hY,hH,hL,hw,he] at hv
  exact hv

end FreeOrder.FullInfo.Oracle
