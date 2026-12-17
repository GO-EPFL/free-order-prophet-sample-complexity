import FreeOrder.Certificate.RealClock
import FreeOrder.Certificate.TailBudget

noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

variable {α r h : ℝ}

def shifted (r x : ℝ) := r-log (1+x)
def len (α h : ℝ) := ell (model α) h

theorem shortLength (α : ℝ) (hh : 0 ≤ h) : h/2 ≤ len α h := by
  rw [len,ell,model,phiEq]
  linarith only [mul_le_mul_of_nonneg_left (phiFloor hh) hh]

theorem logLen (α : ℝ) (hh : 0 < h) : log (1+len α h) ≤ h := by
  have h₀ := ratioDown α (av α) 0 h le_rfl hh.le
  rw [show Large.sinc (clk α (av α)) 0 = 1 by simp [Large.sinc]] at h₀
  have hp := ratioPos α (av α) hh.le
  rw [len,model,logLength α (av α) hh]
  linarith only [log_le_sub_one_of_pos hp,h₀]

theorem shiftNN (hh : 0 < h) (hc : h ≤ r) {x : ℝ} (hx : 0 ≤ x)
    (hu : x ≤ len α h) : 0 ≤ shifted r x :=
  sub_nonneg.mpr ((log_le_log (by positivity) (add_le_add le_rfl hu)).trans
    ((logLen α hh).trans hc))

theorem shiftV (r : ℝ) {x : ℝ} (hx : 0 ≤ x) : v (shifted r x) = v r*(1+x) := by
  rw [shifted,v,show -(r-log (1+x)) = -r+log (1+x) by ring,exp_add,exp_log (by positivity)]
  rfl

theorem Fdiff (r : ℝ) {x : ℝ} (hx : 0 < x) :
    F₀ r-F₀ (shifted r x) = v r*x*(r-G x) := by
  rw [F₀,F₀,shiftV r hx.le,shifted,G,if_neg hx.ne']
  field_simp
  ring

theorem hForm (α x : ℝ) : H₀ α x = 1/(1+α-F₀ x) := by
  rw [show 1+α-F₀ x = α+(1+x)*v x by unfold F₀;ring]
  rfl

theorem Params.mDiff (ha : Params α) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    M α x-M α y = (H₀ α x*H₀ α y-3/8)*(F₀ x-F₀ y) := by
  have h₁ := ha.den hx
  have h₂ := ha.den hy
  unfold M H₀ F₀
  field_simp
  ring

theorem Params.stable (ha : Params α) {s : State ℝ} (hh : 0 < s.h) (hc : s.h ≤ s.r) :
    dropM (model α) log s = M α s.r-M α (shifted s.r (len α s.h)) := by
  let l := len α s.h
  have hl : 0 < l := lenPos α (av α) hh
  have ht := shiftNN hh hc hl.le (le_refl l)
  have he : F₀ s.r-F₀ (shifted s.r l) =
      v s.r*ell (model α) s.h*(s.r-ψ (model α) log s.h) := by
    rw [model,psiEq α (av α) hh.le]
    exact Fdiff _ hl
  have he' : 1+α-F₀ s.r+v s.r*ell (model α) s.h*(s.r-ψ (model α) log s.h) =
      1+α-F₀ (shifted s.r l) := by linarith only [he]
  rw [ha.mDiff (hh.trans_le hc).le ht,he]
  have hhead : s.head (model α) = H₀ α s.r := headEq (model α) s
  dsimp only [dropM]
  rw [hhead]
  change s.h*((H₀ α s.r*(1/(1+α-F₀ s.r+v s.r*ell (model α) s.h*
    (s.r-ψ (model α) log s.h)))-3/8)*v s.r*φ (model α) s.h*(s.r-ψ (model α) log s.h)) = _
  rw [he',← hForm]
  unfold ell
  ring

end Cert.RealBridge
