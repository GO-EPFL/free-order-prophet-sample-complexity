import FreeOrder.Certificate.LogSeries

noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

def F₀ (r : ℝ) := 1-(1+r)*v r
def H₀ (α r : ℝ) := 1/(α+(1+r)*v r)
def M (α r : ℝ) := H₀ α r-3/8*F₀ r
def D₀ (α r : ℝ) := r*v r*((H₀ α r)^2-3/8)

structure Params (α : ℝ) : Prop where
  lo : 3414889/10000000 ≤ α
  hi : α ≤ 3414891/10000000

variable {α x y : ℝ}

theorem Fderiv (x : ℝ) : HasDerivAt F₀ (x*v x) x := by
  have h := (((hasDerivAt_id' x).const_add 1).mul (vDeriv x)).const_sub 1
  rw [show -(1*v x+(1+x)* -v x) = x*v x by ring] at h
  exact h

theorem Fmono : Increasing F₀ :=
  ray (fun t ht => ⟨_,Fderiv t,mul_nonneg ht (vp t).le⟩)

theorem Fu (hx : 0 ≤ x) : 0 ≤ F₀ x ∧ F₀ x ≤ 1 := by
  refine ⟨(show 0 ≤ F₀ 0 by simp [F₀,v0]).trans (Fmono _ _ le_rfl hx),?_⟩
  exact sub_le_self _ (mul_nonneg (by positivity) (vp x).le)

theorem Params.pos (h : Params α) : 0 < α := by linarith only [h.lo]

theorem Params.den (h : Params α) (hx : 0 ≤ x) : 0 < α+(1+x)*v x :=
  add_pos h.pos (mul_pos (by positivity) (vp x))

theorem Params.hu (h : Params α) (hx : 0 ≤ x) :
    7/10 ≤ H₀ α x ∧ H₀ α x ≤ 3 := by
  have hn := vp x
  have ht := (Fu hx).1
  unfold F₀ at ht
  exact ⟨(le_div_iff₀ (h.den hx)).mpr (by linarith only [h.hi,ht]),
    (div_le_iff₀ (h.den hx)).mpr (by linarith only [h.lo,mul_nonneg (show 0 ≤ 1+x by positivity) hn.le])⟩

theorem Params.hDeriv (h : Params α) (hx : 0 ≤ x) :
    HasDerivAt (H₀ α) (x*v x*H₀ α x^2) x := by
  have hd := ((((hasDerivAt_id' x).const_add 1).mul (vDeriv x)).const_add α)
  have hi := (hasDerivAt_const x (1:ℝ)).div hd (h.den hx).ne'
  unfold H₀
  convert hi using 1 <;> try rfl
  simp only [Pi.mul_apply]
  have h₀ := h.den hx
  field_simp
  ring

theorem Params.mDeriv (h : Params α) (hx : 0 ≤ x) :
    HasDerivAt (M α) (D₀ α x) x := by
  have hi := (h.hDeriv hx).sub ((Fderiv x).const_mul (3/8))
  rw [show x*v x*H₀ α x^2-3/8*(x*v x) = D₀ α x by unfold D₀;ring] at hi
  exact hi

theorem Params.dpos (h : Params α) (hx : 0 ≤ x) : 0 ≤ D₀ α x := by
  have hh := (h.hu hx).1
  have h₁ : (7/10:ℝ)^2 ≤ H₀ α x^2 := by gcongr
  exact mul_nonneg (mul_nonneg hx (vp x).le) (by linarith only [h₁])

theorem Params.mono (h : Params α) : Increasing (M α) :=
  ray (fun _ hx => ⟨_,h.mDeriv hx,h.dpos hx⟩)

theorem Params.budget (h : Params α) (hx : 0 ≤ x) : 0 ≤ M α x ∧ M α x ≤ 3 := by
  obtain ⟨a,b⟩ := h.hu hx
  obtain ⟨c,d⟩ := Fu hx
  unfold M
  exact ⟨by linarith only [a,d],by linarith only [b,c]⟩

theorem Params.dDeriv (h : Params α) (hx : 0 ≤ x) :
    HasDerivAt (D₀ α) (v x*((H₀ α x)^2-3/8)+2*(x*v x)^2*(H₀ α x)^3-D₀ α x) x := by
  have hd := ((hasDerivAt_id' x).mul (vDeriv x)).mul (((h.hDeriv hx).pow 2).sub_const (3/8))
  unfold D₀
  convert hd using 1 <;> try rfl
  norm_num
  ring

end Cert.RealBridge
