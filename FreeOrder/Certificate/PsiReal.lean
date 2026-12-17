import FreeOrder.Certificate.LogCurve

noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

variable (α : ℝ) (U : ℝ → ℝ) {x : ℝ}

theorem eEll (hx : 0 < x) :
    1+ell (clk α U) x = exp x*Large.sinc (clk α U) x := by
  rw [ell,phiEq,phi,if_neg hx.ne',Large.sinc,if_neg hx.ne']
  change 1+x*((exp x-1-x)/x/x) = exp x*((1-v x)/x)
  field_simp
  linarith only [vrel x]

theorem logLength (hx : 0 < x) :
    log (1+ell (clk α U) x) = x+log (Large.sinc (clk α U) x) := by
  rw [eEll α U hx,log_mul (exp_pos _).ne' (ratioPos α U hx.le).ne',log_exp]

theorem lenPos (hx : 0 < x) : 0 < ell (clk α U) x := by
  rw [ell,phiEq]
  exact mul_pos hx (lt_of_lt_of_le (by norm_num) (phiFloor hx.le))

theorem lenNN (hx : 0 ≤ x) : 0 ≤ ell (clk α U) x := by
  rw [ell,phiEq]
  exact mul_nonneg hx (le_trans (by norm_num) (phiFloor hx))

theorem psiEq (hx : 0 ≤ x) : ψ (clk α U) log x = G (ell (clk α U) x) := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [ψ,G,ell]
  rw [ψ,if_neg h.ne',G,if_neg (lenPos α U h).ne',logLength α U h]

theorem psiRise : Increasing (ψ (clk α U) log) := by
  intro x y hx hxy
  rw [psiEq α U hx,psiEq α U (hx.trans hxy)]
  apply Gincr _ _ (lenNN _ _ hx)
  rw [ell,ell,phiEq]
  exact mul_le_mul hxy (phiIncr _ _ hx hxy)
    (le_trans (by norm_num) (phiFloor hx)) (hx.trans hxy)

theorem ellDeriv (hx : 0 < x) : HasDerivAt (ell (clk α U)) (phi x+x*grad x) x := by
  unfold ell
  rw [phiEq]
  have h := (hasDerivAt_id' x).mul (phiDeriv hx)
  rw [one_mul] at h
  exact h

theorem psiRange (hx : 0 ≤ x) :
    0 ≤ ψ (clk α U) log x ∧ ψ (clk α U) log x ≤ (1/2)*ell (clk α U) x := by
  rw [psiEq α U hx]
  exact grange (lenNN α U hx)

theorem psiCont : ContinuousOn (ψ (clk α U) log) (Ici 0) := by
  have hl : ContinuousOn (ell (clk α U)) (Ici 0) := by
    unfold ell
    rw [phiEq]
    exact continuousOn_id.mul phiCont
  exact (Gcont.comp hl (fun _ hx => lenNN α U hx)).congr (fun _ hx => psiEq α U hx)

theorem psiDeriv (hx : 0 < x) :
    HasDerivAt (ψ (clk α U) log)
      (aux (ell (clk α U) x)*(φ (clk α U) x+x*dφ (clk α U) x)) x := by
  rw [phiEq,gradEq]
  apply ((Gderiv (lenPos α U hx)).comp x (ellDeriv α U hx)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact psiEq α U (show 0 < y from hy).le

theorem psiSecant {y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ z d, min x y ≤ z ∧ z ≤ max x y ∧
    (1/2)*(1/(1+ell (clk α U) z)) ≤ d ∧ d ≤ 1/2 ∧
    ψ (clk α U) log x = ψ (clk α U) log y+(x-y)*
      (d*(φ (clk α U) z+z*dφ (clk α U) z)) := by
  obtain ⟨z,hl,hu,he⟩ := secant (psiCont α U) (fun _ ht => psiDeriv α U ht) x y hx hy
  obtain ⟨h₁,h₂⟩ := arange (lenNN α U ((le_min hx hy).trans hl))
  exact ⟨_,_,hl,hu,h₁,h₂,he⟩

end Cert.RealBridge
