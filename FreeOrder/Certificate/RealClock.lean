import FreeOrder.Certificate.PriceIntegral

noncomputable section
namespace Cert.RealBridge
open Set Filter Real Large
open scoped Topology

variable {α x : ℝ}

theorem Params.shift (h : Params α) (hx : 0 ≤ x) :
    (1-v step)*M α x+v step*av α (x+step) ≤ av α x ∧
    av α x ≤ (1-v step)*M α (x+step)+v step*av α (x+step) := by
  obtain ⟨hl,hu⟩ := h.slices hx (le_add_of_nonneg_right (by norm_num [step] : (0:ℝ) ≤ step))
  have he := balance α x
  have he' := balance α (x+step)
  rw [vpAdd] at hl hu he'
  constructor <;> apply (mul_le_mul_iff_right₀ (vp x)).mp <;> linarith only [hl,hu,he,he']

theorem Params.regular (h : Params α) : Regular (model α) where
  lower := h.lo
  upper := h.hi
  start := v0
  pos r _ := (vp r).le
  anti _ _ _ he := vDown he
  splice r _ := (vpAdd r step).trans (mul_comm _ _)
  tail _ ht := vTail ht
  cLower := vCubic (by norm_num [step])
  cUpper := vUpper (by norm_num [step])
  mono := h.avMono
  cap _ hr := (h.avBounds hr).2
  front _ hr := (h.avBounds hr).1
  recur _ hr := (h.shift hr).1

theorem Params.smooth (h : Params α) : Smooth (model α) log where
  toRegular := h.regular
  strict r _ := vp r
  prod x y _ _ := vpAdd x y
  Taylor t ht := ⟨vLower t,vUpper ht⟩
  upperStep _ hr := (h.shift hr).2
  sincLo _ hr := ratioLo _ _ hr
  sincDown := ratioDown _ _
  thDown := ratioTh _ _
  Frise := Fmono
  phiRise := by rw [model,phiEq];exact phiIncr
  dRise := by rw [model,gradEq];exact gradIncr
  dRange _ hx := by rw [model,phiEq,gradEq];exact ⟨gradLower hx,gradUpper hx⟩
  psiRise := psiRise _ _
  psiRange _ hx := psiRange _ _ hx
  logs _ hl hu := series hl hu
  mvV := secantFull (fun t _ => vDeriv t)
  mvF := secantFull (fun t _ => Fderiv t)
  mvT := h.tmSec
  mvPhi := by rw [model,phiEq,gradEq];exact phiSecant
  mvPsi _ _ hx hy := psiSecant _ _ hx hy

end Cert.RealBridge
