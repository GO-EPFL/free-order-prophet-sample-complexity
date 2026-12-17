import FreeOrder.FullInfo.LocalPanel

/-! A scalar correction to the small-weight potential. We allow finitely many
breaks in its derivative. Only the two extreme values of the profile slope
have to be checked, even when the correction depends on several coordinates. -/
noncomputable section
open Cert Cert.RealBridge Cert.Path Cert.Large Set Filter Real
open scoped Topology
namespace Cert.Path.Profile
variable (p : Profile) {α r : ℝ}

def deficit (α r z : ℝ) : ℝ :=
  let j := p.kind r
  let s := p.st r
  let d := p.lite r
  (1-z)*firstRate (model α) log s j (p.σ α r) +
    z*secondRate (model α) s j (p.σ α r) (p.J α r) +
    d.η*v r + d.D0 (model α) s j + z*d.D1 (model α) s j / p.h r -
    preFactor j*d.S

theorem deficit_scale (ha : Params α) (hr : 0 < r) :
    p.raw α r (p.kind r) - (p.lite r).bound (model α) (p.st r) (p.kind r) (p.l r) =
      p.w r * p.deficit α r (p.l r) := by
  have hs := (p.reach α hr).rank ha.smooth
  unfold raw flow Data.bound deficit
  rw [hs.prime,p.sw,p.sh,p.sRk,vm]
  ring

theorem deficit_affine (α r z : ℝ) :
    p.deficit α r z = (1-z)*p.deficit α r 0 + z*p.deficit α r 1 := by
  unfold deficit
  ring

theorem corrected_rate (ha : Params α) (hr : 0 < r) {f : ℝ → ℝ} {u d : ℝ}
    (hf : HasDerivAt f (u + p.l r*d) r)
    (h₀ : p.deficit α r 0 ≤ u - f r)
    (h₁ : p.deficit α r 1 ≤ u - f r + f r / p.h r + d) :
    ∃ q, HasDerivAt (fun t => p.w t * f t) q r ∧
      p.raw α r (p.kind r) ≤ (p.lite r).bound (model α) (p.st r) (p.kind r) (p.l r) + q := by
  refine ⟨_,(p.wD hr).mul hf,?_⟩
  rw [← sub_le_iff_le_add',p.deficit_scale ha hr,p.deficit_affine]
  have h := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr (p.lu r hr.le).le))
    (mul_le_mul_of_nonneg_left h₁ (p.lp r hr.le).le)
  apply (mul_le_mul_of_nonneg_left h (p.wp hr).le).trans_eq
  unfold dwgt
  ring

theorem load_corrected (ha : Params α) (hm : Mean α)
    {f : ℝ → ℝ} {L : ℝ} {k : List ℝ}
    (hc : Continuous f) (he : Tendsto f atTop (𝓝 L))
    (hs : ∀ r, p.off r → r ∉ k → ∃ u d,
      HasDerivAt f (u + p.l r*d) r ∧
      p.deficit α r 0 ≤ u - f r ∧
      p.deficit α r 1 ≤ u - f r + f r / p.h r + d) :
    FreeOrder.FullInfo.LoadAt α p := by
  let e := fun t => -p.pot p.lite t + p.w t*f t
  have h₀ : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) ((p.cw.mul hc).tendsto 0)
    simpa only [Pi.mul_apply,p.w0,zero_mul,neg_zero,add_zero] using!
      (p.potStart p.liteFits).neg.add h
  have h₁ : Tendsto e atTop (𝓝 0) := by
    simpa only [zero_mul,neg_zero,add_zero] using! p.liteEnd.neg.add (p.wLimit.mul he)
  apply p.controlled ha hm
    (p.control Charge.fixedQ (1570/1000) e 0 k Charge.positive
      ((p.potC p.liteFits).neg.add (p.cw.mul hc).continuousOn) h₀ ?_
      (u:=e) (Eventually.of_forall fun _ => le_rfl) h₁ ?_)
  · intro r hr hk
    obtain ⟨u,d,hf,hj,hi⟩ := hs r hr hk
    obtain ⟨q,hq,ht⟩ := p.corrected_rate ha hr.1 hf hj hi
    obtain ⟨b,hb,hv⟩ := p.fitRate (S:=Charge.fixedQ) (η:=1570/1000)
      p.liteFits (Charge.fixedEq _).symm rfl hr ht
    exact ⟨_,hb.neg.add hq,hv⟩
  · rw [Charge.fixedNet]
    norm_num [netFixed]

end Cert.Path.Profile
end
