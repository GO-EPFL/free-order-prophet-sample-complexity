import FreeOrder.Certificate.StopBound

/-! A lower bound for the weight of any group of labels. It depends
only on a single level of the marginal tails. It survives smoothing
without constructing a limiting coupling of tie breakers. -/
noncomputable section
open Cert Cert.RealBridge Cert.Path Cert.Order Finset Set
namespace FreeOrder.FullInfo

variable {I : Type*} [Fintype I] {p : I → Profile} {r : ℝ}

theorem restricted_exposure (s : Finset I) (hp : Family p) (hr : 0 ≤ r) :
    (∑ i ∈ s, (p i).m₂ r) ≤ 1 - v (∑ i ∈ s, (p i).h r)^2 := by
  let f := fun t => ∑ i ∈ s, (p i).m₂ t
  let u := fun t => ∑ i ∈ s, (p i).h t
  have hf : Continuous f := continuous_finsetSum _ fun i _ => (p i).cm₂
  have hu : Continuous u := continuous_finsetSum _ fun i _ => (p i).ch
  refine slopeOrder (f := f) (g := fun t => 1 - v (u t)^2) hf.continuousOn
    (continuous_const.sub ((vc.comp hu).pow 2)).continuousOn ?_ hr ?_
  · simp [f,u,Profile.m₂0,Profile.start,v0]
  intro t ht
  have he : u t ≤ t := (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => (p i).h0 ht.1.le)).trans_eq (hp.totalH ht.1.le)
  have hd : HasDerivAt u (∑ i ∈ s, (p i).l t) t :=
    HasDerivAt.fun_sum (fun i _ => (p i).dh t)
  refine ⟨_,_,HasDerivAt.fun_sum (fun i _ => (p i).dm₂ t),
    ((v₂deriv _).comp t hd).const_sub 1,?_⟩
  rw [← Finset.mul_sum]
  have hn := sum_nonneg (s:=s) (fun i _ => ((p i).lp t ht.1.le).le)
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (vp _).le (vDown he) 2) hn
  linarith only [hv]

variable [DecidableEq I]

theorem group_weight (s : Finset I) (hp : Family p) (hr : 0 ≤ r) :
    (∏ i ∈ sᶜ, (1-(p i).prob r))^2 - (∏ i, (1-(p i).prob r))^2 ≤ ∑ i ∈ s, (p i).a := by
  have h := restricted_exposure sᶜ hp hr
  have ht := Finset.sum_add_sum_compl s (fun i => (p i).m₂ r)
  rw [hp.totalM₂ hr] at ht
  have hz : (∏ i ∈ sᶜ, (1-(p i).prob r)) = v (∑ i ∈ sᶜ, (p i).h r) := by
    simp only [Profile.prob,sub_sub_cancel,v,← Real.exp_sum,Finset.sum_neg_distrib]
  rw [hz,hp.prod hr]
  exact le_trans (by linarith only [h,ht]) (Finset.sum_le_sum fun i _ => (p i).m₂u hr)

theorem group_weight_single_level (s : Finset I) (hp : Family p) (hr : 0 ≤ r)
    {i : I} (hi : i ∈ s) :
    (p i).prob r * (∏ j ∈ sᶜ, (1-(p j).prob r))^2 ≤ ∑ j ∈ s, (p j).a := by
  let a := fun j => 1-(p j).prob r
  have hn (j : I) : 0 ≤ a j := sub_nonneg.mpr ((pSpan (p j)).mem hr).2.le
  have hu (j : I) : a j ≤ 1 := sub_le_self _ ((p j).p0 hr)
  have hprod : (∏ j ∈ s, a j)^2 ≤ a i := by
    have h₁ : (∏ j ∈ s, a j) ≤ a i := by
      rw [← mul_prod_erase _ _ hi]
      exact mul_le_of_le_one_right (hn _) (prod_le_one (fun _ _ => hn _) (fun _ _ => hu _))
    exact (pow_le_pow_left₀ (prod_nonneg fun _ _ => hn _) h₁ 2).trans
      (by rw [sq]; exact mul_le_of_le_one_right (hn _) (hu _))
  have h := group_weight s hp hr
  rw [← Finset.prod_mul_prod_compl s, mul_pow] at h
  have hm := mul_le_mul_of_nonneg_right hprod (sq_nonneg (∏ j ∈ sᶜ, a j))
  unfold a at hm
  linarith only [h,hm]

end FreeOrder.FullInfo
end
