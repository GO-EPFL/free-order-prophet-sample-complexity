import FreeOrder.Upper.ElevatedGain

/-! The elevation can be fixed after choosing the amplitude. Both the
elevation and the amplitude may vary in a common open neighborhood,
uniformly over the entire compact family of states. -/
noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology
namespace FreeOrder.Upper.Pooling

def liftPair (δ : ℝ) (z : State) : ProfileScale × ProfileScale :=
  (z.1,(z.1.1,(1+δ)*z.1.2))

def elevatedScore (η a p q e K D δ : ℝ) (z : State) :=
  crossBase η (liftPair δ z) + D*crossProjection η (liftPair δ z) -
    profileLoss z.1.1.val z.1.2 a +
    (p*z.2.1+q*z.2.2.1)*(terminalCoefficient-e-(∫ u in Icc η 1, observed z.1 u)) -
    K*(z.2.2.1+z.2.2.2)^2

variable {b₀ η a p q e K D κ δ ζ : ℝ}

lemma no_elevation (z : State) :
    elevatedScore η a p q e K D 0 z = baseScore η a p q e K z + D*projectedScore η z := by
  have he : liftPair 0 z = (z.1,z.1) := by simp [liftPair]
  rw [elevatedScore,he]
  have h₁ : crossBase η (z.1,z.1) = profileGain z.1.1.val z.1.2 η := rfl
  have h₂ : crossProjection η (z.1,z.1) = projectedScore η z := rfl
  rw [h₁,h₂]
  unfold baseScore netGain observed
  ring

lemma elevated_continuous {z : State} (hz : 0 < z.1.2) (hη : η ∈ Ioo (0:ℝ) 1)
    (ha : 0 < a) (hδ : 0 < 1+δ) :
    ContinuousAt (fun w : (ℝ × ℝ) × State =>
      elevatedScore η a p q e K w.1.1 w.1.2 w.2) ((D,δ),z) := by
  let w := ((D,δ),z)
  let L := fun t : (ℝ × ℝ) × State => liftPair t.1.2 t.2
  have hL : Continuous L := by unfold L liftPair; fun_prop
  have hpos : 0 < (L w).2.2 := mul_pos hδ hz
  have hG := (cross_base_continuous (z:=L w) hη hz hpos).comp (hL.continuousAt (x:=w))
  have hP := (cross_projection_continuous (z:=L w) hη hz hpos).comp (hL.continuousAt (x:=w))
  have hl : ContinuousAt (fun y : ProfileScale => profileLoss y.1.val y.2 a) z.1 :=
    high_loss_continuous ha hz z.1.1
  have hL' := (hl.comp (continuousAt_fst (p:=z))).comp (continuousAt_snd (p:=w))
  have hI := (((RegularPrefix.observe hη.1).integral (z:=z.1) hz).comp
    (continuousAt_fst (p:=z))).comp (continuousAt_snd (p:=w))
  have hA : Continuous (fun t : (ℝ × ℝ) × State => t.1.1) := by fun_prop
  have hR : Continuous (fun t : (ℝ × ℝ) × State => p*t.2.2.1+q*t.2.2.2.1) := by fun_prop
  have hcost : Continuous (fun t : (ℝ × ℝ) × State => K*(t.2.2.2.1+t.2.2.2.2)^2) := by fun_prop
  exact (((hG.add (hA.continuousAt.mul hP)).sub hL').add
    (hR.continuousAt.mul ((continuousAt_const (y:=terminalCoefficient-e)).sub hI))).sub
      hcost.continuousAt

theorem elevation_window (hb₀ : 0 < b₀) (hη : η ∈ Ioo (0:ℝ) 1) (ha : 0 < a)
    (hκ : 0 < κ) (hbase : ∀ z ∈ admissible b₀ a,
      κ ≤ baseScore η a p q e K z + D*projectedScore η z) :
    ∃ τ > 0, ∀ E δ : ℝ, |E-D| < τ → |δ| < τ → ∀ z ∈ admissible b₀ a,
      κ/2 < elevatedScore η a p q e K E δ z := by
  have h : ∀ᶠ v : ℝ × ℝ in 𝓝 (D,0), ∀ z ∈ admissible b₀ a,
      κ/2 < elevatedScore η a p q e K v.1 v.2 z := by
    refine (admissible_compact b₀ a).eventually_forall_of_forall_eventually
      (x₀:=(D,0)) (P:=fun (v : ℝ × ℝ) z => κ/2 < elevatedScore η a p q e K v.1 v.2 z) ?_
    intro z hz
    have hc := elevated_continuous (D:=D) (δ:=0) (p:=p) (q:=q) (e:=e) (K:=K)
      (z:=z) (hb₀.trans_le hz.1.1) hη ha (by norm_num)
    have hzero : κ/2 < elevatedScore η a p q e K D 0 z := by
      rw [no_elevation]
      exact (half_lt_self hκ).trans_le (hbase _ hz)
    exact hc.eventually (lt_mem_nhds hzero)
  obtain ⟨τ,hτ,hs⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨τ,hτ,?_⟩
  intro E δ hE hδ
  exact hs (y:=(E,δ)) (by simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]; exact ⟨hE,hδ⟩)

theorem positive_elevated (hK : 0 ≤ K) (hq : 0 < q) (hb₀ : 0 < b₀)
    (hpay : 2*K+1 ≤ terminalCoefficient*q/2) :
    ∃ ε η₀ a₀ : ℝ, 0 < ε ∧ 0 < η₀ ∧ 0 < a₀ ∧
    ∀ p ∈ Ioc (0:ℝ) q, ∃ κ > 0,
    ∀ η ∈ Ioo (0:ℝ) η₀, ∀ a ∈ Ioc η a₀, ∀ e ∈ Icc (0:ℝ) ε,
    ∀ ζ > 0, ∃ m : ℕ, 0 < m ∧ ∃ τ > 0, ∀ E δ : ℝ, |E-ζ*m| < τ → |δ| < τ →
      ∀ z ∈ admissible b₀ a, κ < elevatedScore η a p q e K E δ z := by
  obtain ⟨ε,u,w,hε,hu,hw,hadj⟩ := positive_all_profiles hK hq hb₀ hpay
  refine ⟨ε,min 1 u,w,hε,by positivity,hw,?_⟩
  intro p hp
  obtain ⟨k,hk,hh⟩ := hadj p hp
  refine ⟨k/2,half_pos hk,?_⟩
  intro η hη a ha e he ζ hζ
  obtain ⟨m,hm,hscore⟩ := hh η ⟨hη.1,hη.2.trans_le (min_le_right _ _)⟩ a ha e he ζ hζ
  exact ⟨m,hm,elevation_window hb₀ ⟨hη.1,hη.2.trans_le (min_le_left _ _)⟩
    (hη.1.trans ha.1) hk hscore⟩

end FreeOrder.Upper.Pooling
end
