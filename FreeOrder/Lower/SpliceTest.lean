import FreeOrder.Lower.ConcreteTest

/-! The likelihood and decision test specialized to the two ordinary
root laws with a common high atom. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model
open scoped Classical
namespace FreeOrder.Lower.HillKertz

variable {c : ℝ} {hc : 0 < c} {h1 : c < 1}
    {n k : ℕ} [NeZero n] {p q H a θ L α : ℝ}

def lowMass (hc : 0 < c) (h1 : c < 1) :=
  (curve hc h1).G (coordinate c 1/16)/2

def infoCost (hc : 0 < c) (h1 : c < 1) (a L : ℝ) :=
  -Real.log ((curve hc h1).G a)*(4*L)^2+2

theorem lowMass_pos (hc : 0 < c) (h1 : c < 1) : 0 < lowMass hc h1 :=
  half_pos (G_positive hc h1 (div_pos (endpoint_pos hc h1) (by norm_num)))

theorem infoCost_pos (hc : 0 < c) (h1 : c < 1) (ha : 0 < a) (L : ℝ) :
    0 < infoCost hc h1 a L := by
  have h := Real.log_nonpos (G_positive hc h1 ha).le ((curve hc h1).range a).2
  exact add_pos_of_nonneg_of_pos (mul_nonneg (neg_nonneg.mpr h) (sq_nonneg _)) (by norm_num)

theorem ordinary_replaced_floor (hc : 0 < c) (h1 : c < 1) (n : ℕ) [NeZero n]
    (hp : p ≤ 1/2) (H : ℝ) :
    ENNReal.ofReal ((floorSlope c/4)/n) • volume.restrict (Ioc 0 (coordinate c 1)) ≤
      replaceLaw ((curve hc h1).ordinary n) p H := by
  have h := (curve hc h1).replacement_density n (endpoint_pos hc h1).le
    (floor_pos hc h1).le (fun _ hx => curve_deriv hc h1 hx)
    (fun _ hx => derivative_floor hc h1 hx) (by linarith : p ≤ 1) (H:=H)
  have hl : (floorSlope c/4)/n ≤ (1-p)*(floorSlope c/n) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    nlinarith only [mul_le_mul_of_nonneg_right hp (floor_pos hc h1).le,floor_pos hc h1]
  apply le_trans _ h
  intro S
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hl) _

theorem splice_test (B : Splice hc h1 a (1+θ) (L*θ))
    (ha : 0 < a) (haV : 2*a ≤ coordinate c 1)
    (hH : 4 ≤ H) (hVH : coordinate c 1 < H)
    (hp : p ∈ Ioc (0:ℝ) (1/2)) (hq : q ∈ Ioc (0:ℝ) (1/2))
    (hbase : (n:ℝ)*p*H = 1) (hscaled : q = (1+θ)*p)
    (hα : 0 < α) (heq : θ = α/Real.sqrt ((k:ℝ)+1)) (ht : θ ≤ 1/4)
    (hinfo : infoCost hc h1 a L * α^2 ≤ Real.log (1+(lowMass hc h1/4)^2))
    {l u ε : ℝ} (hε : 0 < ε) (hl : 0 < l) (hlu : l < u) (hu : u < 1)
    (hv : ∀ t ∈ Icc l u, continuation hc h1 t ∈ Icc (coordinate c 1/4) (coordinate c 1/2))
    (hn : 4 ≤ (u-l)*n) :
    let V := coordinate c 1
    let P := (curve hc h1).world n (p:=p) ⟨hp.1.le,by linarith [hp.2]⟩
      ((endpoint_pos hc h1).trans hVH).le
    let Q := B.shifted.world n (p:=q) ⟨hq.1.le,by linarith [hq.2]⟩
      ((endpoint_pos hc h1).trans hVH).le
    let μ := replaceLaw ((curve hc h1).ordinary n) p H
    let ν := replaceLaw (B.shifted.ordinary n) q H
    (∀ m : ℕ, m ≤ n → |(bellman μ)^[m] 0 - continuation hc h1 (m/n)| ≤ V*θ/16) →
    (∀ m : ℕ, m ≤ n → |(bellman ν)^[m] 0 - (1+θ)*continuation hc h1 (m/n)| ≤ V*θ/16) →
    ((bellman μ)^[n] 0 - c*P.expectedMaximum) +
      ((bellman ν)^[n] 0 - c*Q.expectedMaximum) + ε/(k+1)*(V+2+(V+2)) ≤
       min ((V/16)*(lowMass hc h1/2))
         (((u-l)/2)*(floorSlope c/4)*lowMass hc h1*(V/8)^2*α^2/16) / (k+1) →
    P.HasPositiveFiniteMaximum ∧ Q.HasPositiveFiniteMaximum ∧
    (∀ i, ∀ᵐ x ∂P.law i, x ≤ H) ∧ (∀ i, ∀ᵐ x ∂Q.law i, x ≤ H) ∧
    ∀ A : Learner n k, A.expectedReward P ≤ (c - ε / (k+1)) * P.expectedMaximum ∨
      A.expectedReward Q ≤ (c - ε / (k+1)) * Q.expectedMaximum := by
  intro V P Q μ ν h₀ h₁ hcost
  have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hp' : p ∈ Icc (0:ℝ) 1 := ⟨hp.1.le,by linarith [hp.2]⟩
  have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨hq.1,by linarith [hq.2]⟩
  have hθ : 0 < θ := heq.symm ▸ (by positivity : 0 < α/Real.sqrt ((k:ℝ)+1))
  have hV : 0 < V := endpoint_pos hc h1
  have hqH : (n:ℝ)*q*H = 1+θ := by
    rw [hscaled,show (n:ℝ)*((1+θ)*p)*H = (1+θ)*(n*p*H) by ring,hbase,mul_one]
  obtain ⟨hP,hPM⟩ := (curve hc h1).world_size n hp' hV.le hH hVH.le hbase (by norm_num)
  obtain ⟨hQ,hQM⟩ := B.shifted.world_size n (Ioo_subset_Icc_self hq') hV.le hH hVH.le
    hqH (by constructor <;> linarith)
  haveI hμ : IsProbabilityMeasure μ := replaceLaw_probability hp'
  haveI hν : IsProbabilityMeasure ν := replaceLaw_probability (Ioo_subset_Icc_self hq')
  have hpH : (n:ℝ)*p ≤ 1/2 := by
    have := mul_le_mul_of_nonneg_left hH (mul_nonneg hn0.le hp.1.le)
    linarith only [this,hbase]
  have hlow : lowMass hc h1 ≤ P.valuesLaw.real {x | ∀ i, x i ≤ V/16} := by
    apply replaced_low_event P (μ := (curve hc h1).ordinary n) (H := H) (fun _ => rfl) hp'
      (by change V < H at hVH; linarith) hpH
    exact ((curve hc h1).powered_cdf n _).symm.le
  have hinfo' := B.replacedLikelihood n ha haV hVH hp' hq'
  have hhh : (-Real.log ((curve hc h1).G a)/n)*(4*(L*θ))^2 + (p-q)^2/(q*(1-q)) ≤
      infoCost hc h1 a L * (α/Real.sqrt ((k:ℝ)+1))^2/n := by
    rw [← heq]
    apply le_trans (add_le_add le_rfl (atom_cost hp.1 hq.2 hθ.le hscaled hn0 (by linarith)))
    unfold infoCost
    exact le_of_eq (by ring)
  refine ⟨hP,hQ,(curve hc h1).world_bounded n hp' (hV.trans hVH).le hVH.le,
    B.shifted.world_bounded n (Ioo_subset_Icc_self hq') (hV.trans hVH).le hVH.le,?_⟩
  refine actual_window_test (k:=k) P Q hP hQ (μ:=μ) (ν:=ν) (fun _ => rfl) (fun _ => rfl)
    hV (lowMass_pos hc h1) (by exact div_pos (floor_pos hc h1) (by norm_num : (0:ℝ) < 4))
    hα hε hl hlu hu hv hn (heq ▸ ht) hlow ?_ (heq ▸ h₀) (heq ▸ h₁) hinfo'
    (info_of_scale hn0 hhh hinfo) (add_le_add hPM hQM) hcost
  intro m hm
  rcases Set.mem_insert_iff.mp hm with rfl|hm
  · exact ordinary_replaced_floor hc h1 n hp.2 H
  rw [Set.mem_singleton_iff.mp hm]
  exact B.replacedDensity n hq.2

end FreeOrder.Lower.HillKertz
end
