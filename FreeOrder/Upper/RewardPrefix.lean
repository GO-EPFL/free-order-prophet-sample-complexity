import FreeOrder.Upper.RewardError

/-! Transfer the cumulative hazard, tilt and expected excess from the
ideal comparison to the actual rule on the tilted prefix. -/
noncomputable section
open Set MeasureTheory FreeOrder.Model FreeOrder.Statistics
open FreeOrder.Upper.Pooling FreeOrder.Upper.Main FreeOrder.Upper.Small.Far
namespace FreeOrder.Upper.Clock.Design
open TimeLaw
variable {l a b θ ε t : ℝ} (D : Design l)
variable {n k : ℕ} {S : Type} [MeasurableSpace S] {T : Fin n → S → ℝ}
  {ν : Fin n → Measure S} [∀ j, IsProbabilityMeasure (ν j)]
  {B : TimeLaw T ν} {P : Instance n} {y : Reservoir n k}
  (H : InspectionBounds B P y a b l θ D.δ D.η D.K (D.amplitude P))
  (hP : ∀ j, ∀ᵐ z ∂P.law j, z ≤ 1) (hT : ∀ j, Measurable (T j))

lemma floor_le (hb : l ≤ b) : D.floor ≤ b*D.η/4 :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb D.hη.1.le) (by norm_num)

lemma prefix_time (ht : t ∈ Icc D.η 1) : 1-t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ (D.hη.1.le.trans ht.1)⟩

include H hP hT in
lemma cumulative_bounds (i : Fin n) (ht : t ∈ Icc D.η 1) :
    let Z := B.run P hP hT a H.meas
    let Y := censored P a
    let X := empiricalPath y a b θ
    |Z.c i+cumulative Z.d i (1-t)-raisedHazard Y i X t| ≤
      intensityError (l/2) D.K*(moment P i)^2 ∧
    Z.c i+cumulative Z.d i (1-t) ≤ D.maxRate*moment P i := by
  intro Z Y X
  have ht' := D.prefix_time ht
  have h := intensity_perturbation P i Z.c B.r Z.d B.ρ hP (half_pos D.hl)
    (empiricalPath_measurable y a θ H.positive)
    (fun _ hu => inspection_path_lower y D.hl H.hb.1 H.mult.1 a hu.1) ht' D.positive_K.le
    (B.cap_cost P hP hT H.meas H.reserve a i) (B.reserve i) (H.reserve i)
    (fun _ hu => H.density_control hP i hu) (Z.hd i)
    (fun _ hu => B.run_rate P hP hT H.meas H.ha H.cap hu (H.relevant hu) i)
  rw [forwardTail_eq _ _ ht'.1,sub_sub_cancel] at h
  exact h

include H hP in
omit [∀ j, IsProbabilityMeasure (ν j)] in
lemma tilt_close (i : Fin n) (hp : 0 < moment P i)
    (he : ε ∈ Icc 0 D.precision) (ha : 2*a ≤ D.floor) (ht : t ∈ Icc D.η 1)
    (hx : ∀ u ∈ Icc D.η 1,
      |empiricalPath y a b (1+D.δ) u - referencePath ((1+D.δ)*b) u| ≤ ε) :
    |B.ρ i (1-t)-1-moment P i *
      idealTilt (actualProfile P i hP hp,(1+D.δ)*b) D.η (D.amplitude P i) t| ≤
      D.tiltError*ε*moment P i := by
  have hδ := D.hδ.1
  have hb : l ≤ (1+D.δ)*b := H.hb.1.trans
    (le_mul_of_one_le_left H.positive.le (by linarith only [hδ]))
  have h₁ := D.floor_le hb
  have h₂ := he.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh := transfer_tilt P i hP hp H.ha (D.hl.trans_le hb)
    ⟨D.hη.1,D.prefix_mem.2⟩ ht (ha.trans h₁) (h₂.trans h₁)
    (empiricalPath_measurable y a (1+D.δ) H.positive) hx (D.amplitude P i)
  rw [H.tilt i t ht,add_sub_cancel_left]
  apply hh.trans
  have hk : 2*|D.amplitude P i| *projectionNorm D.η ≤ D.K :=
    (le_add_of_nonneg_left (div_nonneg (by norm_num : (0:ℝ) ≤ 2/5) D.hl.le)).trans (H.norm i)
  have h₃ := D.scaled_hazard hb he.1 hp.le
  have h₄ := D.scaled_excess hb he.1 hp.le
  have hπ := zero_le_one.trans (projectionNorm_one D.prefix_mem)
  have h₅ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg (abs_nonneg (D.amplitude P i)) hπ)
  have h₆ := mul_le_mul_of_nonneg_right hk
    (mul_nonneg (mul_nonneg (one_div_nonneg.mpr D.floor_pos.le) he.1) hp.le)
  unfold tiltError
  simp only [div_eq_mul_inv] at h₃ h₅ h₆ ⊢
  linarith only [h₃,h₅,h₆]

include H hP hT in
lemma gain_close (i : Fin n) (hp : 0 < moment P i)
    (he : ε ∈ Icc 0 D.precision) (hm : moment P i ≤ ε) (ha : 2*a ≤ D.floor)
    (ht : t ∈ Icc D.η 1)
    (hx : ∀ u ∈ Icc D.η 1, |empiricalPath y a b θ u - referencePath b u| ≤ ε)
    (hx' : ∀ u ∈ Icc D.η 1,
      |empiricalPath y a b (1+D.δ) u - referencePath ((1+D.δ)*b) u| ≤ ε) :
    let Z := B.run P hP hT a H.meas
    let z := (actualProfile P i hP hp,b)
    |B.ρ i (1-t)-1+(Z.c i+cumulative Z.d i (1-t))-B.r i -
       (moment P i*integratedTail z t +
        moment P i*idealTilt (z.1,(1+D.δ)*b) D.η (D.amplitude P i) t-B.r i)| ≤
        D.coeffError*ε*moment P i := by
  intro Z z
  have h₁ := D.tilt_close H hP i hp he ha ht hx'
  have h₂ := (D.cumulative_bounds H hP hT i ht).1
  have hf := D.floor_le H.hb.1
  have he' := he.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : |raisedHazard (censored P a) i (empiricalPath y a b θ) t -
      moment P i*integratedTail z t| ≤ D.tailError*ε*moment P i :=
    (transfer_hazard P i hP hp H.ha H.positive D.hη.1 ht (ha.trans hf) (he'.trans hf)
      (empiricalPath_measurable y a θ H.positive) hx).trans (D.scaled_hazard H.hb.1 he.1 hp.le)
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hp.le)
    (show 0 ≤ intensityError (l/2) D.K by
      have := D.hl; have := D.positive_K; unfold intensityError; positivity)
  dsimp only [z,Z,coeffError] at *
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2,h₄]

end FreeOrder.Upper.Clock.Design
end
