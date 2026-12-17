import FreeOrder.Lower.SpliceTest

/-! All choices of scales are made before the sample size, horizon and learner. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model
namespace FreeOrder.Lower.HillKertz

variable {c : ℝ} (hc : 0 < c) (h1 : c < 1)
variable (hr : (∫ x in Ioo (0:ℝ) 1, 1/(c⁻¹-1+x*(1-Real.log x))) = 1)
include hc h1 hr

theorem first_world_uniform :
    ∃ E : ℝ, 0 < E ∧ ∀ {n : ℕ} [NeZero n] {p H : ℝ},
      ∀ hp : p ∈ Icc (0:ℝ) 1, ∀ hH : 0 < H, coordinate c 1 ≤ H → p*H = 1/n →
      let μ := replaceLaw ((curve hc h1).ordinary n) p H
      let P := (curve hc h1).world n hp hH.le
      (∀ m : ℕ, m ≤ n → |(bellman μ)^[m] 0 - continuation hc h1 ((m:ℝ)/n)| ≤
        E*(1/n+1/H)) ∧ (bellman μ)^[n] 0 - c*P.expectedMaximum ≤ E*(1/n+1/H) := by
  let V := coordinate c 1
  let M := ∫ t in (0:ℝ)..V, 1-(curve hc h1).G t
  let J := ∫ s in Ioi 0, intensity hc h1 s ^ 2
  let g := generator hc h1 0
  let A := J/2+g
  let B := V+c*(M+1/2)
  have hV : 0 < V := endpoint_pos hc h1
  have hM : 0 ≤ M := by
    unfold M
    rw [intervalIntegral.integral_of_le hV.le]
    exact integral_nonneg fun t => sub_nonneg.mpr ((curve hc h1).range t).2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hg : 0 < g := generator_positive hc h1 0
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A+B,by positivity,?_⟩
  intro n inst p H hp hH hVH hbase μ P
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hnp : (n:ℝ)*p = 1/H := by
    rw [eq_div_iff hH.ne',mul_assoc,hbase,mul_one_div,div_self hn.ne']
  have hbound : J/(2*n) + n*p*V + g/n + c*((M+1/2)/H) ≤ (A+B)*(1/n+1/H) := by
    rw [hnp]
    have hh : J/(2*n) + (1/H)*V + g/n + c*((M+1/2)/H) = A*(1/n) + B*(1/H) := by
      unfold A B
      ring
    rw [hh]
    linarith only [show 0 ≤ A*(1/H) by positivity,show 0 ≤ B*(1/(n:ℝ)) by positivity]
  constructor
  · intro m hm
    exact (first_world_euler hc h1 hr hm hp hVH hbase).trans
      ((le_add_of_nonneg_right (show 0 ≤ c*((M+1/2)/H) by positivity)).trans hbound)
  exact (first_world_gap hc h1 hr hp hVH hbase).trans hbound

omit hc h1 hr in
lemma scale_sizes {D α V E T w : ℝ} (hα : 0 < α) (hV : 0 < V)
    (hT : 0 < T) (hw : 0 < w)
    (hD : D = max (max (4+2*V) (4/w)) (max (8*E/T) (64*E/(V*α)))) :
    0 < D ∧ 4 ≤ D ∧ 2*V ≤ D ∧ 4 ≤ w*D ∧ 8*E ≤ T*D ∧ 64*E ≤ D*(V*α) := by
  have h₀ : 4+2*V ≤ D := hD ▸ (le_max_left _ _).trans (le_max_left _ _)
  have h₁ : 4/w ≤ D := hD ▸ (le_max_right _ _).trans (le_max_left _ _)
  have h₂ : 8*E/T ≤ D := hD ▸ (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 64*E/(V*α) ≤ D := hD ▸ (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨by linarith,by linarith,by linarith,by rw [mul_comm]; exact (div_le_iff₀ hw).mp h₁,
    by rw [mul_comm T]; exact (div_le_iff₀ hT).mp h₂,(div_le_iff₀ (by positivity)).mp h₃⟩

omit hc h1 hr in
theorem scale_error {E α D V x n H : ℝ} (hx : 1 ≤ x) (hn : 0 < n) (hH : 0 < H)
    (hn' : D*x ≤ n) (hH' : D*x ≤ H) (hV : 0 < V) (hα : 0 < α)
    (hbudget : 64*E ≤ D*(V*α)) :
    E * (1/n+1/H) ≤ V*(α/Real.sqrt x)/32 := by
  have hx0 := zero_lt_one.trans_le hx
  have haux (z : ℝ) (hz : 0 < z) (hz' : D*x ≤ z) : E*(1/z) ≤ V*α/64/x := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hz hx0]
    linarith only [mul_le_mul_of_nonneg_right hbudget hx0.le,
      mul_le_mul_of_nonneg_left hz' (mul_pos hV hα).le]
  have hs : Real.sqrt x ≤ x := by
    nlinarith only [Real.sq_sqrt hx0.le,hx,Real.sqrt_nonneg x,sq_nonneg (Real.sqrt x-1),
      mul_le_mul_of_nonneg_left hx hx0.le]
  rw [mul_add,← mul_div_assoc V α,div_right_comm (V*α)]
  exact (add_le_add (haux n hn hn') (haux H hH hH')).trans
    ((show V*α/64/x + V*α/64/x = V*α/32/x by ring).trans_le
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hx0) hs))

omit hc h1 hr in
theorem collar_choice {V K R : ℝ} (hv : 0 < V) (hk : 0 < K) (hr : 0 < R) :
    ∃ a : ℝ, 0 < a ∧ 4*a ≤ V ∧ 5*a*K ≤ V/32 ∧ 5*a*K^2 ≤ R/4 := by
  let a := min (V/4) (min (V/32/(5*K)) (R/4/(5*K^2)))
  have h₀ : a ≤ V/4 := min_le_left _ _
  have h₁ : a ≤ V/32/(5*K) := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : a ≤ R/4/(5*K^2) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a,by unfold a; positivity,by linarith,?_,?_⟩
  · linarith only [(le_div_iff₀ (by positivity : 0 < 5*K)).mp h₁]
  · linarith only [(le_div_iff₀ (by positivity : 0 < 5*K^2)).mp h₂]

omit hc h1 hr in
theorem amplitude_choice {V K a L R U ρ W : ℝ} (hV : 0 < V) (hK : 0 < K)
    (ha : 0 < a) (hL : 0 < L) (hR : 0 < R) (hU : 0 < U) (hρ : 0 < ρ) (hW : 0 < W) :
    ∃ α : ℝ, 0 < α ∧ R*α^2 ≤ U ∧ W*α^2 ≤ Real.log (1+(ρ/4)^2) ∧
      ∀ k : ℕ, let θ := α / Real.sqrt ((k:ℝ)+1)
        0 < θ ∧ θ ≤ 1/4 ∧ θ*V ≤ a ∧ K*θ ≤ 1 ∧ L*θ ≤ 1/4 := by
  let δ := min (Real.sqrt (U/R)) (min (1/4) (min (a/V) (min (1/K) ((1/4)/L))))
  obtain ⟨α,hα,hαδ,hinfo⟩ := amplitude_exists (by unfold δ; positivity : 0 < δ) hW hρ
  have h₁ := hαδ.trans (min_le_left _ _)
  have h₂ := hαδ.trans (min_le_right _ _)
  have h₃ := h₂.trans (min_le_right _ _)
  have h₄ := h₃.trans (min_le_right _ _)
  refine ⟨α,hα,?_,hinfo,?_⟩
  · rw [mul_comm,← le_div_iff₀ hR]
    exact (pow_le_pow_left₀ hα.le h₁ 2).trans_eq (Real.sq_sqrt (by positivity))
  intro k
  let θ := α/Real.sqrt ((k:ℝ)+1)
  have hs : 1 ≤ Real.sqrt ((k:ℝ)+1) := Real.one_le_sqrt.mpr (by simp)
  have ht : θ ≤ α := div_le_self hα.le hs
  exact ⟨by positivity,ht.trans (h₂.trans (min_le_left _ _)),
    (le_div_iff₀ hV).mp (ht.trans (h₃.trans (min_le_left _ _))),
    by rw [mul_comm]; exact (le_div_iff₀ hK).mp (ht.trans (h₄.trans (min_le_left _ _))),
    by rw [mul_comm]; exact (le_div_iff₀ hL).mp (ht.trans (h₄.trans (min_le_right _ _)))⟩

omit hc h1 hr in
theorem atom_parameters {n : ℕ} [NeZero n] {H θ : ℝ} (hH : 4 ≤ H)
    (hθ : 0 < θ) (ht : θ ≤ 1/4) :
    let p := (1/(n:ℝ))/H
    let q := (1+θ)*p
    p ∈ Ioc (0:ℝ) (1/2) ∧ q ∈ Ioc (0:ℝ) (1/2) ∧ n*p*H = 1 ∧
      p*H = 1/n ∧ q*H = (1+θ)/n := by
  have hH' : 0 < H := by linarith
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  intro p q
  have hnp : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : p ≤ 1/4 := (div_le_div_of_nonneg_right ((div_le_one hn).mpr hnp)
    hH'.le).trans (one_div_le_one_div_of_le (by norm_num) hH)
  have hp' : 0 < p := by unfold p; positivity
  have hmul : p*H = 1/n := div_mul_cancel₀ _ hH'.ne'
  refine ⟨⟨hp',by linarith⟩,⟨by unfold q; positivity,?_⟩,?_,hmul,?_⟩
  · unfold q
    nlinarith
  · rw [mul_assoc,hmul,mul_one_div,div_self hn.ne']
  · unfold q
    rw [mul_assoc,hmul,← mul_div_assoc,mul_one]

def SecondEstimate (hc : 0 < c) (h1 : c < 1) (E : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] {a θ δ q H : ℝ} (B : Splice hc h1 a (1+θ) δ),
    0 < a → 4*a ≤ coordinate c 1 → 0 < θ → θ ≤ 1/4 →
    θ*coordinate c 1 ≤ a → scaleConstant c*θ ≤ 1 →
    ∀ hq : q ∈ Icc (0:ℝ) 1, ∀ hH : 0 < H, 2*coordinate c 1 ≤ H → q*H = (1+θ)/n →
    let ν := replaceLaw (B.shifted.ordinary n) q H
    let Q := B.shifted.world n hq hH.le
    (∀ m : ℕ, m ≤ n →
      |(bellman ν)^[m] 0 - (1+θ)*continuation hc h1 ((m:ℝ)/n)| ≤
        5*a*scaleConstant c*θ + E*(1/n+1/H)) ∧
    (bellman ν)^[n] 0 - c*Q.expectedMaximum ≤
      5*a*(scaleConstant c)^2*θ^2 + E*(1/n+1/H)

end FreeOrder.Lower.HillKertz
end
