import FreeOrder.Upper.RateGrid

/-! Relative control of a scale change in soft deletion. Beyond twice
the higher cutoff the tails coincide. Inside this interval, the loss is
at most the total mass times twice the relative cutoff change. -/
noncomputable section
open Set Filter MeasureTheory FreeOrder.Model FreeOrder.Statistics
namespace FreeOrder.Upper.Pooling
variable {N : ℝ → ℝ} {a b l r : ℝ}

lemma above_mean (N : ℝ → ℝ) (a x : ℝ) (ha : 0 ≤ a) :
    a * censor N a x = ∫ t in Ioc a (2*a), N (max x t) := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a:=1) (b:=2)
    (fun t => N (max x t)) a
  rw [smul_eq_mul,intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    one_mul,intervalIntegral.integral_of_le (by linarith : a ≤ 2*a)] at h
  exact h

lemma censor_order (hn : ∀ t, 0 ≤ N t) (hm : Antitone N) (hab : a ≤ b) (x : ℝ) :
    censor N b x ≤ censor N a x := by
  apply integral_mono_ae (censor_integrand hn hm _ _) (censor_integrand hn hm _ _)
  filter_upwards [show ∀ᵐ t ∂cutoffLaw, t ∈ Ioc (1:ℝ) 2 from
    ae_restrict_mem measurableSet_Ioc] with t ht
  exact hm (max_le_max le_rfl (mul_le_mul_of_nonneg_left hab (zero_le_one.trans ht.1.le)))

lemma relative_cutoff_loss (hn : ∀ t, 0 ≤ N t) (hm : Antitone N) (ha : 0 ≤ a)
    (hab : a ≤ b) {x : ℝ} (hx : 0 ≤ x) :
    b*(censor N a x - censor N b x) ≤ 2*N 0*(b-a) := by
  let f := fun t => N (max x t)
  have hfi (u v : ℝ) : IntegrableOn f (Ioc u v) := by
    apply Integrable.of_bound (hm.measurable.comp (measurable_const.max measurable_id)).aestronglyMeasurable
      (N 0)
    filter_upwards with t
    change ‖N (max x t)‖ ≤ N 0
    rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
    exact hm (hx.trans (le_max_left _ _))
  have hfb := ha.trans hab
  have hsum := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl b)) measurableSet_Ioc
    (hfi a b) (hfi b (2*b))
  rw [Ioc_union_Ioc_eq_Ioc hab (by linarith : b ≤ 2*b)] at hsum
  have hl : a*censor N a x ≤ (∫ t in Ioc a b, f t) + b*censor N b x := by
    rw [above_mean N a x ha,above_mean N b x hfb]
    refine le_trans ?_ hsum.le
    apply setIntegral_mono_set (s := Ioc a (2*a)) (hfi a (2*b)) (Filter.Eventually.of_forall
      fun t => hn (max x t))
    exact Filter.Eventually.of_forall fun _ ht => ⟨ht.1,ht.2.trans (by linarith)⟩
  have hu := setIntegral_mono_on (hfi a b) (integrable_const (N 0)) measurableSet_Ioc
    (fun t _ => hm (show 0 ≤ max x t from hx.trans (le_max_left _ _)))
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul] at hu
  have h₀ := (censor_dom hn hm a x).trans (hm hx)
  linarith only [hl,hu,mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hab)]

theorem cutoff_distance (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (ha : 0 ≤ a) (hab : a ≤ b) :
    tailDistance (censor N a) (censor N b) ≤ 4*N 0*(b-a) := by
  rcases hab.eq_or_lt with he|he
  · subst a; simp [tailDistance]
  have hb := ha.trans_lt he
  have h₁ := censor_integrable hN hn hm a
  have h₂ := censor_integrable hN hn hm b
  have hI : IntegrableOn (fun t => |censor N a t - censor N b t|) (Ioi 0) := (h₁.sub h₂).abs
  have htail : (∫ t in Ioi (2*b), |censor N a t - censor N b t|) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have h : 2*b ≤ t := le_of_lt ht
    rw [censor_unchanged N ha (by linarith : 2*a ≤ t),censor_unchanged N hb.le h,
      sub_self,abs_zero]
  have hb' : 0 ≤ 2*b := by positivity
  rw [tailDistance,split_tail _ hI le_rfl hb',htail,zero_add]
  let K := 2*N 0*(b-a)/b
  have hmax : (∫ t in Ioc 0 (2*b), |censor N a t - censor N b t|) ≤ ∫ _ in Ioc 0 (2*b), K := by
    apply setIntegral_mono_on (hI.mono_set Ioc_subset_Ioi_self) (integrable_const _) measurableSet_Ioc
    intro t ht
    unfold K
    rw [abs_of_nonneg (sub_nonneg.mpr (censor_order hn hm hab _)),
      le_div_iff₀ hb,mul_comm]
    exact relative_cutoff_loss hn hm ha hab ht.1.le
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hb',smul_eq_mul] at hmax
  refine hmax.trans_eq ?_
  unfold K
  field_simp
  ring

theorem cutoff_variation (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (hl : 0 < l) (hlr : l ≤ r) (ha : 0 ≤ a) (hab : a ≤ b) :
    |minimized (censor N a) l r - minimized (censor N b) l r| ≤ 8*N 0*(b-a) := by
  have hC : 1+Cert.IID.Scalar.fraction ≤ 2 := by
    linarith only [Cert.IID.Scalar.fractionBounds.2]
  have h := minimum_transfer (censor_integrable hN hn hm a) (censor_nonneg hn a)
    (censor_antitone hn hm a).measurable (censor_integrable hN hn hm b) (censor_nonneg hn b)
    (censor_antitone hn hm b).measurable hl hlr
  refine h.trans ((mul_le_mul hC (cutoff_distance hN hn hm ha hab)
    (integral_nonneg (fun _ => abs_nonneg _)) (by norm_num)).trans_eq ?_)
  ring

variable {A e K : ℝ}

/-- Keep 1/k in the fixed-point equation, so that absolute accuracy
at the scale of 1/k is adequate even for a tiny initial surplus. -/
theorem shifted_root (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (hl : 0 < l) (hlr : l ≤ r) (hA : 0 < A) (he : 0 < e)
    (hs : 2*A*(minimized N l r + e) ≤ 1)
    (hprice : let t := minimized N l r + e
      t + cutoffCost l * (2*A*t) * (2*A*t + Real.sqrt t) ≤ 2*t) :
    ∃ x ∈ Icc 0 (2*A*(minimized N l r + e)), x = A*(minimized (censor N x) l r + e) := by
  let F := fun x => minimized (censor N x) l r + e
  have hz : F 0 = minimized N l r + e := by
    unfold F
    rw [censor_zero_minimum hN hn hm hl hlr]
  have ht : 0 < F 0 := hz.symm ▸ add_pos (minimized_positive hN hn hm hl hlr) he
  have hc : ContinuousOn F (Icc (0:ℝ) 1) :=
    ((minimized_continuous hN hn hm hl hlr).add continuous_const).continuousOn
  have hu : F (2*A*F 0) ≤ 2*F 0 := by
    rw [hz]
    let t := minimized N l r + e
    have hp : 0 < t := ht.trans_eq hz
    have hq := minimized_censor_price hN hn hm hl hlr (show 0 ≤ 2*A*t by positivity)
    have h₁ : Real.sqrt (minimized N l r) ≤ Real.sqrt t :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right he.le)
    have h₂ : 0 ≤ cutoffCost l * (2*A*t) := by unfold cutoffCost; positivity
    change minimized (censor N (2*A*t)) l r + e ≤ 2*t
    change t + cutoffCost l * (2*A*t) * (2*A*t + Real.sqrt t) ≤ 2*t at hprice
    have ht' : t = minimized N l r + e := rfl
    linarith only [hprice,hq,mul_le_mul_of_nonneg_left h₁ h₂,ht']
  obtain ⟨x,hx,hx'⟩ := Selector.crossing_exists hA hc ht (hz.symm ▸ hs) hu
  rw [hz] at hx
  exact ⟨x,hx,sub_eq_zero.mp hx'⟩

theorem mesh_crossing {F f : ℝ → ℝ} {x : ℝ} {m : ℕ}
    (hA : 0 < A) (hK : 0 ≤ K) (hm : 0 < (m:ℝ))
    (hx : x ∈ Icc (0:ℝ) 1) (hroot : x = A*(F x + e))
    (hLip : ∀ a ∈ Icc 0 x, |F a - F x| ≤ K*(x-a))
    (hgrid : (1+A*K)*(1/m) ≤ A*e/16)
    (happrox : ∀ i : ℕ, i ≤ m → |f (i/m) - F (i/m)| ≤ e/16) :
    ∃ i : ℕ, i ≤ m ∧ (i:ℝ)/m ≤ x ∧ |(i:ℝ)/m - A*(f (i/m)+e)| ≤ A*e/8 := by
  let i := ⌊x*m⌋₊
  have hx₀ := hx.1
  have hlow : (i:ℝ) ≤ x*m := Nat.floor_le (by positivity)
  have hi : i ≤ m := by
    exact_mod_cast (hlow.trans (mul_le_of_le_one_left hm.le hx.2))
  have hg : (i:ℝ)/m ≤ x := (div_le_iff₀ hm).mpr hlow
  have hdist : x-(i:ℝ)/m ≤ 1/m := by
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hm]
    linarith only [show x*m < (i:ℝ)+1 from Nat.lt_floor_add_one _]
  have h₁ := hLip _ ⟨by positivity,hg⟩
  have h₂ := happrox i hi
  refine ⟨i,hi,hg,?_⟩
  have h₃ := (mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 1+A*K)).trans hgrid
  obtain ⟨hl,hu⟩ := abs_le.mp h₁
  obtain ⟨hl',hu'⟩ := abs_le.mp h₂
  apply abs_le.mpr
  constructor <;> linarith only [hroot,hg,h₃,mul_le_mul_of_nonneg_left hl hA.le,
    mul_le_mul_of_nonneg_left hu hA.le,mul_le_mul_of_nonneg_left hl' hA.le,
    mul_le_mul_of_nonneg_left hu' hA.le]


theorem numerical_cutoff {M : ℕ} {f : ℝ → ℝ}
    (hN : IntegrableOn N (Ioi 0)) (hn : ∀ t, 0 ≤ N t)
    (hm : Antitone N) (hl : 0 < l) (hlr : l ≤ r) (hA : 0 < A) (he : 0 < e)
    (hM : 0 < (M:ℝ)) (hsize : N 0 ≤ K)
    (hgrid : (1+A*(8*K))*(1/M) ≤ A*e/16)
    (happrox : ∀ i : ℕ, i ≤ M → |f (i/M) - minimized (censor N (i/M)) l r| ≤ e/16)
    (hs : 2*A*(minimized N l r + e) ≤ 1)
    (hprice : let t := minimized N l r + e
      t + cutoffCost l * (2*A*t) * (2*A*t + Real.sqrt t) ≤ 2*t) :
    ∃ i : ℕ, i ≤ M ∧ (i:ℝ)/M ≤ 2*A*(minimized N l r + e) ∧
      |(i:ℝ)/M - A*(f (i/M) + e)| ≤ A*e/8 ∧
      ∀ j : ℕ, j ≤ M → |(j:ℝ)/M - A*(f (j/M) + e)| ≤ A*e/8 → i ≤ j := by
  obtain ⟨x,hx,hroot⟩ := shifted_root hN hn hm hl hlr hA he hs hprice
  have hK := (hn 0).trans hsize
  have hLip (a : ℝ) (ha : a ∈ Icc 0 x) :
      |minimized (censor N a) l r - minimized (censor N x) l r| ≤ 8*K*(x-a) :=
    (cutoff_variation hN hn hm hl hlr ha.1 ha.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (by norm_num))
        (sub_nonneg.mpr ha.2))
  obtain ⟨i,hi,hix,hi'⟩ := mesh_crossing (F := fun y => minimized (censor N y) l r)
    hA (by positivity) hM ⟨hx.1,hx.2.trans hs⟩ hroot hLip hgrid happrox
  let p := fun j : ℕ => j ≤ M ∧ |(j:ℝ)/M - A*(f (j/M) + e)| ≤ A*e/8
  have hex : ∃ j, p j := ⟨i,hi,hi'⟩
  have hbest := Nat.find_spec hex
  have hle : Nat.find hex ≤ i := Nat.find_min' hex ⟨hi,hi'⟩
  exact ⟨Nat.find hex,hbest.1,(div_le_div_of_nonneg_right (Nat.cast_le.mpr hle)
    hM.le).trans (hix.trans hx.2),hbest.2,fun j hj hj' => Nat.find_min' hex ⟨hj,hj'⟩⟩

theorem root_accuracy {a f F : ℝ} (hA : 0 < A) (he : 0 < e) (hf : 0 ≤ F)
    (hpass : |a-A*(f+e)| ≤ A*e/8) (hobj : |f-F| ≤ e/8) :
    0 < a ∧ |a-A*(F+e)| ≤ A*e/4 ∧ F/a ≤ 1/A := by
  have h := (abs_le.mp hpass)
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hobj).1 hA.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hobj).2 hA.le
  have ha : 0 < a := by linarith only [h.1,h₁,mul_pos hA he,mul_nonneg hA.le hf]
  refine ⟨ha,abs_le.mpr ⟨by linarith only [h.1,h₁],by linarith only [h.2,h₂]⟩,?_⟩
  rw [div_le_div_iff₀ ha hA]
  linarith only [h.1,h₁,mul_pos hA he]

end FreeOrder.Upper.Pooling
end
