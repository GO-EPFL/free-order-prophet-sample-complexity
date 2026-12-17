import FreeOrder.Certificate.Admissible

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {s : State K}

theorem cutoffSound (hp : Smooth p log) (hc : Reliable c p log)
    {z : Int} {r : K} (hr : 0 ≤ r) (hz : (p.v r)^2 ≤ val z) :
    val (cutoff c z) ≤ r := by
  unfold cutoff
  split
  · rwa [val_zero]
  · dsimp only
    split
    · rename_i ho
      simp only [Bool.and_eq_true,decide_eq_true_eq,above] at ho
      have hv := (hc _ (Nat.le_trans ho.1 (by decide))).v
      have ht := (point (K:=K) z).compareLt (hv.mul hv) ho.2
      rw [pow_two] at hz
      by_contra! h
      have h₀ := hp.anti r _ hr h.le
      exact (hz.trans_lt ht).not_ge (mul_le_mul h₀ h₀ (hp.pos _ (knotNonneg _)) (hp.pos _ hr))
    · rwa [val_zero]

theorem cutoffNonneg (c : Cache) (z : Int) : 0 ≤ cutoff c z := by
  unfold cutoff
  split
  · exact le_rfl
  · dsimp only
    split
    · exact mul_nonneg (by simp) (by decide)
    · exact le_rfl

theorem rootSound (m : Int) {x : K} (hl : 0 ≤ x) (hx : x ≤ val m) :
    0 ≤ (val (root m):K) ∧ x ≤ (val (root m))^2 := by
  unfold root
  dsimp only
  split
  · rename_i ht
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    refine ⟨by simpa using val_mono (K:=K) ht.1,?_⟩
    have h₁ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (Int.cast_le.mpr ht.2 : (↑(m*unit):K) ≤ _) posUnit.le) posUnit.le
    change sqScale (m*unit) ≤ sqScale _ at h₁
    rw [sqScale_mul,sqScale_mul,val_unit,mul_one,← pow_two] at h₁
    exact hx.trans h₁
  · rw [val_add,val_unit]
    have h₀ := hl.trans hx
    constructor
    · positivity
    · linarith only [hx,h₀,sq_nonneg (val m:K)]

theorem complement {a z d t : K} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hz : 0 ≤ z) (hz' : z*z < 1) (ht : 0 ≤ t)
    (hp : (1-z-a*d)^2*(1+z) ≤ (1-a)*(1-z))
    (h : (1-a)/(1-z*z) ≤ t^2) :
    a-z*z ≤ a*(1+z)*(1+t)*d := by
  have hb : 0 < 1-z := by
    apply sub_pos.mpr
    by_contra! h₀
    exact hz'.not_ge (by simpa using (mul_le_mul h₀ h₀ zero_le_one hz))
  have hc : 0 < 1+z := by positivity
  have hr := (div_le_iff₀ (sub_pos.mpr hz')).mp h
  have he : (1-z-a*d)^2 ≤ (t*(1-z))^2 := by
    apply (mul_le_mul_iff_left₀ hc).mp
    calc
      _ ≤ (1-a)*(1-z) := hp
      _ ≤ (t^2*(1-z*z))*(1-z) := mul_le_mul_of_nonneg_right hr hb.le
      _ = _ := by ring
  have he' : 1-z-a*d ≤ t*(1-z) := by
    have h₁ : 0 ≤ t*(1-z) := mul_nonneg ht hb.le
    by_contra! h₀
    have h₂ := mul_lt_mul_of_pos_right h₀ (h₁.trans_lt h₀)
    have h₃ := mul_le_mul_of_nonneg_left h₀.le h₁
    linarith only [he,h₂,h₃]
  apply (mul_le_mul_iff_left₀ hb).mp
  linarith only [hp,mul_le_mul_of_nonneg_left he' (mul_nonneg (mul_nonneg ha hd) hc.le)]

theorem minDSound (hp : Smooth p log) (hs : Admissible p s)
    {a z : B} (ha : a.Holds s.a) (hz : z.Holds (s.z p)) :
    val (minD a z) ≤ s.d p := by
  unfold minD
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have h₀ := hz.mul hz
    have h₁ : s.z p*s.z p < 1 := h₀.compareLt one (by simpa [C,pt] using h.2)
    have hz₀ := hp.pos _ hs.Rn
    have h₂ : 0 < (C 1-z*z).lo := by
      change 0 < 1*unit-(z*z).hi
      rw [one_mul]
      exact sub_pos.mpr h.2
    have h₃ := (one.sub ha).mul ((one.sub h₀).flip h₂)
    rw [← div_eq_mul_one_div] at h₃
    have hc := div_nonneg (sub_nonneg.mpr hs.aMax) (sub_nonneg.mpr h₁.le)
    obtain ⟨ht,ht'⟩ := rootSound _ hc h₃.2
    have hden := (ha.mul (one.add hz)).mul (one.add (point (root ((C 1-a)*(C 1-z*z).flip).hi)))
    have h₄ := complement hs.ap.le hs.dNonneg hz₀ h₁ ht hs.comp ht'
    split
    · rename_i hu
      have hlow := (ha.sub h₀).mul (hden.flip hu)
      rw [← div_eq_mul_one_div] at hlow
      have he := (positiveVal (K:=K) hu).trans_le hden.1
      exact hlow.1.trans ((div_le_iff₀ he).mpr (by rwa [mul_comm (s.d p)]))
    · rw [val_zero]
      exact hs.dNonneg
  · rw [val_zero]
    exact hs.dNonneg

end Cert.Large
