import FreeOrder.Upper.BottomNearEstimate

/-! Choose a band, a calibration window, and then a smaller pilot
tolerance. These choices precede all horizons and all sample sizes. -/
open MeasureTheory Set FreeOrder.Model FreeOrder.Upper.Bottom FreeOrder.Upper.Grouping
  FreeOrder.Upper.Ranks FreeOrder.Statistics FreeOrder.Upper.Pooling
  FreeOrder.Upper.Clock FreeOrder.Upper.Main FreeOrder.Upper.Clock.TimeLaw
open scoped Classical
noncomputable section
namespace FreeOrder.Upper.Small.Near

variable {n m : ℕ} {l K τ : ℝ}

def coefficient (l k : ℝ) := productError (l/2) k + 3/l

structure Scale (G : Design l) (K τ : ℝ) where
  x : ℝ
  u : ℝ
  d : ℝ
  r : ℝ
  e : ℝ
  J : ℝ
  hd : 0 < d
  hx : 0 < x
  hxu : x < u
  hu : 2*u < l
  hr : 0 < r
  he : 0 < e
  hK : K ≤ J
  hJ : 1 ≤ J
  sq : 2*(coefficient l G.K)^2 ≤ J
  small : e ≤ r
  window : r ≤ G.δ
  limits : r ≤ G.τ
  local_bound : r ≤ τ
  interior : e < 4*l
  pilot : e ≤ 1/4000000
  mass : 6*e ≤ (1/8000000:ℝ)^2
  cut : 2*G.A*e ≤ 1/4000000
  center : coefficient l G.K*(7*e) ≤ slope x d*r/2
  band : ∀ {n : ℕ} (P : Instance n), (∀ i, ∀ᵐ y ∂P.law i, y ≤ 1) →
    P.totalFirstMoment ≤ 6 → ∀ b ≥ l, objective P.tailCount b ≤ 7*e →
      d ≤ ∑ i, (P.law i).real (Icc x u)

lemma coefficient_pos (G : Design l) : 0 < coefficient l G.K := by
  have := G.hl
  have := G.positive_K
  unfold coefficient productError intensityError
  positivity

lemma scale_exists (G : Design l) (K : ℝ) (ht : 0 < τ) : Nonempty (Scale G K τ) := by
  obtain ⟨x,u,d,f,hx,hxu,hu,hd,hf,hband⟩ := fixed_band G.hl 6
  let r := min G.δ (min G.τ τ)
  have hr := lt_min G.hδ.1 (lt_min G.hτ ht)
  have hC := coefficient_pos G
  have hc := slope_pos hx hd
  have hl := G.hl
  have hA := G.hA
  let e := min r (min (2*l) (min (1/4000000) (min ((1/8000000:ℝ)^2/6)
    (min (1/4000000/(2*G.A)) (min (slope x d*r/2/(7*coefficient l G.K)) (f/7))))))
  have he : 0 < e := by unfold e r; positivity
  have h := (le_min_iff.mp (show e ≤ min r (min (2*l) (min (1/4000000) (min ((1/8000000:ℝ)^2/6)
    (min (1/4000000/(2*G.A)) (min (slope x d*r/2/(7*coefficient l G.K)) (f/7)))))) from le_rfl))
  obtain ⟨hr',hl',hp,hm,ha,hs,hf'⟩ := show e ≤ r ∧ e ≤ 2*l ∧ e ≤ 1/4000000 ∧
      e ≤ (1/8000000:ℝ)^2/6 ∧ e ≤ 1/4000000/(2*G.A) ∧
      e ≤ slope x d*r/2/(7*coefficient l G.K) ∧ e ≤ f/7 by
    simpa only [le_min_iff] using h
  refine ⟨⟨x,u,d,r,e,max K (max 1 (2*(coefficient l G.K)^2)),hd,hx,hxu,hu,hr,he,
    le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans
      (le_max_right _ _),hr',min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _),by linarith only [hl',hl],hp,
      by linarith only [hm],?_,?_,?_⟩⟩
  · rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp ha
  · have hm := (le_div_iff₀ (by positivity : 0 < 7*coefficient l G.K)).mp hs
    linarith only [hm]
  intro n P hP hS b hb hobj
  exact hband n P hP hS b hb (hobj.trans (by linarith only [hf']))

namespace Scale
variable {G : Design l} (R : Scale G K τ)
def radius (P : Instance n) (y : Reservoir n m) :=
  coefficient l G.K*(pilotError P y + energy P)

lemma radius_small (P : Instance n) (y : Reservoir n m) (hP : P.totalFirstMoment ≤ 6)
    (hμ : ∀ i, moment P i ≤ R.e) (hD : pilotError P y ≤ R.e) :
    radius (G:=G) P y ≤ slope R.x R.d*R.r/2 :=
  (mul_le_mul_of_nonneg_left ((add_le_add hD (energy_le P hP R.he.le hμ)).trans_eq
    (by ring : R.e+6*R.e = 7*R.e)) (coefficient_pos G).le).trans R.center

lemma radius_sq (P : Instance n) (y : Reservoir n m) :
    radius (G:=G) P y ^2 ≤ R.J*((pilotError P y)^2 + (energy P)^2) := by
  unfold radius
  rw [mul_pow]
  have hs : (pilotError P y + energy P)^2 ≤ 2*((pilotError P y)^2+(energy P)^2) := by
    linarith only [sq_nonneg (pilotError P y-energy P)]
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
  rw [← mul_assoc,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right R.sq (by positivity)

lemma radius_le (P : Instance n) (y : Reservoir n m) :
    productError (l/2) G.K*squareMass P + 3*pilotError P y/l ≤ radius (G:=G) P y := by
  have hl := G.hl
  have hK := G.positive_K
  have hD : 0 ≤ pilotError P y := integral_nonneg fun _ => abs_nonneg _
  have hp : 0 ≤ productError (l/2) G.K := by unfold productError intensityError; positivity
  change productError (l/2) G.K*energy P + 3*pilotError P y/l ≤ _
  unfold radius coefficient
  linarith only [mul_nonneg hp hD,mul_nonneg (show 0 ≤ 3/l by positivity) (energy_nonneg P),
    show 3*pilotError P y/l = 3/l*pilotError P y by ring]

end Scale
end FreeOrder.Upper.Small.Near
end
