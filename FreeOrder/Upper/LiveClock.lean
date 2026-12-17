import FreeOrder.Upper.Reserved
import FreeOrder.Upper.CensoredProduct
import FreeOrder.Upper.ThresholdLoss
import FreeOrder.Upper.CapLift

/-! A three-block plan on a time seed and a fresh deletion mark. The
initial block accepts caps, the last block accepts positive values,
and the main block uses the censored value and a strict threshold. -/
noncomputable section
open MeasureTheory Set FreeOrder.Model FreeOrder.Statistics
open scoped Classical
namespace FreeOrder.Upper.Clock
open FreeOrder.Upper.Pooling
variable {n : ℕ} {S : Type} [MeasurableSpace S]

def live (a : ℝ) (w : ℝ → ℝ) (t u x : ℝ) : Prop :=
  1 ≤ x ∨ (0 < x ∧ (1 < t ∨ (0 ≤ t ∧ w t < retain a (u,x))))

def placement (T : Fin n → S → ℝ) (hT : ∀ i, Measurable (T i))
    (a : ℝ) (w : ℝ → ℝ) (hw : Measurable w) : Local n (S × ℝ) where
  time i s := T i s.1
  meas i := (hT i).comp measurable_fst
  take i := {z | live a w (T i z.1.1) z.1.2 z.2}
  mtake i := by
    have ht : Measurable (fun z : (S × ℝ) × ℝ => T i z.1.1) :=
      (hT i).comp (measurable_fst.comp measurable_fst)
    have hc := (measurable_retain a).comp
      ((measurable_snd.comp (measurable_fst : Measurable (Prod.fst : (S × ℝ) × ℝ → S × ℝ))).prodMk
        measurable_snd)
    exact (measurableSet_le measurable_const measurable_snd).union
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_const ht).union ((measurableSet_le measurable_const ht).inter
          (measurableSet_lt (hw.comp ht) hc))))

theorem takes_cap (T : Fin n → S → ℝ) (hT : ∀ i, Measurable (T i))
    (a : ℝ) (w : ℝ → ℝ) (hw : Measurable w) :
    (placement T hT a w hw).schedule.plan.TakesCap 1 := fun _ _ _ h => Or.inl h

theorem live_early (a : ℝ) (w : ℝ → ℝ) (u x : ℝ) :
    live a w (-1) u x ↔ 1 ≤ x := by norm_num [live]

theorem live_late (a : ℝ) (w : ℝ → ℝ) (u x : ℝ) :
    live a w 2 u x ↔ 0 < x := by
  norm_num [live]
  exact fun h => zero_lt_one.trans_le h

theorem live_main {a u t x : ℝ} {w : ℝ → ℝ}
    (ha : 0 ≤ a) (hcap : 2*a < 1) (hu : u ∈ Ioc (1:ℝ) 2)
    (ht : t ∈ Icc (0:ℝ) 1) (hw : w t ∈ Ico (0:ℝ) 1) :
    live a w t u x ↔ w t < retain a (u,x) := by
  simp only [live,not_lt.mpr ht.2,ht.1,true_and,false_or]
  constructor
  · rintro (hx|⟨_,h⟩)
    · have hux := ((mul_le_mul_of_nonneg_right hu.2 ha).trans_lt hcap).trans_le hx
      simp only [retain,if_pos hux]
      exact hw.2.trans_le hx
    exact h
  · intro h
    refine Or.inr ⟨?_,h⟩
    unfold retain at h
    split at h
    · exact hw.1.trans_lt h
    exact (not_lt.mpr hw.1 h).elim

variable (P : Instance n) (i : Fin n)
def paid (x : ℝ) := ∫ y, (Ioi x).indicator id y ∂P.law i

theorem paid_identity (hP : Integrable id (P.law i)) (x v : ℝ) :
    paid P i x - tail P x i * v =
      ∫ y, (if x < y then y-v else 0) ∂P.law i := by
  have h := integral_indicator_const (μ:=P.law i) v (measurableSet_Ioi (a:=x))
  rw [smul_eq_mul] at h
  unfold paid tail
  rw [← h,← integral_sub (hP.indicator measurableSet_Ioi)
    ((integrable_const v).indicator measurableSet_Ioi)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Set.indicator_apply,mem_Ioi,id_eq]
  split <;> simp

theorem paid_loss (hP : Integrable id (P.law i)) (x v : ℝ) :
    excess P i v - (paid P i x - tail P x i * v) =
      ∫ y, actionLoss v x y ∂P.law i := by
  have hi : Integrable (fun y => if x < y then y-v else 0) (P.law i) := by
    have h := (hP.sub (integrable_const v)).indicator (measurableSet_Ioi (a:=x))
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Set.indicator_apply,mem_Ioi,Pi.sub_apply,id_eq]
  have hh : Integrable (fun y => max (y-v) 0) (P.law i) :=
    (hP.sub (integrable_const v)).sup (integrable_const _)
  rw [paid_identity P i hP,excess,← integral_sub hh hi]
  rfl

def bill (a : ℝ) (w : ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ z, {z : ℝ × ℝ | live a w t z.1 z.2}.indicator (fun z => f z.2) z ∂cutoffLaw.prod (P.law i)

theorem bill_main {a t : ℝ} {w : ℝ → ℝ}
    (ha : 0 ≤ a) (hcap : 2*a < 1) (ht : t ∈ Icc (0:ℝ) 1) (hw : w t ∈ Ico (0:ℝ) 1)
    (f : ℝ → ℝ) (hf : Measurable f) :
    bill P i a w f t = ∫ x, (Ioi (w t)).indicator f x ∂(censored P a).law i := by
  change _ = ∫ x, (Ioi (w t)).indicator f x ∂(cutoffLaw.prod (P.law i)).map (retain a)
  rw [integral_map (measurable_retain a).aemeasurable
    (hf.indicator measurableSet_Ioi).aestronglyMeasurable]
  apply integral_congr_ae
  have hu : ∀ᵐ z ∂cutoffLaw.prod (P.law i), z.1 ∈ Ioc (1:ℝ) 2 :=
    measurePreserving_fst.quasiMeasurePreserving.ae
      (show ∀ᵐ u ∂cutoffLaw, u ∈ Ioc (1:ℝ) 2 from ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hu] with z hz
  simp only [Set.indicator_apply,Set.mem_setOf_eq,mem_Ioi,live_main ha hcap hz ht hw]
  change (if w t < retain a z then f z.2 else 0) = _
  split
  · rename_i h
    unfold retain at *
    split at h
    · rename_i hh
      rw [if_pos hh]
    exact (not_lt.mpr hw.1 h).elim
  rfl

theorem bill_early (a : ℝ) (w : ℝ → ℝ) (f : ℝ → ℝ) :
    bill P i a w f (-1) = ∫ x, (Ici (1:ℝ)).indicator f x ∂P.law i := by
  have he : {z : ℝ × ℝ | live a w (-1) z.1 z.2}.indicator (fun z => f z.2) =
      fun z => (Ici (1:ℝ)).indicator f z.2 := by
    funext z
    simp only [Set.indicator_apply,Set.mem_setOf_eq,live_early,mem_Ici]
  rw [bill,he,integral_fun_snd,probReal_univ,one_smul]

theorem bill_late (a : ℝ) (w : ℝ → ℝ) (f : ℝ → ℝ) :
    bill P i a w f 2 = ∫ x, (Ioi (0:ℝ)).indicator f x ∂P.law i := by
  have he : {z : ℝ × ℝ | live a w 2 z.1 z.2}.indicator (fun z => f z.2) =
      fun z => (Ioi (0:ℝ)).indicator f z.2 := by
    funext z
    simp only [Set.indicator_apply,Set.mem_setOf_eq,live_late,mem_Ioi]
  rw [bill,he,integral_fun_snd,probReal_univ,one_smul]
end FreeOrder.Upper.Clock
end
