import FreeOrder.FullInfo.SearchReduction

/-! The load proof needs bounds only on the slab containing the
profile weight. This lets an analytic proof cover some weights while
the other slabs retain their independently verified sign tests. -/
noncomputable section
open Cert Cert.RealBridge Cert.Path Cert.Large Set Filter Real MeasureTheory intervalIntegral
open scoped Topology
namespace Cert.Path.Profile
variable (p : Profile) {α : ℝ}

theorem control_of_local_panel (ha : Params α) (h : Mean α)
    (hw : 1/500 ≤ p.a) (f : Panel) (hg : f.Good ℝ) (hf : Arity f)
    (hb : ∀ r, 0 < r → r ≤ 24 →
      p.raw α r (p.kind r) ≤ (p.big f r).bound (model α) (p.st r) (p.kind r) (p.l r)) :
    ∃ e k, Control p α e k := by
  let e := fun t => -p.pot (p.big f) (min t 24)+spill bigTail 24 t
  have h₁ := spillC bigTailC 24
  have h₂ := p.bigFits hf
  have hc : ContinuousOn e (Ioi 0) := by
    have hi : ContinuousOn (fun t => min t 24) (Ioi (0:ℝ)) :=
      (continuous_id.min continuous_const).continuousOn
    exact (((p.potC h₂).comp hi (fun _ ht => mem_Ioi.mpr (lt_min (mem_Ioi.mp ht) (by norm_num : (0:ℝ) < 24)))).neg).add h₁.continuousOn
  have hh : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    have hi := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) (h₁.tendsto 0)
    rw [spill0 _ (by norm_num : (0:ℝ) ≤ 24)] at hi
    have hx := (p.potStart h₂).neg.add hi
    rw [neg_zero,add_zero] at hx
    refine hx.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 24))]
      with t ht
    show _ = e t
    unfold e
    rw [min_eq_left (show t < 24 from ht).le]
  let b := endpoint (v 24)+rest (v 24)
  refine ⟨_,[24],p.control (Charge.band f) (val f.η) e b [24] (Charge.bandPos hg) hc hh
    ?_ (u:=fun _ => b) ?_ tendsto_const_nhds ?_⟩
  · intro t ht hk
    have hn : t ≠ 24 := by simpa using hk
    rcases hn.lt_or_gt with hl|hl
    · have hi := hb t ht.1 hl.le
      rw [← add_zero ((p.big f t).bound _ _ _ _)] at hi
      obtain ⟨d,hd,h₃⟩ := p.fitRate (S:=Charge.band f) (η:=val f.η) h₂ rfl rfl ht hi
      refine ⟨_,(hd.neg.add (spillD hl bigTail)).congr_of_eventuallyEq ?_,h₃⟩
      filter_upwards [gt_mem_nhds hl] with x hx
      unfold e
      simp only [Pi.add_apply,Pi.neg_apply,min_eq_left (show x < 24 from hx).le]
    · have hi := (spillD' hl (bigTailD t)).const_add (-p.pot (p.big f) 24)
      refine ⟨_,hi.congr_of_eventuallyEq ?_,p.tailSign ha h hw hg hl.le⟩
      filter_upwards [lt_mem_nhds hl] with x hx
      unfold e
      rw [min_eq_right (show 24 < x from hx).le]
  · have ht := (p.reach α (r:=24) (by norm_num)).large hw le_rfl
    have hm := p.mode (r:=24) (by norm_num)
    have hi := endBound ha.smooth ht hm hg rfl
    rw [← p.bigEq α f hm.cap,← p.potEq α (p.big f) hm.cap,vm] at hi
    filter_upwards [eventually_ge_atTop (24:ℝ)] with t ht
    unfold e b
    rw [min_eq_right ht]
    exact add_le_add ((neg_le_abs _).trans hi)
      ((spillU bigTailN (by norm_num : (0:ℝ) ≤ 24) _).trans bigTailEnd)
  · have hi := netLarge ha.smooth hg
    rw [vm] at hi
    rw [Charge.bandNet]
    unfold b
    linarith only [hi]

end Cert.Path.Profile

namespace FreeOrder.FullInfo
open Cert.Path.Profile

def LoadAt (α : ℝ) (p : Profile) : Prop :=
  IntegrableOn (p.rate α) (Ioi 0) ∧ p.Load α ≤ 1-p.a/2000

def SlabBound (α : ℝ) (f : Panel) : Prop :=
  ∀ p : Profile, 1/500 ≤ p.a → (f.low:ℝ)/1000 ≤ p.a → p.a ≤ (f.high:ℝ)/1000 →
    LoadAt α p

theorem from_local_search {α : ℝ} (ha : Params α) (h : Mean α) {f : Panel}
    (hf : f ∈ panels) (ok : ∀ j, CheckedPanel f j) : SlabBound α f := by
  intro p hw hlo hhi
  have hh : doneWith make f = true := by
    simp only [doneWith,checked,Bool.and_eq_true,Option.isNone_iff_eq_none]
    exact ⟨⟨⟨List.all_eq_true.mp panels_valid f hf,ok .small⟩,ok .long⟩,ok .post⟩
  obtain ⟨hg,_,_,hs⟩ := panelSound ha.smooth (cacheSound ha.smooth large_cache_valid) hlo hhi hh
  have har : Arity f := fun t => aritySound f.a t (List.all_eq_true.mp arityCheck f hf)
  have hb (r : ℝ) (hr : 0 < r) (hr' : r ≤ 24) :
      p.raw α r (p.kind r) ≤ (p.big f r).bound (model α) (p.st r) (p.kind r) (p.l r) := by
    have hm := p.mode hr.le
    rw [p.bigEq α f hm.cap]
    have hw' := (p.reach α hr).large hw hr'
    exact ((hs _ _ _ _ rfl hw' hm (p.alive ha h hm.cap hr) (p.Js ha hr)).pointwise
      (hw'.rank ha.smooth)).all (hw'.rank ha.smooth) (p.lp _ hr.le).le (p.lu _ hr.le).le
  obtain ⟨e,k,he⟩ := p.control_of_local_panel ha h hw f hg har hb
  exact p.controlled ha h he

theorem load_by_slabs (h : ∀ f ∈ panels, SlabBound Cert.Scalar.root f) :
    loadEstimate Cert.Scalar.root := by
  intro p
  rcases le_total p.a (1/500) with hsmall|hw
  · exact small_profile p hsmall
  have ht : ((2:Int):ℝ)/1000 ≤ p.a := by norm_num; linarith only [hw]
  obtain ⟨f,hf,h₁,h₂⟩ := locate adjacentData ht p.au.le (Or.inl (by decide))
  exact h f hf p hw h₁ h₂

theorem slab_dichotomy
    (hs : ∀ f ∈ panels, SlabBound Cert.Scalar.root f ∨ ∀ j, CheckedPanel f j) :
    loadEstimate Cert.Scalar.root :=
  load_by_slabs fun f hf => (hs f hf).elim id
    (from_local_search Cert.Scalar.calibrated Cert.Scalar.calibratedMean hf)

end FreeOrder.FullInfo
end
