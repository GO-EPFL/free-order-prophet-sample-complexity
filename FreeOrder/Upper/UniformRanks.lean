import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Uniform ranks for the free-order validation sample

The uniform rank facts are adapted from the Prophet Secretary formalization
(Model/Instance, Independence, Arrival and Probability/UniformRanks,
UniformRankPairs, OrderCDFUniform, TaggedCDFUniform, RandomizedCDF,
FiniteOrderStatistic, OrderStatisticBounds, UniformOrderStatisticMean,
UniformOrderStatisticSecondMoment, UniformQuantileCalibration).
The random permutation appearing in these lemmas orders the validation
observations. No uniform online order is imposed on the learner.
-/
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

namespace FreeOrder.Upper.Ranks.Sample
variable {n : ℕ}

/-- Independent uniforms on `[0,1]`, including endpoints (which are null). -/
noncomputable def uniformClock : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance uniformClock_probability : IsProbabilityMeasure uniformClock := by
  constructor
  simp [uniformClock]

noncomputable def clocksLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => uniformClock)

instance clocksLaw_probability : IsProbabilityMeasure (clocksLaw n) := by
  dsimp [clocksLaw]
  infer_instance

lemma clocks_independent : iIndepFun (fun (i : Fin n) (u : Fin n → ℝ) => u i) (clocksLaw n) := by
  exact iIndepFun_pi (fun _ => aemeasurable_id)

lemma clocks_mem_unitInterval : ∀ᵐ u ∂clocksLaw n, ∀ i, u i ∈ Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  apply (measurePreserving_eval (fun _ : Fin n => uniformClock) i).quasiMeasurePreserving.ae
  exact ae_restrict_mem measurableSet_Icc

instance uniformClock_nullSingleton : NullSingletonClass uniformClock := by
  dsimp [uniformClock]
  infer_instance

lemma clocks_pair_ne (i j : Fin n) (hij : i ≠ j) :
    ∀ᵐ u ∂clocksLaw n, u i ≠ u j := by
  have hm := (clocks_independent (n := n)).indepFun hij |>.map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  have hei := (measurePreserving_eval (fun _ : Fin n => uniformClock) i).map_eq
  have hej := (measurePreserving_eval (fun _ : Fin n => uniformClock) j).map_eq
  change (clocksLaw n).map (fun u => (u i, u j)) =
    ((clocksLaw n).map (fun u => u i)).prod ((clocksLaw n).map (fun u => u j)) at hm
  change (clocksLaw n).map (fun u => u i) = uniformClock at hei
  change (clocksLaw n).map (fun u => u j) = uniformClock at hej
  rw [hei, hej] at hm
  have hp : MeasurePreserving (fun u : Fin n → ℝ => (u i, u j)) (clocksLaw n)
      (uniformClock.prod uniformClock) := ⟨by fun_prop, hm⟩
  have hz : ∀ᵐ z ∂uniformClock.prod uniformClock, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact Filter.Eventually.of_forall fun x => (uniformClock.ae_ne x).mono fun _ h => Ne.symm h
  exact hp.quasiMeasurePreserving.ae hz

/-- Independent continuous clocks are tie-free almost surely. -/
lemma clocks_pairwise_distinct : ∀ᵐ u ∂clocksLaw n, Function.Injective u := by
  change ∀ᵐ u ∂clocksLaw n, ∀ i j, u i = u j → i = j
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ => hij
  · filter_upwards [clocks_pair_ne i j hij] with u hu
    exact fun heq => False.elim (hu heq)

/-- The permutation lists identities in strictly increasing arrival time. -/
def HasArrivalOrder (u : Fin n → ℝ) (p : Equiv.Perm (Fin n)) : Prop :=
  StrictMono (fun k => u (p k))

lemma measurableSet_hasArrivalOrder (p : Equiv.Perm (Fin n)) :
    MeasurableSet {u : Fin n → ℝ | HasArrivalOrder u p} := by
  change MeasurableSet {u : Fin n → ℝ | ∀ i j, i < j → u (p i) < u (p j)}
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply (p i)) (measurable_pi_apply (p j))

private structure ArrivalIdentity (n : ℕ) where
  index : Fin n

private def arrivalIdentityEquiv : ArrivalIdentity n ≃ Fin n :=
  ⟨ArrivalIdentity.index, ArrivalIdentity.mk, by intro a; cases a; rfl, by intro a; rfl⟩

private instance : Fintype (ArrivalIdentity n) := Fintype.ofEquiv (Fin n) arrivalIdentityEquiv.symm

lemma exists_arrivalOrder {u : Fin n → ℝ} (hu : Function.Injective u) :
    ∃ p : Equiv.Perm (Fin n), HasArrivalOrder u p := by
  letI : LinearOrder (ArrivalIdentity n) := LinearOrder.lift' (fun j => u j.index)
    (fun a b hab => by cases a; cases b; congr; exact hu hab)
  let e : Fin n ≃o ArrivalIdentity n := monoEquivOfFin (ArrivalIdentity n)
    ((Fintype.card_congr arrivalIdentityEquiv).trans (Fintype.card_fin n))
  let p : Equiv.Perm (Fin n) := e.toEquiv.trans arrivalIdentityEquiv
  refine ⟨p, ?_⟩
  exact e.strictMono

/-- Exchangeability here is a consequence of identical product clock marginals. -/
lemma clock_reindex_measurePreserving (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun u : Fin n → ℝ => fun k => u (p k)) (clocksLaw n) (clocksLaw n) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin n => ℝ)
    (fun _ : Fin n => uniformClock) p
  exact h.symm (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) p)

end FreeOrder.Upper.Ranks.Sample

namespace FreeOrder.Upper.Ranks

lemma uniformClock_mem_open_unit : ∀ᵐ t : ℝ ∂Sample.uniformClock, t ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, Sample.uniformClock.ae_ne 0,
    Sample.uniformClock.ae_ne 1] with t ht h0 h1
  exact ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩

end FreeOrder.Upper.Ranks

/-!
# Finite order statistics retaining repeated observations

The r-th largest observation is the maximum, over r-element subsets of sample
identities, of the minimum observation in that subset. This representation
keeps ties and yields exact closed/strict threshold-count characterizations.
-/

open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Ranks
variable {ι α : Type*} [Fintype ι] [LinearOrder α]

noncomputable def orderSubsets (ι : Type*) [Fintype ι] (r : ℕ) : Finset (Finset ι) :=
  Finset.univ.powersetCard r

lemma orderSubsets_nonempty {r : ℕ} (hr : r≤Fintype.card ι) : (orderSubsets ι r).Nonempty := by
  apply Finset.powersetCard_nonempty.mpr
  simpa only [Finset.card_univ] using hr

lemma orderSubset_nonempty {r : ℕ} (hr : 0<r) {A : Finset ι} (hA : A∈orderSubsets ι r) : A.Nonempty := by
  have hCard := (Finset.mem_powersetCard.mp hA).2
  exact Finset.card_pos.mp (by rwa [hCard])

noncomputable def sampleOrderStatistic (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι) (x : ι → α) : α :=
  (orderSubsets ι r).attach.sup' (Finset.attach_nonempty_iff.mpr (orderSubsets_nonempty hrN))
    (fun A => A.val.inf' (orderSubset_nonempty hr0 A.property) x)

lemma le_sampleOrderStatistic_iff (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι) (x : ι → α) (c : α) :
    c≤sampleOrderStatistic r hr0 hrN x ↔ r≤(Finset.univ.filter (fun i => c≤x i)).card := by
  rw [sampleOrderStatistic,Finset.le_sup'_iff]
  constructor
  · rintro ⟨A,_,hMin⟩
    have hSub : A.val⊆Finset.univ.filter (fun i => c≤x i) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hMin.trans (Finset.inf'_le x hi)⟩
    have hCard := Finset.card_le_card hSub
    rwa [(Finset.mem_powersetCard.mp A.property).2] at hCard
  · intro hCount
    obtain ⟨A,hSub,hCard⟩ := Finset.exists_subset_card_eq hCount
    have hA : A∈orderSubsets ι r := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hCard⟩
    refine ⟨⟨A,hA⟩,Finset.mem_attach _ _,?_⟩
    apply Finset.le_inf'
    intro i hi
    exact (Finset.mem_filter.mp (hSub hi)).2

lemma lt_sampleOrderStatistic_iff (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι) (x : ι → α) (c : α) :
    c<sampleOrderStatistic r hr0 hrN x ↔ r≤(Finset.univ.filter (fun i => c<x i)).card := by
  rw [sampleOrderStatistic,Finset.lt_sup'_iff]
  constructor
  · rintro ⟨A,_,hMin⟩
    have hSub : A.val⊆Finset.univ.filter (fun i => c<x i) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hMin.trans_le (Finset.inf'_le x hi)⟩
    have hCard := Finset.card_le_card hSub
    rwa [(Finset.mem_powersetCard.mp A.property).2] at hCard
  · intro hCount
    obtain ⟨A,hSub,hCard⟩ := Finset.exists_subset_card_eq hCount
    have hA : A∈orderSubsets ι r := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hCard⟩
    refine ⟨⟨A,hA⟩,Finset.mem_attach _ _,?_⟩
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact (Finset.mem_filter.mp (hSub hi)).2

lemma sampleOrderStatistic_lt_iff (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι) (x : ι → α) (c : α) :
    sampleOrderStatistic r hr0 hrN x<c ↔ (Finset.univ.filter (fun i => c≤x i)).card<r := by
  rw [←not_le,le_sampleOrderStatistic_iff,not_le]

lemma sampleOrderStatistic_nonnegative {α : Type*} [LinearOrder α] [Zero α]
    (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι) (x : ι → α) (hx : ∀ i, 0≤x i) :
    0≤sampleOrderStatistic r hr0 hrN x := by
  rw [le_sampleOrderStatistic_iff]
  simpa only [Finset.filter_true_of_mem (fun i _ => hx i),Finset.card_univ] using hrN

lemma measurable_sampleOrderStatistic [MeasurableSpace α] [MeasurableSup₂ α] [MeasurableInf₂ α]
    (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι) :
    Measurable (sampleOrderStatistic (α:=α) r hr0 hrN) := by
  have hMin (A : {A : Finset ι // A∈orderSubsets ι r}) :
      Measurable (fun x : ι → α => A.val.inf' (orderSubset_nonempty hr0 A.property) x) := by
    have h : Measurable (A.val.inf' (orderSubset_nonempty hr0 A.property) (fun i (x : ι → α) => x i)) :=
      Finset.inf'_induction (orderSubset_nonempty hr0 A.property) _
        (fun _f hf _g hg => hf.inf hg) (fun i _ => measurable_pi_apply i)
    convert h using 1
    funext x
    simp only [Finset.inf'_apply]
  have hSup := Finset.measurable_sup' (Finset.attach_nonempty_iff.mpr (orderSubsets_nonempty hrN))
    (fun A _ => hMin A)
  convert hSup using 1
  funext x
  simp only [sampleOrderStatistic,Finset.sup'_apply]

end FreeOrder.Upper.Ranks

/-!
# Order statistics under monotone maps and interval bounds

The subset representation retains repeated observations. Monotone maps
commute with the statistic, so an ordered collection of category
intervals also bounds the corresponding statistic of points in them.
-/

open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Ranks
variable {ι α β : Type*} [Fintype ι] [LinearOrder α] [LinearOrder β]

lemma sampleOrderStatistic_mono (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι)
    (x y : ι → α) (hxy : ∀ i,x i≤y i) :
    sampleOrderStatistic r hr0 hrN x≤sampleOrderStatistic r hr0 hrN y := by
  apply (le_sampleOrderStatistic_iff r hr0 hrN y _).mpr
  have hCount := (le_sampleOrderStatistic_iff r hr0 hrN x _).mp (le_refl (sampleOrderStatistic r hr0 hrN x))
  apply hCount.trans
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_,hi⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.trans (hxy i)⟩

lemma sampleOrderStatistic_map (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι)
    (x : ι → α) (f : α → β) (hf : Monotone f) :
    f (sampleOrderStatistic r hr0 hrN x)=sampleOrderStatistic r hr0 hrN (f ∘ x) := by
  unfold sampleOrderStatistic
  rw [Finset.apply_sup'_eq_sup'_comp _ f (fun a b => hf.map_sup a b)]
  apply Finset.sup'_congr _ rfl
  intro A _
  exact Finset.apply_inf'_eq_inf'_comp (orderSubset_nonempty hr0 A.property) f (fun a b => hf.map_inf a b)

lemma sampleOrderStatistic_attained (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι)
    (x : ι → α) : ∃ i,sampleOrderStatistic r hr0 hrN x=x i := by
  obtain ⟨A,_hA,heA⟩ := Finset.exists_mem_eq_sup'
    (Finset.attach_nonempty_iff.mpr (orderSubsets_nonempty hrN))
    (fun A : {A : Finset ι // A∈orderSubsets ι r} => A.val.inf' (orderSubset_nonempty hr0 A.property) x)
  obtain ⟨i,_hi,heI⟩ := Finset.exists_mem_eq_inf' (orderSubset_nonempty hr0 A.property) x
  exact ⟨i,heA.trans heI⟩

/-- Sorting within-category points selects a point in the interval of
the selected category, even when categories or endpoint values repeat. -/
theorem sampleOrderStatistic_interval (r : ℕ) (hr0 : 0<r) (hrN : r≤Fintype.card ι)
    (c : ι → α) (x : ι → β) (lo hi : α → β) (hlo : Monotone lo) (hhi : Monotone hi)
    (hx : ∀ i,x i∈Icc (lo (c i)) (hi (c i))) :
    sampleOrderStatistic r hr0 hrN x∈Icc
      (lo (sampleOrderStatistic r hr0 hrN c)) (hi (sampleOrderStatistic r hr0 hrN c)) := by
  have hL := sampleOrderStatistic_mono r hr0 hrN (lo ∘ c) x (fun i => (hx i).1)
  have hU := sampleOrderStatistic_mono r hr0 hrN x (hi ∘ c) (fun i => (hx i).2)
  rw [← sampleOrderStatistic_map r hr0 hrN c lo hlo] at hL
  rw [← sampleOrderStatistic_map r hr0 hrN c hi hhi] at hU
  exact ⟨hL,hU⟩

end FreeOrder.Upper.Ranks

/-!
# Uniform ranks of independent continuous arrival clocks

Every identity has the same rank distribution. The proof counts the
identities below a rank cutoff on each tie-free vector and uses invariance
under identity swaps.
-/

open MeasureTheory Set
open scoped BigOperators Classical

namespace FreeOrder.Upper.Ranks

variable {N : ℕ}

noncomputable def clockRank (u : Fin N → ℝ) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun j => u j<u i).card

lemma measurable_clockRank (i : Fin N) : Measurable (fun u => clockRank u i) := by
  have he (u : Fin N → ℝ) : clockRank u i=∑ j : Fin N,if u j<u i then (1:ℕ) else 0 := by
    simp only [clockRank,Finset.sum_boole,Nat.cast_id]
  simp_rw [he]
  exact Finset.measurable_sum _ (fun j _ => Measurable.ite
    (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)) measurable_const measurable_const)

lemma clockRank_reindex (u : Fin N → ℝ) (p : Equiv.Perm (Fin N)) (i : Fin N) :
    clockRank (fun j => u (p j)) i=clockRank u (p i) := by
  apply Finset.card_equiv p
  intro j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

lemma card_fin_filter_lt {r : ℕ} (hr : r≤N) :
    (Finset.univ.filter (fun j : Fin N => j.val<r)).card=r := by
  calc
    _ = (Finset.range r).card := by
      apply Finset.card_bij (fun j _ => j.val)
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro j hj
        exact ⟨⟨j,(Finset.mem_range.mp hj).trans_le hr⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_range.mp hj⟩,rfl⟩
    _ = r := Finset.card_range r


lemma clockRank_order (u : Fin N → ℝ) (p : Equiv.Perm (Fin N))
    (hp : Sample.HasArrivalOrder u p) (j : Fin N) : clockRank u (p j)=j.val := by
  have hmono : StrictMono (fun l => u (p l)) := hp
  calc
    _ = (Finset.univ.filter (fun l : Fin N => l.val<j.val)).card := by
      apply Finset.card_equiv p.symm
      intro i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      simpa only [p.apply_symm_apply,Fin.lt_def] using (hmono.lt_iff_lt : u (p (p.symm i))<u (p j) ↔ p.symm i<j)
    _ = _ := card_fin_filter_lt j.is_lt.le

lemma sum_clockRank_cutoff {r : ℕ} (hr : r≤N) (u : Fin N → ℝ) (hu : Function.Injective u) :
    (∑ i : Fin N,if clockRank u i<r then (1:ℝ) else 0)=(r:ℝ) := by
  obtain ⟨p,hp⟩ := Sample.exists_arrivalOrder hu
  rw [← Equiv.sum_comp p (fun i => if clockRank u i<r then (1:ℝ) else 0)]
  simp_rw [clockRank_order u p hp]
  simpa only [Finset.sum_boole] using congrArg (fun q : ℕ => (q:ℝ)) (card_fin_filter_lt hr)

/-- Every identity lies among the first `r` clocks with probability `r/N`. -/
theorem integral_clockRank_cutoff (i : Fin N) {r : ℕ} (hr : r≤N) :
    (∫ u,if clockRank u i<r then (1:ℝ) else 0 ∂Sample.clocksLaw N)=(r:ℝ)/(N:ℝ) := by
  let f : Fin N → (Fin N → ℝ) → ℝ := fun i u => if clockRank u i<r then 1 else 0
  have hf (j : Fin N) : Measurable (f j) := Measurable.ite
    (measurableSet_lt (measurable_clockRank j) measurable_const) measurable_const measurable_const
  have hi (j : Fin N) : Integrable (f j) (Sample.clocksLaw N) := Integrable.of_bound (hf j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun u => by dsimp [f]; split_ifs <;> norm_num))
  have hSame (j : Fin N) : (∫ u,f j u ∂Sample.clocksLaw N)=(∫ u,f i u ∂Sample.clocksLaw N) := by
    let p := Equiv.swap i j
    have hp := Sample.clock_reindex_measurePreserving p
    have h := integral_map (μ:=Sample.clocksLaw N) hp.measurable.aemeasurable (hf i).aestronglyMeasurable
    rw [hp.map_eq] at h
    have he (u : Fin N → ℝ) : f i (fun k => u (p k))=f j u := by
      simp only [f,clockRank_reindex,p,Equiv.swap_apply_left]
    simp_rw [he] at h
    exact h.symm
  have hSum : (∑ j : Fin N,∫ u,f j u ∂Sample.clocksLaw N)=(r:ℝ) := by
    rw [← integral_finsetSum _ (fun j _ => hi j)]
    calc
      _ = ∫ _u : Fin N → ℝ,(r:ℝ) ∂Sample.clocksLaw N := integral_congr_ae (by
        filter_upwards [Sample.clocks_pairwise_distinct (n:=N)] with u hu
        exact sum_clockRank_cutoff hr u hu)
      _ = _ := by simp
  simp_rw [hSame] at hSum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  exact (eq_div_iff (by exact_mod_cast (Nat.ne_of_gt (Fin.pos i)) : (N:ℝ)≠0)).mpr (by simpa only [mul_comm] using hSum)

end FreeOrder.Upper.Ranks

/-! # Two specified identities in an initial uniform-rank segment -/

open MeasureTheory Set
open scoped BigOperators Classical

namespace FreeOrder.Upper.Ranks

variable {N : ℕ}

noncomputable def rankPairIndicator (r : ℕ) (i j : Fin N) (u : Fin N → ℝ) : ℝ :=
  if i≠j ∧ clockRank u i<r ∧ clockRank u j<r then 1 else 0

lemma measurable_rankPairIndicator (r : ℕ) (i j : Fin N) : Measurable (rankPairIndicator r i j) := by
  by_cases hij : i=j
  · subst j
    have he : rankPairIndicator r i i=(fun _ => (0:ℝ)) := by funext u; simp [rankPairIndicator]
    rw [he]
    exact measurable_const
  · have he : rankPairIndicator r i j=(fun u => if clockRank u i<r ∧ clockRank u j<r then (1:ℝ) else 0) := by
      funext u
      simp [rankPairIndicator,hij]
    rw [he]
    exact Measurable.ite ((measurableSet_lt (measurable_clockRank i) measurable_const).inter
      (measurableSet_lt (measurable_clockRank j) measurable_const)) measurable_const measurable_const

lemma sum_rankPairIndicator {r : ℕ} (hr : r≤N) (u : Fin N → ℝ) (hu : Function.Injective u) :
    (∑ i : Fin N,∑ j : Fin N,rankPairIndicator r i j u)=(r:ℝ)*((r:ℝ)-1) := by
  let a : Fin N → ℝ := fun i => if clockRank u i<r then 1 else 0
  have he (i j : Fin N) : rankPairIndicator r i j u=a i*a j-(if i=j then a i else 0) := by
    by_cases hij : i=j
    · subst j; simp [rankPairIndicator,a]; split_ifs <;> norm_num
    · dsimp [rankPairIndicator,a]; split_ifs <;> simp_all
  have hA : (∑ i,a i)=(r:ℝ) := sum_clockRank_cutoff hr u hu
  simp_rw [he]
  simp only [Finset.sum_sub_distrib]
  have hProd : (∑ i : Fin N,∑ j : Fin N,a i*a j)=(∑ i,a i)*(∑ j,a j) := by rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  have hDiag : (∑ i : Fin N,∑ j : Fin N,if i=j then a i else 0)=∑ i,a i := by simp
  rw [hProd,hDiag,hA]
  ring

lemma exists_perm_maps_pair {a b i j : Fin N} (hab : a≠b) (hij : i≠j) :
    ∃ p : Equiv.Perm (Fin N),p a=i ∧ p b=j := by
  let f : Bool → Fin N := fun x => if x then a else b
  let g : Bool → Fin N := fun x => if x then i else j
  have hf : Function.Injective f := by intro x y h; cases x <;> cases y <;> simp_all [f]
  have hg : Function.Injective g := by intro x y h; cases x <;> cases y <;> simp_all [g]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨p,by simpa [f,g] using hp true,
    by simpa [f,g] using hp false⟩

/-- A specified ordered pair of distinct identities lies in the first
`r` arrivals with probability `r(r-1)/(N(N-1))`. -/
theorem integral_rankPairIndicator (a b : Fin N) (hab : a≠b) {r : ℕ} (hr : r≤N) :
    (∫ u,rankPairIndicator r a b u ∂Sample.clocksLaw N)=
      (r:ℝ)*((r:ℝ)-1)/((N:ℝ)*((N:ℝ)-1)) := by
  have hf (i j : Fin N) : Measurable (rankPairIndicator r i j) := measurable_rankPairIndicator r i j
  have hi (i j : Fin N) : Integrable (rankPairIndicator r i j) (Sample.clocksLaw N) :=
    Integrable.of_bound (hf i j).aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun u => by unfold rankPairIndicator; split_ifs <;> norm_num))
  let c := ∫ u,rankPairIndicator r a b u ∂Sample.clocksLaw N
  have hSame (i j : Fin N) (hij : i≠j) : (∫ u,rankPairIndicator r i j u ∂Sample.clocksLaw N)=c := by
    obtain ⟨p,hpa,hpb⟩ := exists_perm_maps_pair hab hij
    have hp := Sample.clock_reindex_measurePreserving p
    have h := integral_map (μ:=Sample.clocksLaw N) hp.measurable.aemeasurable (hf a b).aestronglyMeasurable
    rw [hp.map_eq] at h
    have he (u : Fin N → ℝ) : rankPairIndicator r a b (fun j => u (p j))=rankPairIndicator r i j u := by
      simp [rankPairIndicator,clockRank_reindex,hpa,hpb,hab,hij]
    simp_rw [he] at h
    exact h.symm
  have hInt (i j : Fin N) : (∫ u,rankPairIndicator r i j u ∂Sample.clocksLaw N)=c-(if i=j then c else 0) := by
    by_cases hij : i=j
    · subst j; simp [rankPairIndicator]
    · rw [hSame i j hij,if_neg hij,sub_zero]
  have hSum : (∑ i : Fin N,∑ j : Fin N,∫ u,rankPairIndicator r i j u ∂Sample.clocksLaw N)=
      (r:ℝ)*((r:ℝ)-1) := by
    have he (i : Fin N) : (∑ j : Fin N,∫ u,rankPairIndicator r i j u ∂Sample.clocksLaw N)=
        ∫ u,∑ j : Fin N,rankPairIndicator r i j u ∂Sample.clocksLaw N := (integral_finsetSum _ (fun j _ => hi i j)).symm
    simp_rw [he]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    calc
      _ = ∫ _u : Fin N → ℝ,(r:ℝ)*((r:ℝ)-1) ∂Sample.clocksLaw N := integral_congr_ae (by
        filter_upwards [Sample.clocks_pairwise_distinct (n:=N)] with u hu
        exact sum_rankPairIndicator hr u hu)
      _ = _ := by simp
  simp_rw [hInt] at hSum
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  have hDiag : (∑ i : Fin N,∑ j : Fin N,if i=j then c else 0)=(N:ℝ)*c := by simp
  rw [hDiag] at hSum
  have hN : 2≤N := by
    by_contra h
    have h1 : N≤1 := by omega
    apply hab
    apply Fin.ext
    have ha := a.is_lt
    have hb := b.is_lt
    omega
  have hNz : (N:ℝ)*((N:ℝ)-1)≠0 := by
    have hN' : (2:ℝ)≤N := by exact_mod_cast hN
    exact (mul_pos (by linarith : (0:ℝ)<N) (by linarith : (0:ℝ)<(N:ℝ)-1)).ne'
  apply (eq_div_iff hNz).mpr
  change c*((N:ℝ)*((N:ℝ)-1))=_
  nlinarith only [hSum]

end FreeOrder.Upper.Ranks

/-!
# A probability-integral transform from attained CDF levels

On a measurable linear order, if the lower CDF attains every interior probability
level, its value at a random observation is uniform. The proof uses ordered
threshold inclusions and a midpoint argument, requiring no order topology on the
observation space. Tagged atom jumps will supply the attained-level hypothesis.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
namespace FreeOrder.Upper.Ranks
variable {α : Type*} [LinearOrder α] [MeasurableSpace α]

noncomputable def orderCDF (μ : Measure α) (x : α) : ℝ := μ.real (Iic x)

lemma orderCDF_mem_unit (μ : Measure α) [IsProbabilityMeasure μ] (x : α) : orderCDF μ x∈Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

lemma orderCDF_monotone (μ : Measure α) [IsProbabilityMeasure μ] : Monotone (orderCDF μ) :=
  fun _ _ h => measureReal_mono (μ:=μ) (Set.Iic_subset_Iic.mpr h) (measure_ne_top _ _)

lemma measurable_orderCDF (μ : Measure α) [IsProbabilityMeasure μ]
    (hLE : MeasurableSet {p : α × α | p.1≤p.2}) : Measurable (orderCDF μ) := by
  have hIic (x : α) : MeasurableSet (Iic x) := hLE.preimage (measurable_id.prodMk measurable_const)
  have hSwap : MeasurableSet {p : α × α | p.2≤p.1} := hLE.preimage measurable_swap
  have hF : Measurable (fun p : α × α => if p.2≤p.1 then (1:ℝ) else 0) :=
    measurable_const.ite hSwap measurable_const
  have hEq : orderCDF μ=(fun x => ∫ y, (if y≤x then (1:ℝ) else 0) ∂μ) := by
    funext x
    have h := integral_indicator_const (μ:=μ) (1:ℝ) (hIic x)
    simpa only [orderCDF,Set.indicator_apply,Set.mem_Iic,smul_eq_mul,mul_one] using h.symm
  rw [hEq]
  exact (hF.stronglyMeasurable.integral_prod_right').measurable

lemma uniformClock_lowerCDF (s : ℝ) :
    Sample.uniformClock.real (Iic s)=max (min s 1) 0 := by
  have hSet : Iic s∩Icc (0:ℝ) 1=Icc 0 (min s 1) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Icc,le_min_iff]
    tauto
  rw [Sample.uniformClock,Measure.real,Measure.restrict_apply measurableSet_Iic,hSet,Real.volume_Icc]
  simp only [sub_zero,ENNReal.toReal_ofReal']

/-- Uniform law of the lower CDF when every interior probability level is attained. -/
theorem orderCDF_measurePreserving_uniform (μ : Measure α) [IsProbabilityMeasure μ]
    (hLE : MeasurableSet {p : α × α | p.1≤p.2})
    (hRange : ∀ q∈Ioo (0:ℝ) 1, ∃ x : α, orderCDF μ x=q) :
    MeasurePreserving (orderCDF μ) μ Sample.uniformClock := by
  have hMeas := measurable_orderCDF μ hLE
  refine ⟨hMeas,?_⟩
  haveI : IsProbabilityMeasure (μ.map (orderCDF μ)) := Measure.isProbabilityMeasure_map hMeas.aemeasurable
  have hCDF (s : ℝ) : (μ.map (orderCDF μ)).real (Iic s)=Sample.uniformClock.real (Iic s) := by
    rw [map_measureReal_apply hMeas measurableSet_Iic,uniformClock_lowerCDF]
    by_cases hs0 : s<0
    · have hE : (orderCDF μ) ⁻¹' Iic s=∅ := by
        ext x
        simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_empty_iff_false,iff_false,not_le]
        exact hs0.trans_le (orderCDF_mem_unit μ x).1
      rw [hE,measureReal_empty,min_eq_left (show s≤1 by linarith only [hs0]),max_eq_right hs0.le]
    · have hsNonneg : 0≤s := le_of_not_gt hs0
      by_cases hs1 : s<1
      · have hUpper : μ.real ((orderCDF μ) ⁻¹' Iic s)≤s := by
          by_contra hNot
          have hBad : s<μ.real ((orderCDF μ) ⁻¹' Iic s) := lt_of_not_ge hNot
          let r := (s+μ.real ((orderCDF μ) ⁻¹' Iic s))/2
          have hR : r∈Ioo (0:ℝ) 1 := by
            have hProb : μ.real ((orderCDF μ) ⁻¹' Iic s)≤1 := measureReal_le_one
            dsimp [r]
            constructor <;> linarith only [hBad,hsNonneg,hs1,hProb]
          obtain ⟨x,hx⟩ := hRange r hR
          have hSub : (orderCDF μ) ⁻¹' Iic s⊆Iic x := by
            intro z hz
            change orderCDF μ z≤s at hz
            by_contra hzx
            have hMono := orderCDF_monotone μ (le_of_not_ge hzx)
            dsimp [r] at hx
            linarith only [hMono,hx,hz,hBad]
          have hMass := measureReal_mono (μ:=μ) hSub (measure_ne_top _ _)
          change μ.real ((orderCDF μ) ⁻¹' Iic s)≤orderCDF μ x at hMass
          rw [hx] at hMass
          dsimp [r] at hMass
          linarith only [hMass,hBad]
        have hLower : s≤μ.real ((orderCDF μ) ⁻¹' Iic s) := by
          by_cases hsPos : 0<s
          · obtain ⟨x,hx⟩ := hRange s ⟨hsPos,hs1⟩
            have hSub : Iic x⊆(orderCDF μ) ⁻¹' Iic s := by
              intro z hz
              change orderCDF μ z≤s
              rw [←hx]
              exact orderCDF_monotone μ hz
            have hMass := measureReal_mono (μ:=μ) hSub (measure_ne_top _ _)
            change orderCDF μ x≤_ at hMass
            rwa [hx] at hMass
          · have hsZero : s=0 := by linarith only [hsNonneg,hsPos]
            rw [hsZero]
            exact measureReal_nonneg
        rw [le_antisymm hUpper hLower,min_eq_left hs1.le,max_eq_left hsNonneg]
      · have hsOne : 1≤s := le_of_not_gt hs1
        have hE : (orderCDF μ) ⁻¹' Iic s=Set.univ := by
          ext x
          simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_univ,iff_true]
          exact (orderCDF_mem_unit μ x).2.trans hsOne
        rw [hE,probReal_univ,min_eq_right hsOne,max_eq_left (by norm_num : (0:ℝ)≤1)]
  apply Measure.eq_of_cdf
  ext s
  rw [cdf_eq_real,cdf_eq_real]
  exact hCDF s

end FreeOrder.Upper.Ranks

/-!
# A real probability CDF brackets every interior probability

Right continuity at the infimum of a CDF superlevel set gives a numerical
threshold whose open and closed lower probabilities straddle the chosen level.
This permits atom jumps; no continuity or density of the law is assumed.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace FreeOrder.Upper.Ranks

/-- The lower probability may jump over q at x, but cannot skip the interval
between its open and closed CDF values. -/
theorem exists_cdf_probability_bracket (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : q∈Ioo (0:ℝ) 1) :
    ∃ x : ℝ, μ.real (Iio x)≤q ∧ q≤μ.real (Iic x) ∧ ∀ y<x, cdf μ y<q := by
  let F := cdf μ
  let A := {x : ℝ | q≤F x}
  have hLoEvent : ∀ᶠ x : ℝ in atBot, F x<q :=
    (tendsto_cdf_atBot μ).eventually (gt_mem_nhds hq.1)
  have hHiEvent : ∀ᶠ x : ℝ in atTop, q<F x :=
    (tendsto_cdf_atTop μ).eventually (lt_mem_nhds hq.2)
  obtain ⟨l,hl⟩ := hLoEvent.exists
  obtain ⟨u,hu⟩ := hHiEvent.exists
  have hA : A.Nonempty := ⟨u,hu.le⟩
  have hAbdd : BddBelow A := by
    refine ⟨l,?_⟩
    intro x hx
    by_contra h
    have hxL : x<l := lt_of_not_ge h
    have hFx := F.mono hxL.le
    exact (not_le_of_gt hl) ((hx.trans hFx))
  let x := sInf A
  have hBefore (y : ℝ) (hy : y<x) : F y<q := by
    by_contra h
    have hyA : y∈A := le_of_not_gt h
    have hInf := csInf_le hAbdd hyA
    exact (not_le_of_gt hy) hInf
  have hCont : ContinuousWithinAt F A x :=
    (F.right_continuous x).mono (fun y hy => csInf_le hAbdd hy)
  have hMap : F x=sInf (F '' A) :=
    MonotoneOn.map_csInf_of_continuousWithinAt hCont (F.mono.monotoneOn A) hA hAbdd
  have hAt : q≤F x := by
    rw [hMap]
    exact le_csInf (hA.image F) (fun z hz => by rcases hz with ⟨y,hy,rfl⟩;exact hy)
  have hLeft : Function.leftLim F x≤q := by
    rw [F.mono.leftLim_eq_sSup]
    apply csSup_le
    · exact ⟨F (x-1),⟨x-1,by simp,rfl⟩⟩
    · rintro z ⟨y,hy,rfl⟩
      exact (hBefore y hy).le
  have hLeft0 : 0≤Function.leftLim F x :=
    (cdf_nonneg μ (x-1)).trans (F.mono.le_leftLim (by linarith : x-1<x))
  have hOpen : μ.real (Iio x)=Function.leftLim F x := by
    change (μ (Iio x)).toReal=Function.leftLim F x
    conv_lhs => rw [←measure_cdf μ]
    rw [(cdf μ).measure_Iio (tendsto_cdf_atBot μ),sub_zero,ENNReal.toReal_ofReal hLeft0]
  refine ⟨x,?_,?_,hBefore⟩
  · rwa [hOpen]
  · simpa only [F,cdf_eq_real] using hAt

end FreeOrder.Upper.Ranks

/-!
# Lexicographic value/tag observations

The measurable space is the ordinary product measurable space transported to
the lexicographic order type. In particular it is not an assumption about the
lexicographic order topology. Both order comparisons and finite extrema are
measurable by explicit coordinate comparisons.
-/

open MeasureTheory Set
open scoped Classical
namespace FreeOrder.Upper.Ranks

abbrev TaggedValue := ℝ ×ₗ ℝ

instance taggedValueMeasurableSpace : MeasurableSpace TaggedValue :=
  MeasurableSpace.comap (ofLex : TaggedValue → ℝ × ℝ) inferInstance

lemma measurable_ofTaggedValue : Measurable (ofLex : TaggedValue → ℝ × ℝ) := comap_measurable _

lemma measurable_toTaggedValue : Measurable (toLex : ℝ × ℝ → TaggedValue) := by
  rw [measurable_comap_iff]
  change Measurable (fun x : ℝ × ℝ => x)
  exact measurable_id

noncomputable def taggedValueEquiv : (ℝ × ℝ) ≃ᵐ TaggedValue where
  toEquiv := toLex
  measurable_toFun := measurable_toTaggedValue
  measurable_invFun := measurable_ofTaggedValue

instance taggedValueMeasurableSingleton : MeasurableSingletonClass TaggedValue where
  measurableSet_singleton z := by
    have hEq : ({z} : Set TaggedValue)=(ofLex : TaggedValue → ℝ × ℝ) ⁻¹' {ofLex z} := by
      ext w
      simp only [Set.mem_singleton_iff,Set.mem_preimage]
      exact ofLex.injective.eq_iff.symm
    rw [hEq]
    exact (measurableSet_singleton _).preimage measurable_ofTaggedValue

lemma measurableSet_taggedValue_le : MeasurableSet {p : TaggedValue × TaggedValue | p.1≤p.2} := by
  have h1 := measurable_ofTaggedValue.comp (measurable_fst : Measurable (Prod.fst : TaggedValue × TaggedValue → TaggedValue))
  have h2 := measurable_ofTaggedValue.comp (measurable_snd : Measurable (Prod.snd : TaggedValue × TaggedValue → TaggedValue))
  have h := (measurableSet_lt (measurable_fst.comp h1) (measurable_fst.comp h2)).union
    ((measurableSet_eq_fun (measurable_fst.comp h1) (measurable_fst.comp h2)).inter
      (measurableSet_le (measurable_snd.comp h1) (measurable_snd.comp h2)))
  convert h using 1
  ext p
  exact Prod.Lex.le_iff

lemma measurableSet_taggedValue_lt : MeasurableSet {p : TaggedValue × TaggedValue | p.1<p.2} := by
  have h1 := measurable_ofTaggedValue.comp (measurable_fst : Measurable (Prod.fst : TaggedValue × TaggedValue → TaggedValue))
  have h2 := measurable_ofTaggedValue.comp (measurable_snd : Measurable (Prod.snd : TaggedValue × TaggedValue → TaggedValue))
  have h := (measurableSet_lt (measurable_fst.comp h1) (measurable_fst.comp h2)).union
    ((measurableSet_eq_fun (measurable_fst.comp h1) (measurable_fst.comp h2)).inter
      (measurableSet_lt (measurable_snd.comp h1) (measurable_snd.comp h2)))
  convert h using 1
  ext p
  exact Prod.Lex.lt_iff

instance taggedValueMeasurableSup : MeasurableSup₂ TaggedValue where
  measurable_sup := by
    have h : Measurable (fun p : TaggedValue × TaggedValue => if p.1≤p.2 then p.2 else p.1) :=
      measurable_snd.ite measurableSet_taggedValue_le measurable_fst
    simpa only [max_def] using h

instance taggedValueMeasurableInf : MeasurableInf₂ TaggedValue where
  measurable_inf := by
    have h : Measurable (fun p : TaggedValue × TaggedValue => if p.1≤p.2 then p.1 else p.2) :=
      measurable_fst.ite measurableSet_taggedValue_le measurable_snd
    simpa only [min_def] using h

end FreeOrder.Upper.Ranks

/-!
# Filling numerical CDF jumps with continuous tags

Open-unit tags identify the vertical endpoint CDFs with the numerical open and
closed CDFs. Continuous variation along each tag interval therefore attains every
interior probability level, even at atoms. The general ordered transform then
has the actual uniform law.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace FreeOrder.Upper.Ranks

noncomputable def taggedNumericLaw (μ : Measure TaggedValue) : Measure ℝ :=
  μ.map (fun z => (ofLex z).1)

lemma measurable_taggedNumeric : Measurable (fun z : TaggedValue => (ofLex z).1) :=
  measurable_fst.comp measurable_ofTaggedValue

instance taggedNumericLaw_probability (μ : Measure TaggedValue) [IsProbabilityMeasure μ] : IsProbabilityMeasure (taggedNumericLaw μ) :=
  Measure.isProbabilityMeasure_map measurable_taggedNumeric.aemeasurable

lemma tagged_orderCDF_zero (μ : Measure TaggedValue) [IsProbabilityMeasure μ]
    (hTag : ∀ᵐ z ∂μ, (ofLex z).2∈Ioo (0:ℝ) 1) (x : ℝ) :
    orderCDF μ (toLex (x,0))=(taggedNumericLaw μ).real (Iio x) := by
  have hMap := map_measureReal_apply (μ:=μ) measurable_taggedNumeric (measurableSet_Iio (a:=x))
  have hEq : Iic (toLex (x,0) : TaggedValue) =ᵐ[μ] (fun z : TaggedValue => (ofLex z).1) ⁻¹' Iio x := by
    filter_upwards [hTag] with z hz
    apply propext
    change z≤(toLex (x,0) : TaggedValue) ↔ (ofLex z).1<x
    rw [Prod.Lex.le_iff]
    change ((ofLex z).1<x ∨ (ofLex z).1=x ∧ (ofLex z).2≤0) ↔ (ofLex z).1<x
    constructor
    · rintro (h|⟨_,h⟩)
      · exact h
      · linarith only [h,hz.1]
    · exact Or.inl
  exact (measureReal_congr hEq).trans hMap.symm

lemma tagged_orderCDF_one (μ : Measure TaggedValue) [IsProbabilityMeasure μ]
    (hTag : ∀ᵐ z ∂μ, (ofLex z).2∈Ioo (0:ℝ) 1) (x : ℝ) :
    orderCDF μ (toLex (x,1))=(taggedNumericLaw μ).real (Iic x) := by
  have hMap := map_measureReal_apply (μ:=μ) measurable_taggedNumeric (measurableSet_Iic (a:=x))
  have hEq : Iic (toLex (x,1) : TaggedValue) =ᵐ[μ] (fun z : TaggedValue => (ofLex z).1) ⁻¹' Iic x := by
    filter_upwards [hTag] with z hz
    apply propext
    change z≤(toLex (x,1) : TaggedValue) ↔ (ofLex z).1≤x
    rw [Prod.Lex.le_iff]
    change ((ofLex z).1<x ∨ (ofLex z).1=x ∧ (ofLex z).2≤1) ↔ (ofLex z).1≤x
    constructor
    · rintro (h|⟨h,_⟩)
      · exact h.le
      · exact h.le
    · intro h
      rcases lt_or_eq_of_le h with h|h
      · exact Or.inl h
      · exact Or.inr ⟨h,hz.2.le⟩
  exact (measureReal_congr hEq).trans hMap.symm

/-- Continuous tag slices attain every numerical CDF jump interval. -/
theorem tagged_orderCDF_uniform (μ : Measure TaggedValue) [IsProbabilityMeasure μ]
    (hTag : ∀ᵐ z ∂μ, (ofLex z).2∈Ioo (0:ℝ) 1)
    (hVertical : ∀ x : ℝ, ContinuousOn (fun u : ℝ => orderCDF μ (toLex (x,u))) (Icc (0:ℝ) 1)) :
    MeasurePreserving (orderCDF μ) μ Sample.uniformClock := by
  apply orderCDF_measurePreserving_uniform μ measurableSet_taggedValue_le
  intro q hq
  obtain ⟨x,hLeft,hRight,_⟩ := exists_cdf_probability_bracket (taggedNumericLaw μ) hq
  have hEnds : q∈Icc (orderCDF μ (toLex (x,0))) (orderCDF μ (toLex (x,1))) := by
    rw [tagged_orderCDF_zero μ hTag,tagged_orderCDF_one μ hTag]
    exact ⟨hLeft,hRight⟩
  obtain ⟨u,hu,hEq⟩ := intermediate_value_Icc zero_le_one (hVertical x) hEnds
  exact ⟨toLex (x,u),hEq⟩

end FreeOrder.Upper.Ranks

/-!
# Randomizing the jumps of an arbitrary real CDF

An independent uniform tag fills the interval between the strict and
closed CDF values at each atom. The resulting variable is uniform.
This supplies the auxiliary within-category points in calibration;
these points are used only for the analysis.
-/

open MeasureTheory Set Filter
open scoped Classical
namespace FreeOrder.Upper.Ranks

noncomputable def randomizedCDF (μ : Measure ℝ) (z : ℝ × ℝ) : ℝ :=
  μ.real (Iio z.1)+z.2*μ.real {z.1}

noncomputable def independentTaggedLaw (μ : Measure ℝ) : Measure TaggedValue :=
  (μ.prod Sample.uniformClock).map toLex

instance independentTaggedLaw_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (independentTaggedLaw μ) :=
  Measure.isProbabilityMeasure_map measurable_toTaggedValue.aemeasurable

lemma independentTaggedLaw_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x u : ℝ)
    (hu : u∈Icc (0:ℝ) 1) :
    orderCDF (independentTaggedLaw μ) (toLex (x,u))=randomizedCDF μ (x,u) := by
  rw [orderCDF,independentTaggedLaw,map_measureReal_apply measurable_toTaggedValue (by
    exact measurableSet_taggedValue_le.preimage (measurable_id.prodMk measurable_const))]
  have hSet : (toLex : ℝ × ℝ → TaggedValue) ⁻¹' Iic (toLex (x,u))=
      (Iio x×ˢSet.univ)∪({x}×ˢIic u) := by
    ext z
    change (toLex z : TaggedValue)≤toLex (x,u) ↔ _
    rw [Prod.Lex.le_iff]
    simp only [Set.mem_union,Set.mem_prod,Set.mem_Iio,Set.mem_univ,and_true,Set.mem_singleton_iff,Set.mem_Iic]
    rfl
  have hDisj : Disjoint (Iio x×ˢ(Set.univ : Set ℝ)) ({x}×ˢIic u) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨hz,_⟩ ⟨he,_⟩
    exact (ne_of_lt hz) (Set.mem_singleton_iff.mp he)
  rw [hSet,measureReal_union hDisj ((measurableSet_singleton x).prod measurableSet_Iic)]
  have hRect : (μ.prod Sample.uniformClock).real (Iio x×ˢ(Set.univ : Set ℝ))+
      (μ.prod Sample.uniformClock).real ({x}×ˢIic u)=
      μ.real (Iio x)+μ.real {x}*Sample.uniformClock.real (Iic u) := by
    simp only [Measure.real,Measure.prod_prod,ENNReal.toReal_mul,measure_univ,mul_one]
  rw [hRect,uniformClock_lowerCDF,min_eq_left hu.2,max_eq_left hu.1]
  exact congrArg (μ.real (Iio x)+·) (mul_comm _ _)

lemma independentTaggedLaw_tag_mem_open (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂independentTaggedLaw μ,(ofLex z).2∈Ioo (0:ℝ) 1 := by
  have hm : MeasurableSet {z : TaggedValue | (ofLex z).2∈Ioo (0:ℝ) 1} :=
    measurableSet_Ioo.preimage (measurable_snd.comp measurable_ofTaggedValue)
  apply (ae_map_iff measurable_toTaggedValue.aemeasurable hm).mpr
  exact measurePreserving_snd.quasiMeasurePreserving.ae uniformClock_mem_open_unit

lemma independentTaggedLaw_vertical_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ContinuousOn (fun u : ℝ => orderCDF (independentTaggedLaw μ) (toLex (x,u))) (Icc (0:ℝ) 1) := by
  have hF : Continuous (fun u : ℝ => μ.real (Iio x)+u*μ.real {x}) :=
    continuous_const.add (continuous_id.mul_const _)
  exact hF.continuousOn.congr (fun u hu => independentTaggedLaw_cdf μ x u hu)

/-- The randomized CDF has exactly the uniform law. Independence of the
tag is supplied by the product measure. -/
theorem randomizedCDF_measurePreserving (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (randomizedCDF μ) (μ.prod Sample.uniformClock) Sample.uniformClock := by
  have hTag := tagged_orderCDF_uniform (independentTaggedLaw μ)
    (independentTaggedLaw_tag_mem_open μ) (independentTaggedLaw_vertical_continuous μ)
  have hMap : MeasurePreserving (toLex : ℝ × ℝ → TaggedValue)
      (μ.prod Sample.uniformClock) (independentTaggedLaw μ) := ⟨measurable_toTaggedValue,rfl⟩
  have hMP := hTag.comp hMap
  have hEq : (fun z : ℝ × ℝ => orderCDF (independentTaggedLaw μ) (toLex z))=ᵐ[μ.prod Sample.uniformClock]
      randomizedCDF μ := by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae uniformClock_mem_open_unit] with z hz
    exact independentTaggedLaw_cdf μ z.1 z.2 ⟨hz.1.le,hz.2.le⟩
  have hm : Measurable (randomizedCDF μ) := by
    have hCDF : Measurable (fun x : ℝ => μ.real (Iio x)) :=
      (show Monotone (fun x : ℝ => μ.real (Iio x)) from
        fun _ _ hab => measureReal_mono (fun _ hx => lt_of_lt_of_le hx hab)).measurable
    have hClosed := measurable_orderCDF μ (measurableSet_le measurable_fst measurable_snd)
    have hAtom : Measurable (fun x : ℝ => μ.real {x}) := by
      have he (x : ℝ) : μ.real {x}=orderCDF μ x-μ.real (Iio x) := by
        have hU : Iic x=Iio x∪{x} := by ext y; simp only [Set.mem_Iic,Set.mem_union,Set.mem_Iio,Set.mem_singleton_iff,le_iff_lt_or_eq]
        have hd : Disjoint (Iio x) {x} := by simp
        rw [orderCDF,hU,measureReal_union hd (measurableSet_singleton x)]
        ring
      simp_rw [he]
      exact hClosed.sub hCDF
    exact (hCDF.comp measurable_fst).add (measurable_snd.mul (hAtom.comp measurable_fst))
  exact ⟨hm,by rw [← Measure.map_congr hEq]; exact hMP.map_eq⟩

lemma real_closedCDF_eq_strict_add_atom (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Iic x)=μ.real (Iio x)+μ.real {x} := by
  have hSet : Iic x=Iio x∪{x} := by
    ext y
    simp only [Set.mem_Iic,Set.mem_union,Set.mem_Iio,Set.mem_singleton_iff,le_iff_lt_or_eq]
  rw [hSet]
  exact measureReal_union (by simp : Disjoint (Iio x) {x}) (measurableSet_singleton x)

lemma randomizedCDF_mem_jump (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) {u : ℝ}
    (hu : u∈Icc (0:ℝ) 1) : randomizedCDF μ (x,u)∈Icc (μ.real (Iio x)) (μ.real (Iic x)) := by
  rw [real_closedCDF_eq_strict_add_atom]
  dsimp [randomizedCDF]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hu.1 measureReal_nonneg)
  · have hm := mul_le_mul_of_nonneg_right hu.2 (measureReal_nonneg (μ := μ) (s := {x}))
    linarith only [hm]

end FreeOrder.Upper.Ranks

/-!
# Mean of a uniform order statistic

The `r`-th smallest sample is tested against one fresh uniform clock.
The rank of that fresh identity is uniform, so Fubini gives the exact
mean `r/(m+1)` without a density calculation.
-/

open MeasureTheory Set
open scoped BigOperators Classical

namespace FreeOrder.Upper.Ranks


noncomputable def uniformQuantile (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) (a : Fin m → ℝ) : ℝ :=
  sampleOrderStatistic (m+1-r) (by omega) (by simpa using (show m+1-r≤m by omega)) a

lemma measurable_uniformQuantile (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) :
    Measurable (uniformQuantile m r hr0 hrm) := measurable_sampleOrderStatistic (m+1-r) (by omega) (by simpa using (show m+1-r≤m by omega))

lemma uniformQuantile_mem_unit (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) :
    ∀ᵐ a ∂Sample.clocksLaw m,uniformQuantile m r hr0 hrm a∈Icc (0:ℝ) 1 := by
  filter_upwards [Sample.clocks_mem_unitInterval (n:=m)] with a ha
  obtain ⟨i,hi⟩ := sampleOrderStatistic_attained (m+1-r) (by omega) (by simpa using (show m+1-r≤m by omega)) a
  change sampleOrderStatistic _ _ _ a∈Icc (0:ℝ) 1
  rw [hi]
  exact ha i

lemma integrable_uniformQuantile_pow (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) (p : ℕ) :
    Integrable (fun a => uniformQuantile m r hr0 hrm a^p) (Sample.clocksLaw m) := by
  apply Integrable.of_bound ((measurable_uniformQuantile m r hr0 hrm).pow_const p).aestronglyMeasurable 1
  filter_upwards [uniformQuantile_mem_unit m r hr0 hrm] with a ha
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ha.1 p)]
  exact pow_le_one₀ ha.1 ha.2

lemma freshClock_rank_iff_quantile (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) (t : ℝ) (a : Fin m → ℝ) :
    clockRank (Fin.cons t a) 0<r ↔ t≤uniformQuantile m r hr0 hrm a := by
  have hRank : clockRank (Fin.cons t a) 0=(Finset.univ.filter fun i => a i<t).card := by
    have hs (x : Fin (m+1) → ℝ) (i : Fin (m+1)) : clockRank x i=∑ j : Fin (m+1),if x j<x i then (1:ℕ) else 0 := by simp only [clockRank,Finset.sum_boole,Nat.cast_id]
    rw [hs,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,lt_self_iff_false,ite_false,zero_add,Finset.sum_boole,Nat.cast_id]
  rw [hRank,uniformQuantile,le_sampleOrderStatistic_iff]
  have hComp := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin m))) (fun j => t≤a j)
  simp only [Finset.card_univ,Fintype.card_fin,not_le] at hComp
  omega

lemma uniformClock_cons_measurePreserving (m : ℕ) :
    MeasurePreserving (fun z : ℝ × (Fin m → ℝ) => Fin.cons z.1 z.2)
      (Sample.uniformClock.prod (Sample.clocksLaw m)) (Sample.clocksLaw (m+1)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => Sample.uniformClock) 0).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0)
  convert h using 1
  · funext z
    ext i
    cases i using Fin.cases <;> rfl
  · rfl
  · rfl

/-- Exact first moment of the `r`-th smallest of `m` independent uniforms. -/
theorem integral_uniformQuantile (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) :
    (∫ a,uniformQuantile m r hr0 hrm a ∂Sample.clocksLaw m)=(r:ℝ)/((m:ℝ)+1) := by
  let f : (Fin (m+1) → ℝ) → ℝ := fun u => if clockRank u 0<r then 1 else 0
  have hf : Measurable f := Measurable.ite (measurableSet_lt (measurable_clockRank 0) measurable_const) measurable_const measurable_const
  have hp := uniformClock_cons_measurePreserving m
  have hI : Integrable (fun z : ℝ × (Fin m → ℝ) => f (Fin.cons z.1 z.2))
      (Sample.uniformClock.prod (Sample.clocksLaw m)) := Integrable.of_bound
    (hf.comp hp.measurable).aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun z => by dsimp [f]; split_ifs <;> norm_num))
  have hMap := integral_map (μ:=Sample.uniformClock.prod (Sample.clocksLaw m)) hp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hp.map_eq] at hMap
  calc
    _ = ∫ z : ℝ × (Fin m → ℝ),f (Fin.cons z.1 z.2) ∂Sample.uniformClock.prod (Sample.clocksLaw m) := by
      rw [integral_prod_symm _ hI]
      apply integral_congr_ae
      filter_upwards [uniformQuantile_mem_unit m r hr0 hrm] with a ha
      simp only [f]
      simp_rw [freshClock_rank_iff_quantile m r hr0 hrm]
      have he : (∫ t,if t≤uniformQuantile m r hr0 hrm a then (1:ℝ) else 0 ∂Sample.uniformClock)=
          Sample.uniformClock.real (Iic (uniformQuantile m r hr0 hrm a)) := by
        simpa only [Set.indicator_apply,mem_Iic,Pi.one_apply] using
          integral_indicator_one (μ:=Sample.uniformClock) (measurableSet_Iic (a:=uniformQuantile m r hr0 hrm a))
      rw [he,uniformClock_lowerCDF,min_eq_left ha.2,max_eq_left ha.1]
    _ = ∫ u,f u ∂Sample.clocksLaw (m+1) := hMap.symm
    _ = _ := by simpa only [Nat.cast_add,Nat.cast_one] using integral_clockRank_cutoff (0 : Fin (m+1)) (show r≤m+1 by omega)

end FreeOrder.Upper.Ranks

/-!
# Second moment of a uniform order statistic

Two fresh uniforms both lie below the empirical quantile exactly when
the corresponding two identities lie among the first `r+1` clocks.
Fubini and the pair-rank probability give the exact second moment.
-/

open MeasureTheory Set
open scoped BigOperators Classical

namespace FreeOrder.Upper.Ranks


lemma clockRank_cons_zero (t : ℝ) {m : ℕ} (a : Fin m → ℝ) :
    clockRank (Fin.cons t a) 0=(Finset.univ.filter fun i => a i<t).card := by
  have hs (x : Fin (m+1) → ℝ) (i : Fin (m+1)) : clockRank x i=∑ j : Fin (m+1),if x j<x i then (1:ℕ) else 0 := by
    simp only [clockRank,Finset.sum_boole,Nat.cast_id]
  rw [hs,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,lt_self_iff_false,ite_false,zero_add,Finset.sum_boole,Nat.cast_id]


lemma twoFreshClocks_rank_iff (m r : ℕ) (hr0 : 0<r) (hrm : r≤m)
    (t s : ℝ) (hts : t≠s) (a : Fin m → ℝ) :
    rankPairIndicator (r+1) (0 : Fin (m+2)) 1 (Fin.cons t (Fin.cons s a))=
      if t≤uniformQuantile m r hr0 hrm a ∧ s≤uniformQuantile m r hr0 hrm a then 1 else 0 := by
  let Ct := (Finset.univ.filter fun i : Fin m => a i<t).card
  let Cs := (Finset.univ.filter fun i : Fin m => a i<s).card
  have h0 : clockRank (Fin.cons t (Fin.cons s a)) 0=(if s<t then 1 else 0)+Ct := by
    rw [clockRank_cons_zero]
    have he : (Finset.univ.filter fun i : Fin (m+1) => (Fin.cons s a : Fin (m+1) → ℝ) i<t).card=
        ∑ i : Fin (m+1),if (Fin.cons s a : Fin (m+1) → ℝ) i<t then (1:ℕ) else 0 := by simp only [Finset.sum_boole,Nat.cast_id]
    rw [he,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Finset.sum_boole,Nat.cast_id,Ct]
  have h1 : clockRank (Fin.cons t (Fin.cons s a)) 1=(if t<s then 1 else 0)+Cs := by
    have hs (x : Fin (m+2) → ℝ) (i : Fin (m+2)) : clockRank x i=∑ j : Fin (m+2),if x j<x i then (1:ℕ) else 0 := by simp only [clockRank,Finset.sum_boole,Nat.cast_id]
    have hVal : (Fin.cons t (Fin.cons s a) : Fin (m+2) → ℝ) (1 : Fin (m+2))=s := rfl
    rw [hs,Fin.sum_univ_succ,Fin.sum_univ_succ]
    rw [hVal]
    simp only [Fin.cons_zero,Fin.cons_succ,Finset.sum_boole,Nat.cast_id,Cs,lt_self_iff_false,ite_false,zero_add]
  have hQt : Ct<r ↔ t≤uniformQuantile m r hr0 hrm a := by
    change (Finset.univ.filter fun i : Fin m => a i<t).card<r ↔ _
    rw [← clockRank_cons_zero]
    exact freshClock_rank_iff_quantile m r hr0 hrm t a
  have hQs : Cs<r ↔ s≤uniformQuantile m r hr0 hrm a := by
    change (Finset.univ.filter fun i : Fin m => a i<s).card<r ↔ _
    rw [← clockRank_cons_zero]
    exact freshClock_rank_iff_quantile m r hr0 hrm s a
  have h01 : (0 : Fin (m+2))≠1 := by intro h; have hv := congrArg Fin.val h; norm_num at hv
  have he : rankPairIndicator (r+1) (0 : Fin (m+2)) 1 (Fin.cons t (Fin.cons s a))=
      if clockRank (Fin.cons t (Fin.cons s a)) 0<r+1 ∧ clockRank (Fin.cons t (Fin.cons s a)) 1<r+1 then 1 else 0 := by simp [rankPairIndicator,h01]
  rw [he]
  simp only [h0,h1,← hQt,← hQs]
  congr 1
  apply propext
  rcases lt_or_gt_of_ne hts with h | h
  · have hCount : Ct≤Cs := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans h⟩
    simp only [not_lt.mpr h.le,if_false,h,if_true,zero_add]
    omega
  · have hCount : Cs≤Ct := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans h⟩
    simp only [h,if_true,not_lt.mpr h.le,if_false,zero_add]
    omega

lemma uniformClock_cons_two_measurePreserving (m : ℕ) :
    MeasurePreserving (fun z : (ℝ × ℝ) × (Fin m → ℝ) => Fin.cons z.1.1 (Fin.cons z.1.2 z.2))
      ((Sample.uniformClock.prod Sample.uniformClock).prod (Sample.clocksLaw m)) (Sample.clocksLaw (m+2)) :=
  (uniformClock_cons_measurePreserving (m+1)).comp
    (((MeasurePreserving.id Sample.uniformClock).prod (uniformClock_cons_measurePreserving m)).comp
      (measurePreserving_prodAssoc Sample.uniformClock Sample.uniformClock (Sample.clocksLaw m)))

/-- Exact second moment of the `r`-th smallest uniform sample. -/
theorem integral_uniformQuantile_sq (m r : ℕ) (hr0 : 0<r) (hrm : r≤m) :
    (∫ a,uniformQuantile m r hr0 hrm a^2 ∂Sample.clocksLaw m)=
      (r:ℝ)*((r:ℝ)+1)/(((m:ℝ)+1)*((m:ℝ)+2)) := by
  let f := rankPairIndicator (r+1) (0 : Fin (m+2)) 1
  have hf : Measurable f := measurable_rankPairIndicator _ _ _
  have hp := uniformClock_cons_two_measurePreserving m
  have hI : Integrable (fun z : (ℝ × ℝ) × (Fin m → ℝ) => f (Fin.cons z.1.1 (Fin.cons z.1.2 z.2)))
      ((Sample.uniformClock.prod Sample.uniformClock).prod (Sample.clocksLaw m)) :=
    Integrable.of_bound (hf.comp hp.measurable).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun z => by unfold f rankPairIndicator; split_ifs <;> norm_num))
  have hMap := integral_map (μ := (Sample.uniformClock.prod Sample.uniformClock).prod (Sample.clocksLaw m)) hp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hp.map_eq] at hMap
  calc
    _ = ∫ z : (ℝ × ℝ) × (Fin m → ℝ),f (Fin.cons z.1.1 (Fin.cons z.1.2 z.2))
        ∂(Sample.uniformClock.prod Sample.uniformClock).prod (Sample.clocksLaw m) := by
      rw [integral_prod_symm _ hI]
      apply integral_congr_ae
      filter_upwards [uniformQuantile_mem_unit m r hr0 hrm] with a ha
      have hneq : ∀ᵐ z : ℝ × ℝ ∂Sample.uniformClock.prod Sample.uniformClock,z.1≠z.2 := by
        apply (Measure.ae_prod_iff_ae_ae (p:=fun z : ℝ × ℝ => z.1≠z.2) (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
        exact Filter.Eventually.of_forall (fun t => Sample.uniformClock.ae_ne t |>.mono (fun s hs => Ne.symm hs))
      have he := integral_congr_ae (hneq.mono (fun z hz => twoFreshClocks_rank_iff m r hr0 hrm z.1 z.2 hz a))
      rw [he]
      have hRect : (∫ z : ℝ × ℝ,if z.1≤uniformQuantile m r hr0 hrm a ∧ z.2≤uniformQuantile m r hr0 hrm a then (1:ℝ) else 0
          ∂Sample.uniformClock.prod Sample.uniformClock)=
          (Sample.uniformClock.prod Sample.uniformClock).real (Iic (uniformQuantile m r hr0 hrm a) ×ˢ Iic (uniformQuantile m r hr0 hrm a)) := by
        simpa only [Set.indicator_apply,mem_prod,mem_Iic,Pi.one_apply] using
          integral_indicator_one (μ:=Sample.uniformClock.prod Sample.uniformClock) (measurableSet_Iic.prod measurableSet_Iic)
      rw [hRect,measureReal_prod_prod,uniformClock_lowerCDF,min_eq_left ha.2,max_eq_left ha.1,pow_two]
    _ = ∫ u,f u ∂Sample.clocksLaw (m+2) := hMap.symm
    _ = _ := by
      have h01 : (0 : Fin (m+2))≠1 := by intro h; have hv := congrArg Fin.val h; norm_num at hv
      have h := integral_rankPairIndicator (0 : Fin (m+2)) 1 h01 (show r+1≤m+2 by omega)
      convert h using 1
      push_cast
      ring

end FreeOrder.Upper.Ranks

/-!
# Calibration moments at a rounded empirical rank

Rounding `mρ` upward changes the mean of the selected uniform quantile
by at most `1/(m+1)`. Its mean-square error is at most `2/m`.
-/

open MeasureTheory Set
open scoped Classical

namespace FreeOrder.Upper.Ranks


/-- Exact uniform quantile moments imply explicit rounded-rank calibration errors. -/
theorem uniformQuantile_calibration_moments (m r : ℕ) (hr0 : 0<r) (hrm : r≤m)
    {ρ : ℝ} (hρ : ρ∈Icc (0:ℝ) 1) (hLower : (m:ℝ)*ρ≤r) (hUpper : (r:ℝ)≤(m:ℝ)*ρ+1) :
    |∫ a,uniformQuantile m r hr0 hrm a-ρ ∂Sample.clocksLaw m|≤1/((m:ℝ)+1) ∧
    (∫ a,(uniformQuantile m r hr0 hrm a-ρ)^2 ∂Sample.clocksLaw m)≤2/(m:ℝ) := by
  have hm : (0:ℝ)<m := by exact_mod_cast (lt_of_lt_of_le hr0 hrm)
  have hN : (0:ℝ)<(m:ℝ)+1 := by positivity
  have hN2 : (0:ℝ)<(m:ℝ)+2 := by positivity
  have hT : Integrable (uniformQuantile m r hr0 hrm) (Sample.clocksLaw m) := by
    simpa only [pow_one] using integrable_uniformQuantile_pow m r hr0 hrm 1
  have hT2 := integrable_uniformQuantile_pow m r hr0 hrm 2
  let b := (r:ℝ)/((m:ℝ)+1)-ρ
  have hbNum : |(r:ℝ)-((m:ℝ)+1)*ρ|≤1 := by
    rw [abs_le]
    constructor <;> nlinarith [hρ.1,hρ.2,hLower,hUpper]
  have hb : |b|≤1/((m:ℝ)+1) := by
    have he : b=((r:ℝ)-((m:ℝ)+1)*ρ)/((m:ℝ)+1) := by dsimp [b]; field_simp
    rw [he,abs_div,abs_of_pos hN]
    exact div_le_div_of_nonneg_right hbNum hN.le
  have hMean : (∫ a,uniformQuantile m r hr0 hrm a-ρ ∂Sample.clocksLaw m)=b := by
    rw [integral_sub hT (integrable_const _),integral_uniformQuantile]
    simp only [integral_const,probReal_univ,one_smul]
    rfl
  refine ⟨hMean ▸ hb,?_⟩
  have hSq : (∫ a,(uniformQuantile m r hr0 hrm a-ρ)^2 ∂Sample.clocksLaw m)=
      (r:ℝ)*((r:ℝ)+1)/(((m:ℝ)+1)*((m:ℝ)+2))-2*ρ*((r:ℝ)/((m:ℝ)+1))+ρ^2 := by
    have he (t : ℝ) : (t-ρ)^2=(t^2-2*ρ*t)+ρ^2 := by ring
    simp_rw [he]
    rw [integral_add (f:=fun a => uniformQuantile m r hr0 hrm a^2-2*ρ*uniformQuantile m r hr0 hrm a)
        (g:=fun _ => ρ^2) (hT2.sub (hT.const_mul (2*ρ))) (integrable_const _),
      integral_sub (f:=fun a => uniformQuantile m r hr0 hrm a^2) (g:=fun a => 2*ρ*uniformQuantile m r hr0 hrm a) hT2 (hT.const_mul (2*ρ)),
      integral_const_mul,integral_uniformQuantile,integral_uniformQuantile_sq]
    simp only [integral_const,probReal_univ,one_smul]
  have hVarEq : (r:ℝ)*((r:ℝ)+1)/(((m:ℝ)+1)*((m:ℝ)+2))-((r:ℝ)/((m:ℝ)+1))^2=
      (r:ℝ)*((m:ℝ)+1-r)/(((m:ℝ)+1)^2*((m:ℝ)+2)) := by field_simp; ring
  have hNum : (r:ℝ)*((m:ℝ)+1-r)≤((m:ℝ)+1)^2 := by nlinarith [sq_nonneg ((r:ℝ)-((m:ℝ)+1)/2)]
  have hVar : (r:ℝ)*((r:ℝ)+1)/(((m:ℝ)+1)*((m:ℝ)+2))-((r:ℝ)/((m:ℝ)+1))^2≤1/((m:ℝ)+2) := by
    rw [hVarEq]
    calc
      _ ≤ ((m:ℝ)+1)^2/(((m:ℝ)+1)^2*((m:ℝ)+2)) := div_le_div_of_nonneg_right hNum (by positivity)
      _ = _ := by field_simp
  have hbSq : b^2≤1/((m:ℝ)+1)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg b) hb 2
    simpa only [sq_abs,div_pow,one_pow] using h
  have hInv1 : 1/((m:ℝ)+2)≤1/(m:ℝ) := one_div_le_one_div_of_le hm (by linarith)
  have hInv2 : 1/((m:ℝ)+1)^2≤1/(m:ℝ) := one_div_le_one_div_of_le hm (by nlinarith [sq_nonneg (m:ℝ)])
  rw [hSq]
  have hAlgebra : (r:ℝ)*((r:ℝ)+1)/(((m:ℝ)+1)*((m:ℝ)+2))-2*ρ*((r:ℝ)/((m:ℝ)+1))+ρ^2=
      ((r:ℝ)*((r:ℝ)+1)/(((m:ℝ)+1)*((m:ℝ)+2))-((r:ℝ)/((m:ℝ)+1))^2)+b^2 := by dsimp [b]; ring
  rw [hAlgebra]
  calc
    _ ≤ 1/((m:ℝ)+2)+1/((m:ℝ)+1)^2 := add_le_add hVar hbSq
    _ ≤ 1/(m:ℝ)+1/(m:ℝ) := add_le_add hInv1 hInv2
    _ = _ := by ring

end FreeOrder.Upper.Ranks
