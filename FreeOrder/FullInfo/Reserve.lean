import FreeOrder.Certificate.StopBound

/-! A terminal attempt for each unused fraction of a label. In the
multiaffine representation, appending all such attempts gives the same
lower bound as discarding histories with two or more marked labels. -/
noncomputable section
open MeasureTheory Cert Cert.Path Cert.Order Cert.RealBridge Finset
namespace FreeOrder.FullInfo.Reserve

variable {I : Type*} [DecidableEq I] [Fintype I]

def remaining (z : I → ℝ) : Plan I → I → ℝ
  | [] => z
  | e::l => remaining (nextZ z e) l

lemma append_value (A : I → ℝ → ℝ) (z : I → ℝ) (l k : Plan I) :
    payout A univ z (l++k) = payout A univ z l + payout A univ (remaining z l) k := by
  induction l generalizing z with
  | nil => simp [remaining,payout]
  | cons e l ih =>
    rw [List.cons_append,payout,if_pos (mem_univ _),payout,if_pos (mem_univ _),
      ← nextZ,ih,remaining,add_assoc]

lemma end_product (z : I → ℝ) (l : Plan I) :
    payout (fun _ q => q) univ z l = (∏ i, z i) - ∏ i, remaining z l i := by
  induction l generalizing z with
  | nil => simp [payout,remaining]
  | cons e l ih =>
    rw [payout,if_pos (mem_univ _),← nextZ,ih,remaining]
    have he : (∏ i, nextZ z e i) =
        (∏ i, z i) - e.w * e.q * ∏ i ∈ univ.erase e.i, z i := by
      rw [nextZ,prodBump (mem_univ _),← Finset.mul_prod_erase _ z (mem_univ e.i)]
      ring
    rw [he]
    ring

omit [Fintype I] in
lemma remaining_upper (z : I → ℝ) (l : Plan I) (i : I) : remaining z l i ≤ z i := by
  induction l generalizing z with
  | nil => exact le_rfl
  | cons e l ih => exact (ih _).trans (smaller z e i)

omit [Fintype I] in
lemma remaining_lower (z : I → ℝ) (l : Plan I) (i : I) :
    z i - attempts i l ≤ remaining z l i := by
  induction l generalizing z with
  | nil => simp [attempts,remaining]
  | cons e l ih =>
    rw [remaining,attempts]
    apply le_trans _ (ih _)
    by_cases hi : e.i = i
    · rw [if_pos hi,← hi,nextZ,bumpEq]
      linarith only [mul_le_mul_of_nonneg_left e.qle e.wnn]
    · rw [if_neg hi,nextZ,bumpNe (Ne.symm hi),zero_add]

omit [Fintype I] in
lemma attempts_append (i : I) (l k : Plan I) :
    attempts i (l++k) = attempts i l + attempts i k := by
  induction l with
  | nil => simp [attempts]
  | cons e l ih => rw [List.cons_append,attempts,attempts,ih,add_assoc]

variable (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
def extra (i : I) : Event I := ⟨i,1,w i,zero_lt_one,le_rfl,hw i⟩

omit [Fintype I] in
lemma extra_attempt (l : List I) (hl : l.Nodup) (i : I) :
    attempts i (l.map (extra w hw)) = if i ∈ l then w i else 0 := by
  induction l with
  | nil => simp [attempts]
  | cons j l ih =>
    obtain ⟨hj,hl'⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,attempts,ih hl']
    by_cases he : j = i
    · subst j; simp [extra,hj]
    · simp [extra,he,Ne.symm he]

lemma terminal_pay (A : I → ℝ → ℝ) (hA : ∀ i, 0 ≤ A i 1)
    (l : List I) (z : I → ℝ) (hz : ∀ i, z i ≤ 1)
    (hn : ∀ i, attempts i (l.map (extra w hw)) ≤ z i)
    (hp : 1/4 + (l.map w).sum ≤ ∏ i, z i) :
    (l.map (fun i => w i * A i 1 / 4)).sum ≤ payout A univ z (l.map (extra w hw)) := by
  induction l generalizing z with
  | nil => simp [payout]
  | cons j l ih =>
    let e := extra w hw j
    let t := l.map (extra w hw)
    have hnext (i : I) : attempts i t ≤ nextZ z e i := by
      have h := hn i
      rw [List.map_cons,attempts] at h
      by_cases he : j = i
      · subst i
        change _ ≤ bump z j (-(w j * 1)) j
        rw [bumpEq,mul_one]
        simp only [extra, if_true] at h
        unfold t
        linarith
      · change _ ≤ bump z j (-(w j * 1)) i
        rw [bumpNe (Ne.symm he)]
        simpa only [extra,if_neg he,zero_add] using h
    have hnon (i : I) : 0 ≤ z i := (attemptsN i _).trans (hn i)
    let R := ∏ i ∈ univ.erase j, z i
    have hR : 0 ≤ R := prod_nonneg fun _ _ => hnon _
    have hR' : R ≤ 1 := prod_le_one (fun _ _ => hnon _) (fun _ _ => hz _)
    have heq : (∏ i, z i) = z j * R := (mul_prod_erase _ z (mem_univ j)).symm
    have hnew : (∏ i, nextZ z e i) = (z j - w j) * R := by
      rw [nextZ,prodBump (mem_univ _)]
      simp only [e,extra,mul_one,sub_eq_add_neg,R]
    rw [List.map_cons,List.sum_cons,heq] at hp
    have hs : 0 ≤ (l.map w).sum := List.sum_nonneg (fun v h => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact hw i)
    have hq : 1/4 ≤ R := by
      linarith only [hp,hs,hw j,mul_le_of_le_one_left hR (hz j)]
    have hstep : 1/4 + (l.map w).sum ≤ ∏ i, nextZ z e i := by
      rw [hnew]
      linarith only [hp, mul_le_of_le_one_right (hw j) hR']
    have hr := ih _ (fun i => (smaller z e i).trans (hz i)) hnext hstep
    rw [List.map_cons,List.sum_cons,List.map_cons,payout,if_pos (mem_univ _)]
    exact add_le_add (by
      change w j * A j 1 / 4 ≤ w j * A j 1 * R
      linarith only [mul_le_mul_of_nonneg_left hq (mul_nonneg (hw j) (hA j))]) hr


include hw in
/-- Appending attempts never requires a random choice between marks.
Their order can be fixed before any online observations. -/
theorem extend_with_reserve (A T : I → ℝ → ℝ) (ht : Bellman A T) (hA : ∀ i, 0 ≤ A i 1)
    (l : Plan I) (hz : ∀ i, attempts i l ≤ 1 - w i)
    (hs : payout (fun _ q => q) univ (fun _ => 1) l + (∑ i, w i) ≤ 3/4) :
    ∃ o : List I, o.Nodup ∧ payout A univ (fun _ => 1) l +
      (∑ i, w i * A i 1 / 4) ≤ evaluate T o := by
  let u := (univ : Finset I).toList
  let z := remaining (fun _ => (1:ℝ)) l
  have hq (i : I) : attempts i (u.map (extra w hw)) = w i := by
    rw [extra_attempt w hw _ (Finset.nodup_toList _),if_pos (show i ∈ u by simp [u])]
  have huse (i : I) : attempts i (l++u.map (extra w hw)) ≤ 1 := by
    rw [attempts_append,hq]
    linarith only [hz i]
  obtain ⟨o,ho,he⟩ := pureOrder ht _ huse
  rw [append_value] at he
  have hrem (i : I) : attempts i (u.map (extra w hw)) ≤ z i := by
    rw [hq]
    exact le_trans (by linarith only [hz i]) (remaining_lower (fun _ => (1:ℝ)) l i)
  have hprod : 1/4 + (u.map w).sum ≤ ∏ i, z i := by
    rw [end_product,prod_const_one] at hs
    rw [show (u.map w).sum = ∑ i, w i by simp [u,Finset.sum_map_toList]]
    unfold z
    linarith only [hs]
  have hh := terminal_pay w hw A hA u z (remaining_upper (fun _ => 1) l) hrem hprod
  rw [show (u.map (fun i => w i * A i 1 / 4)).sum = ∑ i, w i * A i 1 / 4 by
    simp [u,Finset.sum_map_toList]] at hh
  exact ⟨o,ho,(add_le_add le_rfl hh).trans he⟩

variable {p : I → Profile} {α : ℝ} {m : ℕ}

lemma spent_identity (hp : Family p) (hm : 0 < m) (l : Plan I)
    (h : ∀ A, payout A univ (fun _ => 1) l = γ α * (∑ t, earning A m t * size p m t)) :
    payout (fun _ q => q) univ (fun _ => 1) l = γ α := by
  rw [h]
  have he (t : I × Fin m) : earning (fun _ q => q) m t = 1 :=
    div_self (quotaIn hm t).1.ne'
  simp only [he,one_mul,Fintype.sum_prod_type,size,lengthSum _ hm,hp.totalμ,mul_one]

theorem family_with_reserve (hp : Family p) (ha : Params α) (hm : 0 < m)
    (A T : I → ℝ → ℝ) (ht : Bellman A T) (hA : ∀ i, 0 ≤ A i 1)
    (hload : ∀ i, IntegrableOn ((p i).rate α) (Set.Ioi 0) ∧
      (p i).Load α ≤ 1-(p i).a/2000) :
    ∃ o : List I, o.Nodup ∧ γ α * (∑ t, earning A m t * size p m t) +
      (∑ i, (p i).a * A i 1) / 8000 ≤ evaluate T o := by
  obtain ⟨l,hc,hv⟩ := hp.plan ha hm
  let d := fun i => (p i).a / 2000
  have hd (i : I) : 0 ≤ d i := div_nonneg (p i).ap.le (by norm_num)
  have hz (i : I) : attempts i l ≤ 1 - d i := by
    obtain ⟨hi,hu⟩ := hload i
    have he := hc i 1 ⟨zero_le_one,le_rfl⟩
    rw [massEnd] at he
    rw [Profile.Load,Profile.terminal] at hu
    unfold d
    linarith only [he,hu,attemptIntegral (p i) i l ha hi (hc i)]
  have hs : payout (fun _ q => q) univ (fun _ => 1) l + (∑ i, d i) ≤ 3/4 := by
    rw [spent_identity hp hm l hv,show (∑ i, d i) = 1/2000 by
      unfold d; rw [← Finset.sum_div,hp.totalA]]
    have hh : γ α ≤ 746/1000 := (div_le_iff₀ (add_pos zero_lt_one ha.pos)).mpr
      (by linarith only [ha.lo])
    linarith only [hh]
  obtain ⟨o,ho,he⟩ := extend_with_reserve d hd A T ht hA l hz hs
  rw [hv] at he
  refine ⟨o,ho,le_trans (le_of_eq ?_) he⟩
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by unfold d; ring

end FreeOrder.FullInfo.Reserve
end
