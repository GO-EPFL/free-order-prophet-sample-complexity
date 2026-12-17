import FreeOrder.Certificate.CacheSound

namespace Cert.Large
open B
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {p : Clock K} {log : K → K} {c : Cache} {r : K} {a : B}

structure Interior (a : B) : Prop where
  lo : 0 ≤ a.lo
  hi : a.hi ≤ 24*unit

theorem interiorReal (ha : a.Holds r) (h : Interior a) : 0 ≤ r ∧ r ≤ 24 :=
  ⟨(show (0:K) ≤ val a.lo by simpa using (val_mono (K:=K) h.lo)).trans ha.1,
    ha.2.trans ((val_mono h.hi).trans (by norm_num))⟩

theorem vPointSound (hp : Smooth p log) (hc : Reliable c p log) {m : Int} (hm : 0 ≤ m) :
    (vPoint c m).Holds (p.v (val m)) := by
  have hr : (0:K) ≤ val m := by simpa using val_mono (K:=K) hm
  have ht := vLe hp.toRegular hr
  unfold vPoint
  dsimp only
  split
  · exact pctBounds (hp.pos _ hr) ht
  · rename_i hn
    simp only [Bool.or_eq_true, decide_eq_true_eq,not_or,not_lt] at hn
    have hl := knotNonneg (K:=K) (index m)
    have hd : 0 ≤ (val (m-knot (index m)):K) := by
      rw [val_sub]
      exact sub_nonneg.mpr (indexLo hm)
    have dt := point (K:=K) (m-knot (index m))
    have h₀ := (halfH.mul dt).mul dt
    have htay := hp.Taylor _ hd
    have hT : (C 1-pt (m-knot (index m))+⟨0,((half*pt (m-knot (index m)))*
        pt (m-knot (index m))).hi⟩).Holds (p.v (val (m-knot (index m)))) := by
      let δ : K := val (m-knot (index m))
      have he : (⟨0,((half*pt (m-knot (index m)))*pt (m-knot (index m))).hi⟩:B).Holds
          (p.v δ-(1-δ)) := by
        refine ⟨?_,(show p.v δ-(1-δ) ≤ (1/2)*δ*δ by
          unfold δ; linarith only [htay.2]).trans h₀.2⟩
        change val 0 ≤ _
        rw [val_zero]
        exact sub_nonneg.mpr htay.1
      rw [show p.v (val (m-knot (index m))) = (1-δ)+(p.v δ-(1-δ)) by ring]
      exact (one.sub dt).add he
    have hx := (hc (index m) hn.2).v.mul hT
    rw [← hp.prod _ _ hl hd,val_sub,add_sub_cancel] at hx
    exact hx.pct (hp.pos _ hr) ht

theorem orderOk (h : a.Holds r) : a.lo ≤ a.hi :=
  le_of_not_gt (fun hn => lt_irrefl _ (h.compareLt h hn))

theorem loReal (h : a.Holds r) (hl : 0 ≤ a.lo) : 0 ≤ r :=
  (show (0:K) ≤ val a.lo by simpa using val_mono (K:=K) hl).trans h.1

theorem vRangeSound (hp : Smooth p log) (hc : Reliable c p log)
    (h : a.Holds r) (hl : 0 ≤ a.lo) : (vRange c a).Holds (p.v r) :=
  ⟨(vPointSound hp hc (hl.trans (orderOk h))).1.trans
    (hp.anti _ _ (loReal h hl) h.2),
    (hp.anti _ _ (by simpa using val_mono (K:=K) hl) h.1).trans (vPointSound hp hc hl).2⟩

theorem FPointSound (hp : Smooth p log) (hc : Reliable c p log)
    {m : Int} (hm : 0 ≤ m) : (FPoint c m).Holds (F p (val m)) := by
  have h := F_unit hp (show (0:K) ≤ val m by simpa using val_mono (K:=K) hm)
  exact (one.sub ((one.add (point _)).mul (vPointSound hp hc hm))).pct h.1 h.2

theorem FRangeSound (hp : Smooth p log) (hc : Reliable c p log)
    (h : a.Holds r) (hl : 0 ≤ a.lo) : (FRange c a).Holds (F p r) :=
  ⟨(FPointSound hp hc hl).1.trans
    (hp.Frise _ _ (by simpa using val_mono (K:=K) hl) h.1),
    (hp.Frise _ _ (loReal h hl) h.2).trans (FPointSound hp hc (hl.trans (orderOk h))).2⟩

theorem FRangeUnit (c : Cache) (a : B) :
    0 ≤ (FRange c a).lo ∧ (FRange c a).hi ≤ unit :=
  ⟨le_max_left _ _,min_le_left _ _⟩

theorem fPointSound (hp : Smooth p log) (hc : Reliable c p log) {m : Int}
    (hl : 0 ≤ m) (hu : m ≤ 24*unit) :
    (fPoint c m).Holds (φ p (val m)) := by
  let i := index m
  have hrs : (0:K) ≤ val m := by simpa using val_mono (K:=K) hl
  have hi : i+1 ≤ emax := indexStop hu
  obtain ⟨z,h₁,h₂,he⟩ := hp.mvPhi _ _ hrs (knotNonneg i)
  rw [min_eq_right (indexLo hl)] at h₁
  rw [max_eq_left (indexLo hl)] at h₂
  have hz := (knotNonneg _).trans h₁
  have hd : ((row c i).dphi.hull (row c (i+1)).dphi).Holds (dφ p z) :=
    ⟨((hc i (Nat.le_of_succ_le hi)).dphi.hullL).1.trans
      (hp.dRise _ _ (knotNonneg _) h₁),
      (hp.dRise _ _ hz (h₂.trans (indexHi hl))).trans ((hc (i+1) hi).dphi.hullR).2⟩
  have h₀ := (hc i (Nat.le_of_succ_le hi)).phi.add ((point (m-knot i)).mul hd)
  rw [val_sub] at h₀
  rw [he]
  exact h₀

theorem fRangeSound (hp : Smooth p log) (hc : Reliable c p log)
    (h : a.Holds r) (hr : Interior a) : (fRange c a).Holds (φ p r) :=
  ⟨(fPointSound hp hc hr.lo ((orderOk h).trans hr.hi)).1.trans
    (hp.phiRise _ _ (by simpa using val_mono (K:=K) hr.lo) h.1),
    (hp.phiRise _ _ (loReal h hr.lo) h.2).trans
      (fPointSound hp hc (hr.lo.trans (orderOk h)) hr.hi).2⟩

theorem mSound (hp : Regular p) (h : a.Holds r) (hr : r ≤ 1) :
    (M a).Holds (priceF p r) := by
  have h₀ : 1/16 ≤ 1+p.a-r := le_trans (by norm_num) (Hpos hp hr)
  exact (((one.add hp.alphaH).sub h).recip h₀).sub (tauH.mul h)

theorem MRangeSound (hp : Regular p) (h : a.Holds r)
    (hl : 0 ≤ a.lo) (hu : a.hi ≤ unit) :
    (MRange a).Holds (priceF p r) := by
  have h₀ : (0:K) ≤ val a.lo := by simpa using val_mono (K:=K) hl
  have h₁ : (val a.hi:K) ≤ 1 := by simpa using val_mono (K:=K) hu
  exact ⟨(mSound hp (point _) (h.1.trans (h.2.trans h₁))).1.trans
    (priceMono hp h₀ h.1 (h.2.trans h₁)),
    (priceMono hp (h₀.trans h.1) h.2 h₁).trans (mSound hp (point _) h₁).2⟩

theorem avgSound (hp : Smooth p log) (hc : Reliable c p log)
    (h : a.Holds r) (hr : Interior a) : (inc c Sample.U a).Holds (p.U r) :=
  incSound h hr.lo hr.hi hp.mono (fun i hi => (hc i hi).U)

end Cert.Large
