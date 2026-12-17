import FreeOrder.Certificate.AffOps

namespace Cert

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem B.Holds.par {b : B} {x : K} (h : b.Holds x) :
    ∃ u : K, |u| ≤ 1 ∧ x = val b.mid + val b.radius*u := by
  have hr := h.err
  have hn := (abs_nonneg _).trans hr
  rcases hn.eq_or_lt with h₀|hp
  · rw [← h₀,abs_nonpos_iff] at hr
    exact ⟨0, by simp, by rw [mul_zero,add_zero]; exact sub_eq_zero.mp hr⟩
  · refine ⟨(x-val b.mid)/val b.radius,?_,?_⟩
    · rw [abs_div,abs_of_pos hp]
      exact (div_le_iff₀ hp).mpr (by simpa only [one_mul] using hr)
    · rw [mul_div_cancel₀ _ hp.ne',add_sub_cancel]

theorem param {r a k u : K} {R P L W : B}
    (h₁ : R.Holds r) (h₂ : P.Holds a) (h₃ : L.Holds k) (h₄ : W.Holds u) :
    ∃ t : Four K, Inside t ∧ A.At t (A.varX R) r ∧ A.At t (A.varY P) a ∧
      A.At t (A.varZ L) k ∧ A.At t (A.varU W) u := by
  obtain ⟨x,hx,ex⟩ := h₁.par
  obtain ⟨y,hy,ey⟩ := h₂.par
  obtain ⟨z,hz,ez⟩ := h₃.par
  obtain ⟨v,hv,ev⟩ := h₄.par
  refine ⟨⟨x,y,z,v⟩,⟨hx,hy,hz,hv⟩,?_,?_,?_,?_⟩ <;>
    simp [A.At,A.lin,A.varX,A.varY,A.varZ,A.varU,ex,ey,ez,ev]

namespace A
variable {t : Four K} {a b : A} {x y : K}

theorem At.thin (ha : At t a x) {p : B} (hp : p.Holds x) :
    At t (a.thin p) x := by
  unfold A.thin
  split
  · exact ballAt hp
  · exact ha

theorem At.positive (ha : At t a x) (ht : Inside t) :
    At t a.positive (max 0 x) := by
  have h := ha.box ht
  unfold A.positive
  split
  · rename_i hi
    rw [max_eq_right (B.zero.compare h (by simpa [B.C,B.pt] using hi))]
    exact ha
  · split
    · rename_i hh
      rw [max_eq_left (h.nonpos hh)]
      exact zero
    · exact ballAt h.pos

theorem At.approx (ha : At t a x) (ht : Inside t)
    {F D : B} {f d : K} (hF : F.Holds f) (hD : D.Holds d) :
    At t (a.approx F D) (f+(x-val a.c)*d) :=
  (ballAt hF).add ((ha.sub (scalarAt _)).mul (ballAt hD) ht)

theorem At.inverse (ha : At t a x) (ht : Inside t) {h : B}
    (hb : h.Holds x) (hx : 0 < h.lo) :
    At t (a.inverse h) (1/x) := by
  unfold A.inverse
  split
  · rename_i hh
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    have hc := hh.1
    have hv := B.positiveVal (K:=K) hc
    have hx' := (B.positiveVal hx).trans_le hb.1
    have hf := (B.point (K:=K) a.c).flip hc
    have hd := (hf.mul (hb.flip hx)).neg
    have he : 1/x = 1/val a.c+(x-val a.c)*(-(1/val a.c*(1/x))) := by
      field_simp
      ring
    rw [he]
    exact ha.approx ht hf hd
  · exact ballAt (hb.flip hx)

theorem At.squash (ha : At t a x) (ht : Inside t) {h : B}
    (hb : h.Holds x) (hx : 0 ≤ x) :
    At t (a.squash h) (x/(1+x)) := by
  have hu : 0 < (B.C 1+h.pos).lo := by
    change 0 < 1*unit + max (0*unit) h.lo
    have h₁ : 0 < unit := by decide
    omega
  have he : 1-1/(1+x) = x/(1+x) := by
    have hn : 0 < 1+x := by positivity
    field_simp
    ring
  rw [← he]
  have hp := hb.pos
  rw [max_eq_right hx] at hp
  exact one.sub ((one.add ha).inverse ht (B.one.add hp) hu)

theorem At.combo (ha : At t a x) (hb : At t b y) (ht : Inside t)
    {s : B} {q : K} (hs : s.Holds q) :
    x+q*y ≤ val (max (a+A.scale s.lo b).box.hi (a+A.scale s.hi b).box.hi) := by
  have h₁ := ((ha.add (hb.scale s.lo ht)).box ht).2
  have h₂ := ((ha.add (hb.scale s.hi ht)).box ht).2
  rcases le_total 0 y with hn|hn
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs.2 hn)).trans
      (h₂.trans (val_mono (le_max_right _ _)))
  · exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right hs.1 hn)).trans
      (h₁.trans (val_mono (le_max_left _ _)))

end A
end Cert
