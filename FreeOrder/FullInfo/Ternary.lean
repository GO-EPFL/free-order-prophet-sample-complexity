import FreeOrder.FullInfo.PackedAssemble

/-! Kronecker substitution for pointwise multiplication. Encoding binary
indices as ternary integers leaves a block between the two halves. In a
product the two mixed terms land entirely in the intervening block. -/
namespace FreeOrder.FullInfo.Packed.Ternary

def gap (k : Nat) := base^(3^k)

def spread : Nat → Nat → Nat
  | 0,x => x % base
  | k+1,x =>
    spread k x + gap k * spread k (x >>> (128*2^k))

def diagonal : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,i => if i < 2^k then diagonal k i else 3^k + diagonal k (i-2^k)

def height : Nat → Nat
  | 0 => 2^60
  | k+1 => height k + gap k * height k

theorem gap_pos (k : Nat) : 3 ≤ gap k :=
  Nat.le_trans (by decide +kernel : 3 ≤ base)
    (by have h := Nat.pow_le_pow_right base_pos (Nat.pow_pos (by decide : 0 < 3) (n:=k))
        simpa only [Nat.pow_one,gap] using h)

theorem gap_next (k : Nat) : gap (k+1) = gap k * gap k * gap k := by
  rw [gap,gap,Nat.pow_succ,Nat.pow_mul]
  exact show _ ^ 3 = _ by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]

theorem bound_step {a b h : Nat} (hb : 3 ≤ b) (ha : 2*a*(h*h) ≤ b) :
    a*((h+b*h)*(h+b*h)) ≤ b*b*b := by
  have h1 : (1+b)*(1+b) ≤ 2*(b*b) := by
    have ht := Nat.mul_le_mul hb (Nat.le_refl b)
    have hh : 2*b+1 ≤ b*b := by omega
    grind
  have h2 := Nat.mul_le_mul_right (h*h) h1
  have h3 := Nat.mul_le_mul_left a h2
  have h4 := Nat.mul_le_mul_right (b*b) ha
  grind

theorem height_limit (k : Nat) (hk : k ≤ 8) :
    2^(8-k)*(height k*height k) ≤ gap k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [gap_next,height]
    apply bound_step (gap_pos k)
    rw [← Nat.pow_succ',show (8-(k+1)).succ=8-k by omega]
    exact ih (by omega)

theorem fits {k : Nat} (hk : k < 8) : 2*(height k*height k) ≤ gap k := by
  apply Nat.le_trans _ (height_limit k (by omega))
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 8-k)
  rw [Nat.pow_one] at h
  exact Nat.mul_le_mul_right _ h

def Small (k x : Nat) := ∀ i < 2^k, lane x i < 2^60

variable {k x y i : Nat}
theorem Small.left (h : Small (k+1) x) : Small k x := by
  intro i hi
  exact h i (by rw [Nat.pow_succ];omega)

theorem Small.right (h : Small (k+1) x) : Small k (x >>> (128*2^k)) := by
  intro i hi
  rw [lane_right]
  exact h _ (by rw [Nat.pow_succ];omega)

theorem Small.limit (h : Small k x) : spread k x ≤ height k := by
  induction k generalizing x with
  | zero => exact Nat.le_of_lt (by simpa [spread,height,lane_zero] using h 0 (by decide))
  | succ k ih =>
    rw [spread,height]
    exact Nat.add_le_add (ih h.left) (Nat.mul_le_mul_left _ (ih h.right))

theorem Small.mul_lt (hx : Small k x) (hy : Small k y) (hk : k < 8) :
    spread k x * spread k y < gap k := by
  have ha := Nat.mul_le_mul hx.limit hy.limit
  have hb := fits hk
  have hg := gap_pos k
  omega

theorem Small.mix_lt {u v : Nat} (hx : Small k x) (hy : Small k y)
    (hu : Small k u) (hv : Small k v) (hk : k < 8) :
    spread k x * spread k y + spread k u * spread k v < gap k := by
  have ha := Nat.mul_le_mul hx.limit hy.limit
  have hb := Nat.mul_le_mul hu.limit hv.limit
  have hh : 0 < height k := by
    clear ha hb hx hy hu hv hk
    induction k with
    | zero => decide +kernel
    | succ k ih => rw [height]; exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
  have he : spread k x < height k := by
    clear ha hb hh hy hu hv hk
    induction k generalizing x with
    | zero => simpa [spread,height,lane_zero] using hx 0 (by decide)
    | succ k ih =>
      rw [spread,height]
      exact Nat.add_lt_add_of_lt_of_le (ih hx.left) (Nat.mul_le_mul_left _ hx.right.limit)
  have hf := Nat.mul_lt_mul_of_pos_right he hh
  have hg := Nat.mul_le_mul_left (spread k x) hy.limit
  have ht := fits hk
  omega

theorem diagonal_lt {i : Nat} (k : Nat) (hi : i < 2^k) : 2*diagonal k i < 3^k := by
  induction k generalizing i with
  | zero => simp [diagonal]
  | succ k ih =>
    rw [diagonal,Nat.pow_succ]
    rw [Nat.pow_succ] at hi
    split
    · rename_i h
      have := ih h
      omega
    · have := ih (i:=i-2^k) (by omega)
      omega

theorem low_mod {a b j : Nat} (hj : i < j) : lane (a+base^j*b) i = lane a i := by
  rw [lane,lane,← Nat.mod_mul_right_div_self _ _ base,← Nat.pow_succ,
    ← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow base hj),Nat.add_mul_mod_self_left,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow base hj),Nat.pow_succ,Nat.mod_mul_right_div_self]

theorem high_mod {a b j : Nat} (ha : a < base^j) :
    lane (a+base^j*b) (j+i) = lane b i := by
  rw [lane,Nat.pow_add,← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.pow_pos base_pos),Nat.div_eq_of_lt ha,Nat.zero_add]
  rfl

theorem rearrange (a b c d t : Nat) :
    (a+t*b)*(c+t*d) = a*c+t*(a*d+b*c+t*(b*d)) := by grind

theorem diagonal_product (hx : Small k x) (hy : Small k y) (hk : k ≤ 8) (hi : i < 2^k) :
    lane (spread k x * spread k y) (2*diagonal k i) = lane x i * lane y i := by
  induction k generalizing i x y with
  | zero =>
    have he : i = 0 := by simp at hi;omega
    subst i
    have ha := hx 0 (by decide)
    have hb := hy 0 (by decide)
    simp only [lane_zero] at ha hb
    rw [diagonal,Nat.mul_zero,lane_zero,lane_zero,lane_zero,spread,spread,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt ha)
        (Nat.le_of_lt hb)) (by decide +kernel))]
  | succ k ih =>
    rw [spread,spread,rearrange,diagonal]
    rw [Nat.pow_succ] at hi
    split
    · rename_i h
      rw [gap,low_mod (diagonal_lt k h)]
      exact ih hx.left hy.left (by omega) h
    · have h : i-2^k < 2^k := by omega
      have h1 := hx.left.mul_lt hy.left (by omega)
      have h2 := hx.left.mix_lt hy.right hx.right hy.left (by omega)
      rw [show 2*(3^k+diagonal k (i-2^k)) = 3^k+(3^k+2*diagonal k (i-2^k)) by omega,gap,high_mod h1,high_mod h2,
        ih hx.right hy.right (by omega) h,lane_right,lane_right,
        Nat.sub_add_cancel (by omega : 2^k ≤ i)]

theorem Small.fits_gap (hx : Small k x) (hk : k ≤ 8) : spread k x < gap k := by
  have a := hx.limit
  have hb := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2)))
    (height_limit k hk)
  have hc := gap_pos k
  have ht : height k < gap k := by
    by_cases h : height k ≤ 1
    · omega
    have hd := Nat.mul_le_mul_right (height k) (by omega : 2 ≤ height k)
    omega
  omega

theorem spread_low {j : Nat} (hi : i < 3^k) :
    lane (spread (k+1) j) i = lane (spread k j) i := by
  rw [spread,gap,low_mod hi]

theorem spread_high (hx : Small (k+1) x) (hk : k ≤ 8) (j : Nat) :
    lane (spread (k+1) x) (3^k+j) = lane (spread k (x >>> (128*2^k))) j := by
  rw [spread,gap,high_mod (hx.left.fits_gap hk)]

theorem spread_source (k i : Nat) (hk : k ≤ 8) :
    (∀ x, Small k x → lane (spread k x) i = 0) ∨
    ∃ j < 2^k, ∀ x, Small k x → lane (spread k x) i = lane x j := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero =>
      exact .inr ⟨0,by decide,fun x _ => by simp [lane_zero,spread]⟩
    | succ i =>
      left
      intro x hx
      apply lane_high
      exact Nat.lt_of_lt_of_le (hx.fits_gap hk) (Nat.pow_le_pow_right base_pos (by simp))
  | succ k ih =>
    by_cases h : i < 3^k
    · rcases ih i (by omega) with H|⟨j,hj,H⟩
      · exact .inl (fun x hx => (spread_low h).trans (H x hx.left))
      · exact .inr ⟨j,by rw [Nat.pow_succ];omega,fun x hx => (spread_low h).trans (H x hx.left)⟩
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rcases ih a (by omega) with H|⟨j,hj,H⟩
      · exact .inl (fun x hx => (spread_high hx (by omega) a).trans (H _ hx.right))
      · refine .inr ⟨j+2^k,by rw [Nat.pow_succ];omega,fun x hx => ?_⟩
        rw [spread_high hx (by omega),H _ hx.right,lane_right]

theorem spread_at (hx : Small k x) (hk : k ≤ 8) (hi : i < 2^k) :
    lane (spread k x) (diagonal k i) = lane x i := by
  induction k generalizing x i with
  | zero =>
    have : i = 0 := by simp at hi;omega
    simp [this,spread,diagonal,lane_zero]
  | succ k ih =>
    rw [diagonal]
    rw [Nat.pow_succ] at hi
    split
    · rename_i h
      have h1 := diagonal_lt k h
      rw [spread_low (by omega : diagonal k i < 3^k),ih hx.left (by omega) h]
    · have hl : 2^k ≤ i := by omega
      rw [spread_high hx (by omega),ih hx.right (by omega) (by omega),lane_right,Nat.sub_add_cancel hl]

def tags : Nat → Nat
  | 0 => 0
  | n+1 => tags n + base^n*(n+1)

theorem lane_tags {n : Nat} (hi : i < n) (hn : n < base) : lane (tags n) i = i+1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · rw [tags,low_mod h,ih h (by omega)]
    · have he : i = n := by omega
      subst i
      have hbound (a : Nat) (ha : a < base) : tags a < base^a := by
        induction a with
        | zero => simp [tags]
        | succ a ih =>
          rw [tags,Nat.pow_succ]
          have hh := Nat.mul_le_mul_left (base^a) ha
          rw [Nat.mul_succ] at hh
          have := ih (by omega)
          omega
      rw [tags,lane,Nat.add_mul_div_left _ _ (Nat.pow_pos base_pos),Nat.div_eq_of_lt (hbound _ (by omega)),
        Nat.zero_add,Nat.mod_eq_of_lt hn]

theorem lane_mod {n : Nat} (hi : i < n) (x : Nat) :
    lane (x % base^n) i = lane x i := by
  simpa only [joinWord,Nat.zero_shiftLeft,Nat.add_zero] using joinWord_left hi x 0

theorem lane_complete {n : Nat} (hx : x < base^n) (hy : y < base^n)
    (h : ∀ i < n, lane x i = lane y i) : x = y := by
  induction n generalizing x y with
  | zero => simp at hx hy;omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    rw [lane_zero,lane_zero] at h0
    rw [Nat.pow_succ] at hx hy
    have hx' := (Nat.div_lt_iff_lt_mul base_pos).mpr hx
    have hy' := (Nat.div_lt_iff_lt_mul base_pos).mpr hy
    have h1 := ih hx' hy' (fun i hi => by rw [← lane_next,← lane_next]; exact h _ (by omega))
    have hx2 := Nat.mod_add_div x base
    have hy2 := Nat.mod_add_div y base
    rw [h0,h1] at hx2
    omega

theorem tags_fit {n : Nat} (hn : n < base) : tags n < base^n := by
  induction n with
  | zero => simp [tags]
  | succ n ih =>
    rw [tags,Nat.pow_succ]
    have hh := Nat.mul_le_mul_left (base^n) hn
    rw [Nat.mul_succ] at hh
    have := ih (by omega)
    omega

theorem sizes (hk : k ≤ 8) : 2^k ≤ 3^k ∧ 3^k < base ∧ 2^k < 2^60 :=
  ⟨Nat.pow_le_pow_left (by decide) k,
   Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk) (by decide +kernel),
   Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk) (by decide +kernel)⟩

theorem tag_small (hk : k ≤ 8) : Small k (tags (2^k)) := by
  obtain ⟨ha,hb,hc⟩ := sizes hk
  intro i hi
  rw [lane_tags hi (Nat.lt_of_le_of_lt ha hb)]
  omega

def dilute (k : Nat) (st : List Stage) (x : Nat) :=
  shuffle st (x % base^(2^k)) % gap k

def expandOK (k : Nat) (st : List Stage) :=
  st.all (Stage.ok (3^k)) && (dilute k st (tags (2^k)) == spread k (tags (2^k)))

theorem dilute_correct {st : List Stage} (hk : k ≤ 8) (hs : expandOK k st = true)
    (hx : Small k x) : dilute k st x = spread k x := by
  obtain ⟨ha,hb,hc⟩ := sizes hk
  have hb' := Nat.lt_of_le_of_lt ha hb
  obtain ⟨ht,he⟩ := Bool.and_eq_true_iff.mp hs
  refine lane_complete (n:=3^k) (Nat.mod_lt _ (Nat.pow_pos base_pos)) (hx.fits_gap hk) ?_
  intro i hi
  obtain ⟨j,hj,hr⟩ := routed ht hi
  have eq := congrArg (fun z => lane z i) (beq_iff_eq.mp he)
  simp only [dilute,gap,lane_mod hi,hr,Nat.mod_eq_of_lt (tags_fit hb')] at eq ⊢
  rcases spread_source k i hk with h|⟨m,hm,h⟩
  · rw [h _ (tag_small hk)] at eq
    have hge : 2^k ≤ j := by
      by_cases hl : j < 2^k
      · rw [lane_tags hl hb'] at eq
        omega
      omega
    rw [h x hx]
    exact lane_high (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos base_pos))
      (Nat.pow_le_pow_right base_pos hge))
  · rw [h _ (tag_small hk),lane_tags hm hb'] at eq
    have hlt : j < 2^k := by
      by_cases hl : j < 2^k
      · exact hl
      have ht := lane_high (i:=j) (Nat.lt_of_lt_of_le (tags_fit hb')
        (Nat.pow_le_pow_right base_pos (by omega)))
      omega
    rw [lane_tags hlt hb'] at eq
    rw [h x hx,lane_mod hlt,show j = m by omega]

def gatherTags (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => gatherTags k n + base^n*(2*diagonal k n+1)

theorem gatherTags_fit {n : Nat} (hk : k ≤ 8) (hn : n ≤ 2^k) :
    gatherTags k n < base^n := by
  induction n with
  | zero => simp [gatherTags]
  | succ n ih =>
    rw [gatherTags,Nat.pow_succ]
    have hh := Nat.mul_le_mul_left (base^n) (Nat.lt_of_le_of_lt (diagonal_lt k hn) (sizes hk).2.1)
    rw [Nat.mul_succ] at hh
    have := ih (by omega)
    omega

theorem lane_gatherTags {n : Nat} (hk : k ≤ 8) (hn : n ≤ 2^k) (hi : i < n) :
    lane (gatherTags k n) i = 2*diagonal k i+1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · rw [gatherTags,low_mod h,ih (by omega) h]
    · have he : i = n := by omega
      subst i
      rw [gatherTags,lane,Nat.add_mul_div_left _ _ (Nat.pow_pos base_pos),
        Nat.div_eq_of_lt (gatherTags_fit hk (by omega)),Nat.zero_add,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (diagonal_lt k hn) (sizes hk).2.1)]

def compress (k : Nat) (st : List Stage) (x : Nat) := shuffle st x % base^(2^k)
def contractOK (k : Nat) (st : List Stage) :=
  st.all (Stage.ok (3^k)) && (compress k st (tags (3^k)) == gatherTags k (2^k))

theorem compress_correct {st : List Stage} (hk : k ≤ 8) (hs : contractOK k st = true)
    (hi : i < 2^k) (x : Nat) :
    lane (compress k st x) i = lane x (2*diagonal k i) := by
  obtain ⟨ha,hb,_⟩ := sizes hk
  obtain ⟨ht,he⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨j,hj,hr⟩ := routed ht (Nat.lt_of_lt_of_le hi ha)
  have eq := congrArg (fun z => lane z i) (beq_iff_eq.mp he)
  simp only [compress,lane_mod hi,hr,lane_tags hj hb,lane_gatherTags hk (Nat.le_refl _) hi] at eq ⊢
  rw [show j = 2*diagonal k i by omega]

structure Network where
  k : Nat
  up : List Stage
  down : List Stage

def Network.ok (r : Network) :=
  r.k ≤ 8 && expandOK r.k r.up && contractOK r.k r.down

def Network.mul (r : Network) (x y : Nat) :=
  compress r.k r.down (dilute r.k r.up x * dilute r.k r.up y)

theorem Network.correct {r : Network} (hr : r.ok = true)
    (hx : Small r.k x) (hy : Small r.k y) (hi : i < 2^r.k) :
    lane (r.mul x y) i = lane x i * lane y i := by
  simp only [Network.ok,Bool.and_eq_true,decide_eq_true_eq] at hr
  obtain ⟨⟨hk,hu⟩,hd⟩ := hr
  rw [Network.mul,compress_correct hk hd hi,dilute_correct hk hu hx,dilute_correct hk hu hy,
    diagonal_product hx hy hk hi]

theorem small_pad {n : Nat} (h : bounded n 60 x = true) (k : Nat) :
    Small k (x % base^n) := by
  intro i _
  by_cases hi : i < n
  · rw [lane_mod hi]
    exact lane_bounded hi (by decide +kernel) h
  · rw [lane_high (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos base_pos))
      (Nat.pow_le_pow_right base_pos (by omega : n ≤ i)))]
    decide +kernel

def Network.limited (r : Network) (n x y : Nat) :=
  r.mul (x % base^n) (y % base^n) % base^n

theorem Network.limited_correct {r : Network} {n : Nat} (hr : r.ok = true) (hn : n ≤ 2^r.k)
    (hx : bounded n 60 x = true) (hy : bounded n 60 y = true) (hi : i < n) :
    lane (r.limited n x y) i = lane x i * lane y i := by
  rw [limited,lane_mod hi,correct hr (small_pad hx _) (small_pad hy _) (Nat.lt_of_lt_of_le hi hn),
    lane_mod hi,lane_mod hi]

end FreeOrder.FullInfo.Packed.Ternary
