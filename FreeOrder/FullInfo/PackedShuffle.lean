import FreeOrder.FullInfo.PackedBridge
/-! Permuting 128-bit lanes under a machine-checked switch network.
A switch layer swaps the selected pairs at stride d, enabling bulk
gathering from an ordered table without reducing each lookup separately. -/
namespace FreeOrder.FullInfo.Packed

def switch (d selectMask x : Nat) : Nat :=
  let swaps := (x ^^^ (x >>> (128*d))) &&& selectMask
  x ^^^ swaps ^^^ (swaps <<< (128*d))

theorem lane_xor (x y i : Nat) :
    lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  induction i generalizing x y with
  | zero =>
    rw [lane_zero,lane_zero,lane_zero,base]
    exact Nat.xor_mod_two_pow
  | succ i ih =>
    rw [lane_next,lane_next,lane_next,base,← Nat.shiftRight_eq_div_pow,
      ← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,ih]

theorem lane_right (x i d : Nat) : lane (x >>> (128*d)) i = lane x (i+d) := by
  rw [Nat.shiftRight_eq_div_pow,lane,lane,Nat.pow_add,base,← Nat.pow_mul,Nat.div_div_eq_div_mul]
  congr 2
  rw [Nat.mul_comm, ← Nat.pow_mul]
  rfl

theorem lane_left {x i d : Nat} (h : d ≤ i) :
    lane (x <<< (128*d)) i = lane x (i-d) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,Nat.shiftLeft_eq,lane,lane,Nat.pow_add,base,← Nat.pow_mul,
    ← Nat.div_div_eq_div_mul,width,Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))]

theorem lane_left_lo {x i d : Nat} (h : i < d) :
    lane (x <<< (128*d)) i = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.shiftLeft_eq,lane, Nat.mul_add, Nat.pow_add]
  change x * (2^(width*(i+1)) * 2^(width*j)) / base ^ i % base = 0
  rw [Nat.pow_mul,Nat.pow_succ]
  change x * (base ^ i * base * 2 ^ (width*j)) / base ^ i % base = 0
  rw [Nat.mul_assoc (base^i),Nat.mul_left_comm x (base^i),Nat.mul_div_cancel_left _
    (Nat.pow_pos base_pos),Nat.mul_left_comm, Nat.mul_mod_right]

def delta (d mask x : Nat) := (x ^^^ (x >>> (128*d))) &&& mask

theorem delta_zero {d mask x i : Nat} (h : lane mask i = 0) :
    lane (delta d mask x) i = 0 := by rw [delta,lane_and,h,Nat.and_zero]

theorem delta_full {d mask x i : Nat} (h : lane mask i = base-1) :
    lane (delta d mask x) i = lane x i ^^^ lane x (i+d) := by
  rw [delta,lane_and,h,base,Nat.and_two_pow_sub_one_of_lt_two_pow (lane_lt _ _),lane_xor,lane_right]

def prior (d mask i : Nat) := if d ≤ i then lane mask (i-d) else 0

theorem prior_lane (d mask x i : Nat) :
    lane (delta d mask x <<< (128*d)) i =
      if d ≤ i then lane (delta d mask x) (i-d) else 0 := by
  split
  · exact lane_left (by assumption)
  · exact lane_left_lo (by omega)

theorem forward {d mask x i : Nat} (h : lane mask i = base-1) (hp : prior d mask i = 0) :
    lane (switch d mask x) i = lane x (i+d) := by
  change lane ((x ^^^ delta d mask x) ^^^ (delta d mask x <<< (128*d))) i = _
  rw [lane_xor,lane_xor,delta_full h,prior_lane]
  have he : (if d ≤ i then lane (delta d mask x) (i-d) else 0) = 0 := by
    unfold prior at hp
    split
    · rename_i hdi; rw [if_pos hdi] at hp; exact delta_zero hp
    · rfl
  rw [he,Nat.xor_zero,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem backward {d mask x i : Nat} (h : lane mask i = 0) (hp : prior d mask i = base-1) :
    lane (switch d mask x) i = lane x (i-d) := by
  have hdi : d ≤ i := by
    unfold prior at hp
    split at hp
    · assumption
    · have := base_gt; omega
  unfold prior at hp
  rw [if_pos hdi] at hp
  change lane ((x ^^^ delta d mask x) ^^^ (delta d mask x <<< (128*d))) i = _
  rw [lane_xor,lane_xor,delta_zero h,Nat.xor_zero,lane_left hdi,delta_full hp,
    Nat.sub_add_cancel hdi,Nat.xor_comm (lane x (i-d)),← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem unchanged {d mask x i : Nat} (h : lane mask i = 0) (hp : prior d mask i = 0) :
    lane (switch d mask x) i = lane x i := by
  change lane ((x ^^^ delta d mask x) ^^^ (delta d mask x <<< (128*d))) i = _
  rw [lane_xor,lane_xor,delta_zero h,Nat.xor_zero,prior_lane]
  unfold prior at hp
  split
  · rename_i hdi; rw [if_pos hdi] at hp; rw [delta_zero hp,Nat.xor_zero]
  · rw [Nat.xor_zero]

structure Stage where
  stride : Nat
  flags : Nat

def Stage.mask (s : Stage) := s.flags * (base-1)
def Stage.act (s : Stage) (x : Nat) := switch s.stride s.mask x
def Stage.ok (n : Nat) (s : Stage) : Bool :=
  s.flags < base^n && bounded n 1 s.flags &&
    ((s.flags <<< (128*s.stride)) &&& s.flags == 0) &&
    (s.flags <<< (128*s.stride)) < base^n

theorem lane_high {x i : Nat} (h : x < base^i) : lane x i = 0 := by
  rw [lane,Nat.div_eq_of_lt h,Nat.zero_mod]

theorem Stage.flags_binary {n : Nat} {s : Stage} (h : s.ok n = true) (i : Nat) :
    lane s.flags i = 0 ∨ lane s.flags i = 1 := by
  simp only [Stage.ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  by_cases hj : i < n
  · have hl := lane_bounded hj (by decide +kernel : 1 ≤ width) h.1.1.2
    omega
  · exact .inl (lane_high (Nat.lt_of_lt_of_le h.1.1.1 (Nat.pow_le_pow_right base_pos (by omega))))

theorem Stage.mask_lane {n : Nat} {s : Stage} (h : s.ok n = true) (i : Nat) :
    lane s.mask i = lane s.flags i * (base-1) := by
  apply lane_scalar
  intro j _
  have := base_gt
  rcases flags_binary h j with hl|hl <;> rw [hl] <;> simp <;> omega

theorem Stage.disjoint {n : Nat} {s : Stage} (h : s.ok n = true)
    (i : Nat) (hi : lane s.flags i = 1) :
    i+s.stride < n ∧ prior s.stride s.mask i = 0 := by
  have hl := mask_lane h
  have hb := flags_binary h
  simp only [Stage.ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  constructor
  · apply Nat.lt_of_not_ge
    intro he
    have hu := lane_high (i:=i+s.stride) (Nat.lt_of_lt_of_le h.2
      (Nat.pow_le_pow_right base_pos he))
    rw [lane_left (Nat.le_add_left _ _),Nat.add_sub_cancel,hi] at hu
    contradiction
  unfold prior
  split
  · rename_i hs
    have hx := congrArg (fun t => lane t i) h.1.2
    change lane ((s.flags <<< (128*s.stride)) &&& s.flags) i = lane 0 i at hx
    rw [lane_and, lane_left hs, hi,show lane 0 i = 0 by simp [lane]] at hx
    rcases hb (i-s.stride) with hz|hz
    · rw [hl,hz,Nat.zero_mul]
    · rw [hz] at hx; contradiction
  · rfl

theorem Stage.route {n i : Nat} {s : Stage} (h : s.ok n = true) (hi : i < n) :
    ∃ j, j < n ∧ ∀ x, lane (s.act x) i = lane x j := by
  have hl := mask_lane h
  rcases flags_binary h i with hm|hm
  · have he : lane s.mask i = 0 := by rw [hl,hm,Nat.zero_mul]
    rcases flags_binary h (i-s.stride) with ht|ht
    · exact ⟨i,hi,fun _ => unchanged he (by unfold prior; split <;> simp [hl,ht])⟩
    by_cases hi' : s.stride ≤ i
    · exact ⟨i-s.stride,by omega,fun _ => backward he (by rw [prior,if_pos hi',hl,ht,Nat.one_mul])⟩
    exact ⟨i,hi,fun _ => unchanged he (by rw [prior,if_neg hi'])⟩
  obtain ⟨hj,hp⟩ := disjoint h i hm
  exact ⟨i+s.stride,hj,fun _ => forward (by rw [hl,hm,Nat.one_mul]) hp⟩

def shuffle (steps : List Stage) (x : Nat) := steps.foldl (fun t s => s.act t) x

theorem routed {n i : Nat} {steps : List Stage}
    (h : steps.all (Stage.ok n) = true) (hi : i < n) :
    ∃ j, j < n ∧ ∀ x, lane (shuffle steps x) i = lane x j := by
  induction steps with
  | nil => exact ⟨i,hi,fun _ => rfl⟩
  | cons s steps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨j,hj,he⟩ := ih h.2
    obtain ⟨k,hk,hk'⟩ := Stage.route h.1 hj
    exact ⟨k,hk,fun x => (he (s.act x)).trans (hk' x)⟩

theorem transport {n : Nat} {steps : List Stage} (h : steps.all (Stage.ok n) = true)
    (P : Nat → Nat → Prop) {x y : Nat} (hp : ∀ i < n, P (lane x i) (lane y i)) :
    ∀ i < n, P (lane (shuffle steps x) i) (lane (shuffle steps y) i) := by
  intro i hi
  obtain ⟨j,hj,he⟩ := routed h hi
  rw [he,he]
  exact hp j hj

end FreeOrder.FullInfo.Packed
