import FreeOrder.Certificate.AffBase

namespace Cert

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace A

variable {t : Four K} {a b : A} {x y : K}

omit [IsStrictOrderedRing K] in
theorem At.neg (ha : At t a x) : At t (-a) (-x) := by
  change |-x-(val (-a.c)+lin a.neg t)| ≤ val a.e
  unfold lin
  simp only [A.neg,val_neg]
  unfold At at ha
  convert ha using 1
  rw [← abs_neg]
  congr 1
  unfold lin
  ring

theorem At.add (ha : At t a x) (hb : At t b y) : At t (a+b) (x+y) := by
  have hh := (abs_add_le _ _).trans (add_le_add ha hb)
  change |x+y-(val (a.c+b.c)+lin (A.add a b) t)| ≤ val (a.e+b.e)
  simp only [lin,A.add,val_add]
  convert hh using 1
  congr 1
  unfold lin
  ring

theorem At.sub (ha : At t a x) (hb : At t b y) : At t (a-b) (x-y) := by
  have hh := (abs_sub _ _).trans (add_le_add ha hb)
  change |x-y-(val (a.c-b.c)+lin (A.sub a b) t)| ≤ val (a.e+b.e)
  simp only [lin,A.sub,val_sub,val_add]
  convert hh using 1
  congr 1
  unfold lin
  ring

theorem rounded {m r u v w B : K} (ht : Inside t)
    (h : |x-(m+(r*t.x+u*t.y+v*t.h+w*t.l))| ≤ B)
    (hc : |m-val a.c| ≤ val 1)
    (hx : |r-val a.x| ≤ val 1)
    (hy : |u-val a.y| ≤ val 1)
    (hz : |v-val a.z| ≤ val 1)
    (hw : |w-val a.u| ≤ val 1)
    (hu : B+5*val 1 ≤ val a.e) : At t a x := by
  have tail (c q : K) (h₁ : |c| ≤ val 1) (h₂ : |q| ≤ 1) :
      |c*q| ≤ val 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans h₁
  have h₁ := tail _ _ hx ht.x
  have h₂ := tail _ _ hy ht.y
  have h₃ := tail _ _ hz ht.h
  have h₄ := tail _ _ hw ht.l
  unfold At lin
  rw [show 5*val 1 = (val 1:K)+val 1+val 1+val 1+val 1 by ring] at hu
  refine le_trans ?_ hu
  rw [show x-(val a.c+(val a.x*t.x+val a.y*t.y+val a.z*t.h+val a.u*t.l)) =
    (x-(m+(r*t.x+u*t.y+v*t.h+w*t.l))) +
    ((m-val a.c)+(r-val a.x)*t.x+(u-val a.y)*t.y+(v-val a.z)*t.h+(w-val a.u)*t.l)
      by ring]
  exact (abs_add_le _ _).trans (add_le_add h
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add hc h₁)) h₂)) h₃)) h₄)))

theorem At.mul (ha : At t a x) (hb : At t b y) (ht : Inside t) :
    At t (a*b) (x*y) := by
  have h₁ : |(x-val a.c)*(y-val b.c)| ≤ val a.rad*val b.rad := by
    rw [abs_mul]
    exact mul_le_mul (ha.close ht) (hb.close ht) (abs_nonneg _)
      ((abs_nonneg _).trans (ha.close ht))
  have h₂ : |val a.c*(y-(val b.c+b.lin t))| ≤ |val a.c| *val b.e := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have h₃ : |(x-(val a.c+a.lin t))*val b.c| ≤ val a.e* |val b.c| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have hh := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
  refine rounded (a:=a.mul b) ht ?_ (roundProduct a.c b.c)
    (roundPair a.c b.x a.x b.c) (roundPair a.c b.y a.y b.c)
    (roundPair a.c b.z a.z b.c) (roundPair a.c b.u a.u b.c)
    (B:=val a.rad*val b.rad+|val a.c| *val b.e+val a.e* |val b.c|) ?_
  · convert hh using 1
    congr 1
    unfold lin
    ring
  · have he := roundHigh (K:=K) (a.rad*b.rad+mag a.c*b.e+a.e*mag b.c)
    simp only [sqScale_add,sqScale_mul,absVal] at he
    simp only [A.mul,val_add,val_five]
    exact add_le_add he le_rfl

theorem At.scale (ha : At t a x) (n : Int) (ht : Inside t) :
    At t (A.scale n a) (val n*x) := by
  have h : |val n*(x-(val a.c+a.lin t))| ≤ |val n| *val a.e := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  refine rounded (a:=A.scale n a) ht ?_ (roundProduct n a.c)
    (roundProduct n a.x) (roundProduct n a.y) (roundProduct n a.z)
    (roundProduct n a.u) (B:=|val n| *val a.e) ?_
  · convert h using 1
    congr 1
    unfold lin
    ring
  · have he := roundHigh (K:=K) (mag n*a.e)
    simp only [sqScale_mul,absVal] at he
    simp only [A.scale,val_add,val_five]
    exact add_le_add he le_rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem int_multiple (m n : Int) : (val (m*n):K) = (m:K)*val n := by
  rw [val, Int.cast_mul, val]
  ring

theorem At.times (ha : At t a x) (n : Int) :
    At t (A.times n a) ((n:K)*x) := by
  have h : |(n:K)*(x-(val a.c+a.lin t))| ≤ |(n:K)| *val a.e := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have hm : (↑(mag n):K) = |(n:K)| := by
    unfold mag
    split
    · rename_i hn
      rw [Int.cast_neg,abs_of_neg (by exact_mod_cast hn : (n:K)<0)]
    · rename_i hn
      rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt hn : (0:K) ≤ n)]
  simp only [At,A.times,lin,int_multiple,hm]
  convert h using 1
  congr 1
  unfold lin
  ring

end A
end Cert
